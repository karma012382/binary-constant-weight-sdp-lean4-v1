"""Integer-only check of a contradiction for a code of exactly T words. No solver dependency."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import legacy as L
import json
from math import prod,comb as C
from functools import cache
from collections import Counter
from itertools import product
if not __debug__:raise SystemExit(1)

@cache
def diff(m,k,x,y,t):
 # k labelled disjoint coordinate pairs, each difference pair averaged over its two orientations
 a,b,p=x-k,y-k,m-2*k
 return C(p,a)*sum((-1)**(k-u)*C(k,u)*L.C(a,t-u)*L.C(p-a,b-t+u) for u in range(k+1))

@cache
def mark(m,x,y,s,l):
 # First prescribe total chosen from X and total from Y. Refine by their overlap.
 out=[]
 for i in range(max(0,l-m+x),min(l,x)+1):
  for j in range(max(0,l-m+y),min(l,y)+1):
   for t in range(max(0,i-x+s,j-y+s,i+j-l),min(s,i,j,m-x-y+s-l+i+j)+1):
    out.append((i,j,t,C(s,t)*C(x-s,i-t)*C(y-s,j-t)*C(m-x-y+s,l-i-j+t)))
 return out

@cache
def lifted(V,j,x,y,a,b,W):
 n,w=V.n,V.w
 i=w-a-b
 res=Counter()
 for l,r in W:
  for u,v,t,f in mark(j,x,y,a,l):
   for U,H,h,g in mark(n-j,w-x,w-y,b,w-l):
    l0=t+h
    pat=(l0,u+U-l0,v+H-l0,w-u-U-v-H+l0)
    key=V.get(L.class_pattern(n,w,i,pat))
    if key is not None:res[key]+=f*g*r
 return res

def weighted(V,j,k,h,q,W,rows,Y):
 n,w=V.n,V.w
 assert 0<=j<=n and 0<=2*k<=j and 0<=2*h<=n-j
 assert len(set(rows))==len(rows) and all(k<=a<=j-k and h<=w-a<=n-j-h for a in rows)
 R=Counter()
 W=tuple(map(tuple,W))
 for r,x in enumerate(rows):
  for s,y in enumerate(rows):
   if s<r:continue
   z=Y[r][s]*(1+(r!=s))
   for a in range(max(0,x+y-j),min(x,y)+1):
    for b in range(max(0,2*w-x-y-n+j),w-max(x,y)+1):
     v=V.pair(w-a-b)
     if v is None:continue
     coeff=z*diff(j,k,x,y,a)*diff(n-j,h,w-x,w-y,b)
     R[v]+=q*coeff
     if coeff:
      for u,p in lifted(V,j,x,y,a,b,W).items():R[u]-=coeff*p
 return R

def check_pd(Y):
 m=len(Y)
 assert m and all(len(r)==m for r in Y) and Y==list(map(list,zip(*Y)))
 assert L.leading_minors_positive(Y)
 # Separate integer Schur elimination without Bareiss divisions
 from math import gcd
 A=Y
 while A:
  p=A[0][0]
  assert p>0
  B=[[p*A[i][j]-A[0][i]*A[0][j] for j in range(1,len(A))] for i in range(1,len(A))]
  g=gcd(*(v for row in B for v in row))
  A=[[x//g for x in row] for row in B]

def block(V,tag,rows,Y):
 n,w,d=V.n,V.w,V.d
 assert len(rows)==len(Y) and rows==sorted(set(rows))
 check_pd(Y)
 if tag[0]=='hole':
  _,j,k,h,q,W=tag
  assert (j+w-d//2)%2==0
  l=(j+w-d//2)//2
  assert 0<=l<=min(j,w) and q>0 and (j-l)*q<=j and (w-l)*q<=n-j
  assert (j-l)*(q+1)>j or (w-l)*(q+1)>n-j
  assert W==[[l,1]]+[[i,q] for i in range(l+1,min(j,w)+1)]
  return weighted(V,j,k,h,q,W,rows,Y)
 _,k,h,pr=tag
 assert tag[0]=='base' and pr in (0,1) and 0<=2*k<=w and 0<=2*h<=n-w
 assert all(max(k,h)<=a<=min(w-k,n-w-h) for a in rows)
 R=Counter()
 for r,x in enumerate(rows):
  for s,y in enumerate(rows):
   for a in range(max(0,x+y-w),min(x,y)+1):
    for b in range(max(0,x+y-n+w),min(x,y)+1):
     z=Y[r][s]*diff(w,k,x,y,a)*diff(n-w,h,x,y,b)
     u=V.get(L.class_ijts(n,w,x,y,a,b))
     v=V.pair(x+y-a-b)
     if u!=None:R[u]+=z*(1-2*pr)
     if pr and v!=None:R[v]+=z
 return R

def check_clip(n,w,d,P,Q,v,e,S,K,Z):
 assert len(Q)==4 and e>=0 and S>0 and K>=0 and len(Z)==K
 m=sum(a*b for a,b in zip(P,Q))
 t=2*w-n
 T=n*sum(a*b*b for a,b in zip(P,Q))-m*m
 A=n*v-S*m*t
 E=n*e
 H=S*S*T
 B=n*(n-2*d)-t*t
 U=A*A-H*B
 V=2*A*E-2*n*d*H
 assert min(A,U,2*U*K+V,(U*K+V)*K+E*E)>=0
 for k,(a,b,c) in enumerate(Z):
  assert a>=0 and b>0
  R=a*(w*k*k-d*k*(k-1)//2)+c*w*k
  R+=sum(p*max((b*q-c)*r-a*r*r for r in range(k+1)) for p,q in zip(P,Q))
  assert S*(2*(R//b)-m*k)<=v*k+e

def row(V,T,t):
 typ=t[0]
 n,w,d=V.n,V.w,V.d
 keys={'local':'i pattern B','parent':'child parent','interval':'i sigma tau B','kkt_shell':'p q'}
 if typ in keys:
  e=dict(zip(keys[typ].split(),t[1:],strict=True))
  if typ=='interval':assert len(e['sigma'])==len(e['tau'])==4
  return L.row_coeffs(V,dict(type=typ,**e))
 R=Counter()
 if typ=='hist':
  _,j,l,q,v,b=t
  assert 0<=j<=n and max(0,w+j-n)<=l<=min(w,j) and len(v)==j+1
  assert q>=L.region_bound(((j,l),(n-j,w-l)),d)
  r=list(range(max(0,w+j-n),min(w,j)+1))
  y=[T*v[a]-b for a in r]
  # twice symmetric part. Divide after collecting, including diagonal.
  R=weighted(V,j,0,0,q,[(l,1)],r,[[2*x*z-x-z for z in y] for x in y])
  assert all(a%2==0 for a in R.values())
  return {u:a//2 for u,a in R.items()}
 if typ in ('moment','lp'):
  k=t[1]
  assert 1<=k<=w
  for i in range(w+1):
   if V.pair(i)!=None:
    R[V.pair(i)]=diff(n,k,w,w,w-i) if typ=='lp' else C(w,i)*C(n-w,i)*T*C(w-i,k)
  if typ=='moment':
   q=t[2]
   R[V.zero]+=q*(q+1)*C(n,k)-(2*q+1)*T*C(w,k)
  return R
 i=t[1]
 pair=V.pair(i)
 assert pair!=None
 P=(w-i,i,i,n-w-i)
 if typ=='merge':
  _,_,m,x,q=t
  assert len(m)==4 and set(m)==set(range(len(x)))
  def group(p):return [sum(p[a] for a in range(4) if m[a]==i) for i in range(len(x))]
  assert sum(x)==w and all(0<=z<=a for a,z in zip(group(P),x))
  assert q>=L.region_bound(tuple(zip(group(P),x)),d)
  R[pair]=q
  def weight(p):return -int(group(p)==x)
 elif typ=='marg':
  _,_,f=t
  R[pair]=-T*f
  def weight(p):return f
 elif typ=='clip':
  _,_,Q,v,e,S,K,Z=t
  check_clip(n,w,d,P,Q,v,e,S,K,Z)
  R[pair]=e
  def weight(p):return -max(0,S*sum(q*(2*z-a) for a,q,z in zip(P,Q,p))-v)
 else:raise ValueError(t)
 for p in L.patterns(n,w,i):
  u=V.get(L.class_pattern(n,w,i,p))
  if u!=None:R[u]+=weight(p)*prod(map(C,P,p))
 return R

def verify(c,summary=None):
 n,d,w,T=(c[s] for s in ('n','d','w','excluded'))
 assert 0<2*w<=n and 0<d<=2*w and not d%2 and T>=2
 V=L.Vars(n,w,d)
 A=Counter()
 for t,r,Y in c['blocks']:A.update(block(V,t,r,Y))
 for t,f in c['lin']:
  assert f>0
  for u,v in row(V,T,t).items():A[u]+=v*f
 obj={V.pair(i):C(w,i)*C(n-w,i) for i in range(w+1) if V.pair(i)!=None}
 for orbit,u in V.idx.items():
  if u not in obj and A[u]>0:
   p=max(sorted(set(L.half_dists(orbit))),key=lambda i:obj[V.pair(i)])
   A[V.pair(p)]+=A[u]
 residual=max((A[V.zero]*a+(T-1)*A[v],v) for v,a in obj.items() if v!=V.zero)[0]
 if summary is not None:summary.extend([[n,d,w,T,A[V.zero],a,A[v]] for v,a in obj.items() if v!=V.zero])
 assert residual<0,('nonnegative',residual)
 return [n,d,w,T-1,len(c['blocks']),len(c['lin']),residual]

def load(path):
 def reject(s):raise ValueError('noninteger')
 return json.loads(path.read_bytes(),parse_float=reject,parse_constant=reject)
