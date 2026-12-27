# Three upper bounds for binary constant-weight codes

KΛRMA Research · v1.0.4 · 27 December 2026

For a binary code of length $n$, weight $w$ and minimum Hamming distance at least $d$, let $A(n,d,w)$ be the largest possible number of distinct words. We prove

$$
A(22,6,9)\le 3668,\quad A(27,8,12)\le 10348,\quad A(28,8,14)\le 22147.
$$

Each proof rules out a single cardinality $T$ by giving two incompatible signs for the same sum over ordered triples. Deleting words preserves the distance and weight conditions, so the contradiction excludes every larger size as well.

## 1. Comparison with two tables

| $(n,d,w)$ | [B] | [K] | Bound | Gain over [B] | Gain over [K] |
|---|---|---|---|---|---|
| $(22,6,9)$ | 3736 | 3691 | 3668 | 68 | 23 |
| $(27,8,12)$ | 10460 | 10459 | 10348 | 112 | 111 |
| $(28,8,14)$ | 22710 | 22419 | 22147 | 563 | 272 |

The two rightmost columns give the decrease from each published entry. The sources are the table maintained by Brouwer [B] and the upper bounds recorded by ekrenzke [K] at commit 71e8d0aa of 24 December 2026, both checked on 26 December 2026. In all three cases the entry in [K] is the smaller one. For $A(22,6,9)$, the Lean development [R] of 13 December 2026 gives 3733.

Semidefinite bounds from triples of codewords go back to Schrijver [S]. Polak [P] uses quadruples for constant-weight codes, and Chang [C] gives an exact rational certificate for $A(19,6,8)$. The entries of [K] come from three-point bounds with Lean proofs, using Mathlib, and the covering blocks, histogram inequalities and clipped scores of Section 4 also appear there. Relative to the smaller published entries, the three integer certificates lower the upper bound for $A(22,6,9)$ from $3691$ to $3668$, for $A(27,8,12)$ from $10459$ to $10348$, and for $A(28,8,14)$ from $22419$ to $22147$. Whether these bounds are attained is open.

## 2. Size of the certificates

| Length | $T$ | Ordered types | Orbits | Shell tests | Modules |
|---|---|---|---|---|---|
| 22 | 3669 | 609 | 162 | 7 | 27 |
| 27 | 10349 | 1374 | 333 | 9 | 48 |
| 28 | 22148 | 1891 | 443 | 11 | 62 |

The module counts refer to the generated sources. The proofs share 15 base modules, and lengths 22 and 28 also use nine modules for additional inequalities. The formalization has 161 Lean modules in total.

## 3. From triples to an integer contradiction

Identify a word with its support. Write $\delta=d/2$ and suppose a code $C$ has $T$ words. Let $P_i$ count ordered pairs in $C^2$ at distance $2i$. With $I=\{\delta,\ldots,w\}$ we have

$$
P_0=T,\qquad \sum_{i\in I}P_i=T(T-1).
$$

An ordered triple has type $(a,b,c,t)$, its three half-distances and the size of its common intersection. These numbers determine the eight regions of its Venn diagram. Sorting the distances gives a key $u$. All distinct permutations of one key have the same count $N_u$ by relabelling the words. Repeated words are allowed. The proof checks both coverage of admissible types and uniqueness of keys.

For each type the certificate supplies a coefficient. Let $A_u$ be the sum of the coefficients over the distinct permutations of $u$. The block and row inequalities of Section 4 give $0\le E=\sum_u A_u N_u$. To bound $E$ above we assign a shell $i_u$ and a factor $f_u$ to each key as follows.

For a repeated pair with key $(0,i,i,w-i)$ we have $N_u=P_i$ and use factor one. For any other key with $A_u\le0$ we may use factor zero. If $A_u>0$, fix an ordering with first half-distance $i$. The fixed pair cuts the coordinates into regions of sizes $m=(w-i,i,i,n-w-i)$. The type specifies the numbers $p_j$ of ones of the third word in these regions. Counting all possible completions gives

$$
N_u\le P_i f_u,\qquad f_u=\prod_{j=1}^4\binom{m_j}{p_j}.
$$

Put $B_i=\sum_{u:\,i_u=i}A_u f_u$. The resulting upper bound on $E$ and the pair counts yield

$$
(T-1)E\le \sum_{i\in I}P_i\bigl(B_0+(T-1)B_i\bigr)<0.
$$

The final inequality uses a strict integer test for every shell, including shells that might be empty. The total off-diagonal count is positive. For example, at length 22 the seven tests run from $B_0+3668B_3$ through $B_0+3668B_9$. All seven are negative. This contradicts $E\ge0$ and completes the reduction.

## 4. Why the triple sum is nonnegative

The semidefinite certificate uses weighted Gram identities $sM=\sum_j d_j v_jv_j^{\mathsf T}$ with $s>0$ and $d_j\ge0$. A quadratic form in each block thus becomes a sum of squares after positive scaling. For a fixed reference set the features sum products of bit differences on disjoint coordinate pairs, grouped by intersection size. Expanding the squares and summing over reference sets produces the triple coefficients checked in Lean.

For a covering block, let $h$ count codewords at distance $\delta$ from a reference set and $b$ those closer. If $b>0$, the triangle inequality forces $b=1$ and $h=0$. Otherwise the boundary difference sets are disjoint. Counting their coordinates inside and outside the reference set gives a cap $q$ on $h$. Thus the multiplier $q-h-qb$ is nonnegative.

Linear rows use regional size bounds, including coordinate deletion and integral distance sums, with shell constraints of the type studied by Kang, Kim and Toan [KKT]. The extended rules count intervals by fixing ones and zeros, bound a child event by a parent event, use $z(z-1)\ge0$ for an integer histogram statistic $z$, and bound a clipped linear score. For the last rule the $k$ words with positive scores have column sums $c_j$ satisfying $\sum_j c_j=wk$ and $\sum_j c_j^2\le wk^2-\delta k(k-1)$ by summing pair distances.

## 5. Verification

| Length | Exported declarations | nanoda checked |
|---|---|---|
| 22 | 5,575 | 5,989 |
| 27 | 5,814 | 6,220 |
| 28 | 6,619 | 7,033 |

The proofs use Lean 4.37.1 without Mathlib. The three theorems depend on the standard axioms propext, Classical.choice and Quot.sound. Two builds from an empty directory produced identical object files for all 161 modules, and leanchecker and nanoda accepted the three exports. The table lists the exported declarations and the declarations checked by nanoda. The program verify.py replays the integer certificates and all 27 shell inequalities independently of the Lean build.

## References

- [B] A. E. Brouwer. Bounds for constant weight codes. <https://aeb.win.tue.nl/codes/Andw.html>

- [C] J. Chang. A new upper bound for $A(19,6,8)$. <https://arxiv.org/abs/2611.00173>

- [K] ekrenzke. Constant-weight codes, upper-bounds.tsv, revision 71e8d0aa. <https://github.com/ekrenzke/constant-weight-codes/blob/71e8d0aa/upper-bounds.tsv>

- [KKT] B. G. Kang, H. K. Kim and P. T. Toan. Improved linear programming bounds on sizes of constant-weight codes. <https://arxiv.org/abs/1108.5104>

- [P] S. Polak. Semidefinite programming bounds for constant weight codes. <https://arxiv.org/abs/1703.05171>

- [R] RoaminS. Formal Lean 4 upper bounds for binary constant-weight codes. <https://github.com/RoaminS/brouwer-cw-bounds-lean4>

- [S] A. Schrijver. New code upper bounds from the Terwilliger algebra and semidefinite programming. IEEE Transactions on Information Theory 51 (2005), 2859–2866. <https://doi.org/10.1109/TIT.2005.851748>
