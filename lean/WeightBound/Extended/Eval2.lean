import WeightBound.Extended.Cert2
/-!
# WeightBound.Extended.Eval2

`EF2`: the total `Etot2` in the direct-call form evaluated by the kernel.  Binomials come from the checked
table `binT`, the histogram sums read the table `t` and enumerate only the compositions at level `l`,
and the shell rows are looked at only on their shell.  `Etot2_eq_EF2` proves the two forms equal.
-/
namespace TripleSum

def ivWF (K p : List Nat) (s0 s1 s2 s3 r0 r1 r2 r3 : Nat) : Int :=
  Int.ofNat (Nat.mul (prodBF (e8 K p) [s0, s1, s2, s3, 0, 0, 0, 0]) (prodBF (e8 K p) [0, 0, 0, 0, r0, r1, r2, r3]))

theorem ivWF_eq (K p : List Nat) (s0 s1 s2 s3 r0 r1 r2 r3 : Nat) :
    ivWF K p s0 s1 s2 s3 r0 r1 r2 r3 = (ivW K p s0 s1 s2 s3 r0 r1 r2 r3 : Int) := by
  unfold ivWF ivW; rw [prodBF_eq, prodBF_eq]; rfl

/-! ## shell rows -/

def semXF (n w i : Nat) : RowX → T4 → Int
  | .ivl s0 s1 s2 s3 r0 r1 r2 r3 _ Mu Q, τ =>
    (if τ.c = 0 then (if τ.a = i then Q else 0) else 0)
      - (if τ.a = i then Mu * ivWF (cellsZX n w i) (patL w τ) s0 s1 s2 s3 r0 r1 r2 r3 else 0)
  | .clip q0 q1 q2 q3 v _ S _ Mu Qc, τ => rowClip n w i q0 q1 q2 q3 S v Mu Qc τ
  | .par σ Mu Q, τ => rowPar w i σ Mu Q τ

theorem semX_F (n w i : Nat) (r : RowX) (τ : T4) : semX n w i r τ = semXF n w i r τ := by
  cases r with
  | ivl s0 s1 s2 s3 r0 r1 r2 r3 cc Mu Q => simp only [semX, semXF, rowIvl, ivWF_eq]
  | clip q0 q1 q2 q3 v e S Z Mu Qc => rfl
  | par σ Mu Q => rfl

theorem semX_zero (n w i : Nat) (r : RowX) (τ : T4) (hc : τ.c ≠ 0) (ha : τ.a ≠ i) : semX n w i r τ = 0 := by
  cases r <;> simp [semX, rowIvl, rowClip, rowPar, hc, ha]

def rowsXTF (n w : Nat) (R : List (Nat × List RowX)) (τ : T4) : Int :=
  lsumF R (fun g => match Nat.beq τ.c 0 || Nat.beq τ.a g.1 with
    | true => lsumF g.2 (fun r => semXF n w g.1 r τ)
    | false => 0)

theorem rowsX_sum (n w : Nat) (R : List (Nat × List RowX)) (τ : T4) :
    lsumf R (fun g => lsumf g.2 (fun r => semX n w g.1 r τ)) = rowsXTF n w R τ := by
  unfold rowsXTF; rw [lsumF_eq]; apply lsumf_congr; intro g _
  cases h : (Nat.beq τ.c 0 || Nat.beq τ.a g.1)
  · show _ = (0 : Int)
    simp only [Bool.or_eq_false_iff] at h
    have hc : τ.c ≠ 0 := fun e => by rw [e] at h; exact Bool.noConfusion h.1
    have ha : τ.a ≠ g.1 := fun e => by rw [e, Nat.beq_refl] at h; exact Bool.noConfusion h.2
    exact lsumf_eq_zero (fun r _ => semX_zero n w g.1 r τ hc ha)
  · show _ = lsumF g.2 _
    rw [lsumF_eq]
    exact lsumf_congr (fun r _ => semX_F n w g.1 r τ)

/-! ## histogram rows -/

theorem phiH00 (M : Nat → Nat → Int) (P : List Nat) (a b c d : Nat) :
    phiH M 0 0 P [a, b, c, d] = M (a + b) (a + c) := by
  simp only [phiH, Hz, List.getD_cons_zero, List.getD_cons_succ, Int.mul_one]

def Psi2H (n w : Nat) (h : HistR) (i : Nat) : Int :=
  cs4F (w - i) i i (n - w - i) h.j (fun s0 s1 s2 _ => tabG h.t h.j (s0 + s1) (s0 + s2))

theorem Psi2H_eq (n w : Nat) (h : HistR) (i : Nat) : Psi2 n w (tabG h.t h.j) 0 0 h.j i = Psi2H n w h i := by
  unfold Psi2 Psi2H
  show compSum [w - i, i, i, n - w - i] h.j _ = _
  rw [cs4F_eq]
  apply cs4F_congr; intro a b c d
  exact phiH00 _ _ a b c d

/-- only the compositions at level exactly `l` -/
def pruneE (l s : Nat) (X : Int) : Int :=
  match Nat.beq s l with
  | true => X
  | false => 0

theorem pruneE_eq (l s : Nat) (X : Int) : pruneE l s X = om l 0 s * X := by
  unfold pruneE; rw [om_l0]
  by_cases h : s = l
  · subst h; rw [Nat.beq_refl]; simp
  · have : Nat.beq s l = false := by
      cases e : Nat.beq s l
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e) h
    rw [this]; simp [h]

def ps8E (s0 s1 s2 s3 s4 s5 s6 s7 j l : Nat) (L : Nat → Nat → Nat → Nat → Int) : Int :=
  isumF (min s0 j) (fun z0 => Int.mul (Int.ofNat (binT s0 z0)) (
   isumF (min s1 (j - z0)) (fun z1 => Int.mul (Int.ofNat (binT s1 z1)) (
    isumF (min s2 (j - z0 - z1)) (fun z2 => Int.mul (Int.ofNat (binT s2 z2)) (
     isumF (min s3 (j - z0 - z1 - z2)) (fun z3 => Int.mul (Int.ofNat (binT s3 z3))
      (pruneE l (z0 + z1 + z2 + z3) (cs4F s4 s5 s6 s7 (j - z0 - z1 - z2 - z3)
        (fun b0 b1 b2 b3 => L (z0 + b0) (z1 + b1) (z2 + b2) (z3 + b3)))))))))))

theorem ps8E_eq (s0 s1 s2 s3 s4 s5 s6 s7 j l : Nat) (L : List Nat → Int) :
    compSum [s0, s1, s2, s3, s4, s5, s6, s7] j (fun y => om l 0 (zsum4 y) * L (fold8 y))
      = ps8E s0 s1 s2 s3 s4 s5 s6 s7 j l (fun a b c d => L [a, b, c, d]) := by
  unfold ps8E
  apply cs_level; intro z0 _
  apply cs_level; intro z1 _
  apply cs_level; intro z2 _
  apply cs_level; intro z3 _
  rw [pruneE_eq]
  show compSum [s4, s5, s6, s7] (j - z0 - z1 - z2 - z3)
      (fun zs => om l 0 (z0 + z1 + z2 + z3) * L (fold8 (z0 :: z1 :: z2 :: z3 :: zs))) = _
  rw [compSum_mul, cs4F_eq]
  rfl

theorem ps8E_congr (s0 s1 s2 s3 s4 s5 s6 s7 j l : Nat) {G G' : Nat → Nat → Nat → Nat → Int}
    (h : ∀ a b c d, G a b c d = G' a b c d) :
    ps8E s0 s1 s2 s3 s4 s5 s6 s7 j l G = ps8E s0 s1 s2 s3 s4 s5 s6 s7 j l G' := by
  have : G = G' := funext (fun a => funext (fun b => funext (fun c => funext (fun d => h a b c d))))
  rw [this]

def Psi3H (n w : Nat) (h : HistR) (τ : T4) : Int :=
  ps8E τ.t (w - τ.a - τ.t) (w - τ.b - τ.t) (τ.a + τ.b + τ.t - w) (w - τ.c - τ.t) (τ.a + τ.c + τ.t - w)
    (τ.b + τ.c + τ.t - w) (n - τ.a - τ.b - τ.c - τ.t) h.j h.l
    (fun s0 s1 s2 _ => tabG h.t h.j (s0 + s1) (s0 + s2))

theorem Psi3H_eq (n w : Nat) (h : HistR) (τ : T4) : Psi3 n w (tabG h.t h.j) 0 0 h.j h.l 0 τ = Psi3H n w h τ := by
  unfold Psi3 Psi3H
  show compSum [τ.t, w - τ.a - τ.t, w - τ.b - τ.t, τ.a + τ.b + τ.t - w, w - τ.c - τ.t, τ.a + τ.c + τ.t - w,
      τ.b + τ.c + τ.t - w, n - τ.a - τ.b - τ.c - τ.t] h.j _ = _
  rw [ps8E_eq]
  apply ps8E_congr; intro a b c d
  exact phiH00 _ _ a b c d

def histTF (n w : Nat) (H : List HistR) (τ : T4) : Int :=
  lsumF H (fun h => Int.mul h.Mu (Int.sub (match Nat.beq τ.c 0 with
    | true => Int.mul (Int.ofNat h.q) (Psi2H n w h τ.a)
    | false => 0) (Psi3H n w h τ)))

theorem hist_sumF (n w : Nat) (H : List HistR) (τ : T4) :
    lsumf H (fun h => semHist n w h τ) = histTF n w H τ := by
  unfold histTF; rw [lsumF_eq]; apply lsumf_congr; intro h _
  unfold semHist
  rw [Psi2H_eq, Psi3H_eq]
  by_cases hc : τ.c = 0
  · simp only [hc, ite_true]; rfl
  · have hb : Nat.beq τ.c 0 = false := by
      cases e : Nat.beq τ.c 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e) hc
    rw [hb]; simp only [hc, ite_false]; rfl

/-! ## the fast total -/

def EF2 (D : Cert2) (τ : T4) : Int :=
  Int.add (Int.add (EF D.C τ) (histTF D.C.n D.C.w D.hist τ)) (rowsXTF D.C.n D.C.w D.rowsX τ)

theorem Etot2_eq_EF2 (D : Cert2) (hS : staticOK2 D = true) (τ : T4) : Etot2 D τ = EF2 D τ := by
  simp only [staticOK2, Bool.and_eq_true] at hS
  unfold Etot2 EF2
  rw [Etot_eq_EF D.C hS.1.1 τ, hist_sumF, rowsX_sum]
  rfl

end TripleSum
