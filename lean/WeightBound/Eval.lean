import WeightBound.Cert
/-!
# WeightBound.Eval

`EF`: the total function `Etot` in the direct-call form evaluated by the kernel.  The base blocks of
one degree pair share one table, the four hole blocks of one size share one enumeration, the eight-cell
hole sum skips the parts below the window, and the local rows are looked at only on their shell.
`Etot_eq_EF` proves the two forms equal once the finite checks hold.
-/
namespace TripleSum

def gEF (M : Nat → Nat → Int) (k h : Nat) (e111 e110 e101 e100 e011 e010 e001 e000 : Nat) : Int :=
  Int.mul (Int.mul (M (e101 + e100) (e110 + e100)) (HzF k e100 e101 e110 e111)) (HzF h e000 e001 e010 e011)

theorem gEF_eq (M : Nat → Nat → Int) (k h e111 e110 e101 e100 e011 e010 e001 e000 : Nat) :
    gEF M k h e111 e110 e101 e100 e011 e010 e001 e000 = gE M k h e111 e110 e101 e100 e011 e010 e001 e000 := by
  unfold gEF gE; rw [HzF_eq, HzF_eq]; rfl

def phiHF (M : Nat → Nat → Int) (k h P0 P1 P2 P3 s0 s1 s2 s3 : Nat) : Int :=
  Int.mul (Int.mul (M (s0 + s1) (s0 + s2)) (HzF k s3 s2 s1 s0)) (HzF h (P3 - s3) (P2 - s2) (P1 - s1) (P0 - s0))

theorem phiHF_eq (M : Nat → Nat → Int) (k h P0 P1 P2 P3 s0 s1 s2 s3 : Nat) :
    phiH M k h [P0, P1, P2, P3] [s0, s1, s2, s3] = phiHF M k h P0 P1 P2 P3 s0 s1 s2 s3 := by
  unfold phiHF; rw [HzF_eq, HzF_eq]; rfl

/-! ## the fast form -/

def baseTF (n w : Nat) (B : List BaseG) (τ : T4) : Int :=
  lsumF B (fun g => gEF (tabG g.tB w) g.k g.h τ.t (w - τ.a - τ.t) (w - τ.b - τ.t) (τ.a + τ.b + τ.t - w)
    (w - τ.c - τ.t) (τ.a + τ.c + τ.t - w) (τ.b + τ.c + τ.t - w) (n - τ.a - τ.b - τ.c - τ.t))

def GwF (n w : Nat) (B : List BaseG) (i : Nat) : Int :=
  cs4F (w - i) i i (n - w - i) w (fun z0 z1 z2 z3 =>
    lsumF B (fun g => gEF (tabG g.P1.t w) g.k g.h z0 z1 z2 z3 (w - i - z0) (i - z1) (i - z2) (n - w - i - z3)))

def leafH (G : HoleG) (P0 P1 P2 P3 s0 s1 s2 s3 : Nat) : Int :=
  lsumF G.es (fun e => phiHF (tabG e.P.t G.j) e.k e.h P0 P1 P2 P3 s0 s1 s2 s3)

def Psi2F (n w : Nat) (G : HoleG) (i : Nat) : Int :=
  cs4F (w - i) i i (n - w - i) G.j (fun s0 s1 s2 s3 => leafH G (w - i) i i (n - w - i) s0 s1 s2 s3)

def Psi3F (n w : Nat) (G : HoleG) (τ : T4) : Int :=
  ps8F τ.t (w - τ.a - τ.t) (w - τ.b - τ.t) (τ.a + τ.b + τ.t - w) (w - τ.c - τ.t) (τ.a + τ.c + τ.t - w)
    (τ.b + τ.c + τ.t - w) (n - τ.a - τ.b - τ.c - τ.t) G.j G.r G.q
    (fun s0 s1 s2 s3 => leafH G (w - τ.c) τ.c τ.c (n - w - τ.c) s0 s1 s2 s3)

def holesTF (n w : Nat) (H : List HoleG) (τ : T4) : Int :=
  lsumF H (fun G => Int.sub (match Nat.beq τ.c 0 with
    | true => Int.mul (Int.ofNat G.q) (Psi2F n w G τ.a)
    | false => 0) (Psi3F n w G τ))

def rowsTF (w T : Nat) (R : List (Nat × List RowD)) (τ : T4) : Int :=
  lsumF R (fun g => match Nat.beq τ.c 0 || Nat.beq τ.a g.1 with
    | true => lsumF g.2 (fun r => semRow w T g.1 r τ)
    | false => 0)

def rows0TF (n w T : Nat) (R : List Row0) (τ : T4) : Int :=
  match Nat.beq τ.c 0 with
  | true => lsumF R (fun r => semRow0 n w T r τ)
  | false => 0

def EF (C : Cert) (τ : T4) : Int :=
  Int.add (Int.add (Int.add (Int.add (baseTF C.n C.w C.base τ)
    (match Nat.beq τ.c 0 with
      | true => GwF C.n C.w C.base τ.a
      | false => 0))
    (holesTF C.n C.w C.holes τ)) (rowsTF C.w C.T C.rows τ)) (rows0TF C.n C.w C.T C.rows0 τ)

/-! ## the two forms agree -/

theorem beq0_match (c : Nat) (A B : Int) :
    (match Nat.beq c 0 with | true => A | false => B) = if c = 0 then A else B := by
  by_cases h : c = 0
  · subst h; rfl
  · have : Nat.beq c 0 = false := by
      cases e : Nat.beq c 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e) h
    rw [this]; simp [h]

theorem cs4F_congr (s0 s1 s2 s3 j : Nat) {G G' : Nat → Nat → Nat → Nat → Int}
    (h : ∀ a b c d, G a b c d = G' a b c d) : cs4F s0 s1 s2 s3 j G = cs4F s0 s1 s2 s3 j G' := by
  have : G = G' := funext (fun a => funext (fun b => funext (fun c => funext (fun d => h a b c d))))
  rw [this]

theorem ps8F_congr (s0 s1 s2 s3 s4 s5 s6 s7 j r q : Nat) {G G' : Nat → Nat → Nat → Nat → Int}
    (h : ∀ a b c d, G a b c d = G' a b c d) :
    ps8F s0 s1 s2 s3 s4 s5 s6 s7 j r q G = ps8F s0 s1 s2 s3 s4 s5 s6 s7 j r q G' := by
  have : G = G' := funext (fun a => funext (fun b => funext (fun c => funext (fun d => h a b c d))))
  rw [this]

theorem tB_eq {w : Nat} {g : BaseG} (hg : baseOK w g = true) :
    tabG g.tB w = fun x y => g.P0.M x y - g.P1.M x y := by
  simp only [baseOK, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨h0, h1⟩, _⟩, _⟩, ht⟩ := hg
  have l0 := Nat.eq_of_beq_eq_true h0
  have l1 := Nat.eq_of_beq_eq_true h1
  funext x y
  unfold PSDT.M; rw [l0, l1]
  have key : ∀ x y, x ≤ y → y ≤ w → tabG g.tB w x y = tabG g.P0.t w x y - tabG g.P1.t w x y := by
    intro x y hxy hy
    have := eq_of_beq (triChk_sound ht x y hxy hy)
    rw [this]; rfl
  by_cases h : x ≤ w ∧ y ≤ w
  · rcases Nat.le_total x y with hxy | hxy
    · exact key x y hxy h.2
    · rw [tabG_symm, key y x hxy h.1, tabG_symm g.P0.t, tabG_symm g.P1.t]
  · rw [tabG_out h, tabG_out h, tabG_out h]; rfl

theorem P1_eq {w : Nat} {g : BaseG} (hg : baseOK w g = true) : g.P1.M = tabG g.P1.t w := by
  simp only [baseOK, Bool.and_eq_true] at hg
  funext x y; unfold PSDT.M; rw [Nat.eq_of_beq_eq_true hg.1.1.1.2]

theorem PH_eq {j : Nat} {e : HoleE} (he : holeEOK j e = true) : e.P.M = tabG e.P.t j := by
  simp only [holeEOK, Bool.and_eq_true] at he
  funext x y; unfold PSDT.M; rw [Nat.eq_of_beq_eq_true he.1]

theorem gB_sub (n w : Nat) (M0 M1 : Nat → Nat → Int) (k h : Nat) (τ : T4) :
    gB n w (fun x y => M0 x y - M1 x y) k h τ = gB n w M0 k h τ - gB n w M1 k h τ := by
  unfold gB gE; simp only [Int.sub_mul]

theorem semBase_eq {n w : Nat} {g : BaseG} (hg : baseOK w g = true) (τ : T4) :
    semBase n w g τ = gB n w (tabG g.tB w) g.k g.h τ
      + (if τ.c = 0 then Gw n w (tabG g.P1.t w) g.k g.h τ.a else 0) := by
  rw [tB_eq hg, gB_sub, ← P1_eq hg]
  unfold semBase
  omega

theorem base_sum (n w : Nat) (B : List BaseG) (hB : B.all (baseOK w) = true) (τ : T4) :
    lsumf B (fun g => semBase n w g τ)
      = baseTF n w B τ + (match Nat.beq τ.c 0 with | true => GwF n w B τ.a | false => 0) := by
  rw [lsumf_congr (fun g hg => semBase_eq (all_mem hB g hg) τ), lsumf_add, beq0_match]
  congr 1
  · unfold baseTF; rw [lsumF_eq]; apply lsumf_congr; intro g _
    rw [gEF_eq]; rfl
  · by_cases h : τ.c = 0
    · simp only [h, ite_true]
      unfold GwF Gw
      rw [← compSum_lsumf]
      show compSum [w - τ.a, τ.a, τ.a, n - w - τ.a] w _ = _
      rw [cs4F_eq]
      apply cs4F_congr; intro z0 z1 z2 z3
      rw [lsumF_eq]; apply lsumf_congr; intro g _
      rw [gEF_eq]; rfl
    · simp only [h, ite_false]; exact lsumf_zero B

theorem semHole_eq {n w : Nat} (G : HoleG) {e : HoleE} (he : holeEOK G.j e = true) (τ : T4) :
    semHole n w G e τ = (if τ.c = 0 then (G.q : Int) * Psi2 n w (tabG e.P.t G.j) e.k e.h G.j τ.a else 0)
      - Psi3 n w (tabG e.P.t G.j) e.k e.h G.j G.r G.q τ := by
  unfold semHole; rw [PH_eq he]

theorem hole_sum (n w : Nat) (G : HoleG) (hG : G.es.all (holeEOK G.j) = true) (τ : T4) :
    lsumf G.es (fun e => semHole n w G e τ)
      = Int.sub (match Nat.beq τ.c 0 with
        | true => Int.mul (Int.ofNat G.q) (Psi2F n w G τ.a)
        | false => 0) (Psi3F n w G τ) := by
  rw [lsumf_congr (fun e he => semHole_eq G (all_mem hG e he) τ), beq0_match, i_sub]
  rw [show (fun e : HoleE => (if τ.c = 0 then (G.q : Int) * Psi2 n w (tabG e.P.t G.j) e.k e.h G.j τ.a else 0)
      - Psi3 n w (tabG e.P.t G.j) e.k e.h G.j G.r G.q τ)
      = (fun e : HoleE => (if τ.c = 0 then (G.q : Int) * Psi2 n w (tabG e.P.t G.j) e.k e.h G.j τ.a else 0)
      + (-1) * Psi3 n w (tabG e.P.t G.j) e.k e.h G.j G.r G.q τ) from funext (fun e => by omega)]
  rw [lsumf_add, lsumf_mul]
  have h3 : lsumf G.es (fun e => Psi3 n w (tabG e.P.t G.j) e.k e.h G.j G.r G.q τ) = Psi3F n w G τ := by
    unfold Psi3F Psi3 leafH
    rw [← compSum_lsumf]
    rw [compSum_congr _ _ (G := fun y => om G.r G.q (zsum4 y)
      * lsumf G.es (fun e => phiH (tabG e.P.t G.j) e.k e.h (cellsZX n w τ.c) (fold8 y))) (fun y => by
        rw [← lsumf_mul])]
    show compSum [τ.t, w - τ.a - τ.t, w - τ.b - τ.t, τ.a + τ.b + τ.t - w, w - τ.c - τ.t, τ.a + τ.c + τ.t - w,
      τ.b + τ.c + τ.t - w, n - τ.a - τ.b - τ.c - τ.t] G.j _ = _
    refine (ps8F_eq _ _ _ _ _ _ _ _ _ _ _
      (fun s => lsumf G.es (fun e => phiH (tabG e.P.t G.j) e.k e.h (cellsZX n w τ.c) s))).trans ?_
    apply ps8F_congr; intro s0 s1 s2 s3
    try dsimp only
    rw [lsumF_eq]; apply lsumf_congr; intro e _
    exact phiHF_eq _ _ _ _ _ _ _ _ _ _ _
  rw [h3]
  by_cases h : τ.c = 0
  · simp only [h, ite_true, i_mul, i_ofn]
    rw [lsumf_mul]
    have h2 : lsumf G.es (fun e => Psi2 n w (tabG e.P.t G.j) e.k e.h G.j τ.a) = Psi2F n w G τ.a := by
      unfold Psi2F Psi2 leafH
      rw [← compSum_lsumf]
      show compSum [w - τ.a, τ.a, τ.a, n - w - τ.a] G.j _ = _
      rw [cs4F_eq]
      apply cs4F_congr; intro s0 s1 s2 s3
      try dsimp only
      rw [lsumF_eq]; apply lsumf_congr; intro e _
      exact phiHF_eq _ _ _ _ _ _ _ _ _ _ _
    rw [h2]; omega
  · simp only [h, ite_false]
    rw [lsumf_zero]; omega

theorem semRow_zero (w T i : Nat) (r : RowD) (τ : T4) (hc : τ.c ≠ 0) (ha : τ.a ≠ i) : semRow w T i r τ = 0 := by
  cases r <;> simp [semRow, rowMerge, rowWMerge, rowMarg, hc, ha]

theorem semRow0_zero (n w T : Nat) (r : Row0) (τ : T4) (hc : τ.c ≠ 0) : semRow0 n w T r τ = 0 := by
  cases r <;> simp [semRow0, rowK1, rowK2, rowLP, rowMom, hc]

theorem rows_sum (w T : Nat) (R : List (Nat × List RowD)) (τ : T4) :
    lsumf R (fun g => lsumf g.2 (fun r => semRow w T g.1 r τ)) = rowsTF w T R τ := by
  unfold rowsTF; rw [lsumF_eq]; apply lsumf_congr; intro g _
  cases h : (Nat.beq τ.c 0 || Nat.beq τ.a g.1)
  · show _ = (0 : Int)
    simp only [Bool.or_eq_false_iff] at h
    have hc : τ.c ≠ 0 := fun e => by rw [e] at h; exact Bool.noConfusion h.1
    have ha : τ.a ≠ g.1 := fun e => by rw [e, Nat.beq_refl] at h; exact Bool.noConfusion h.2
    exact lsumf_eq_zero (fun r _ => semRow_zero w T g.1 r τ hc ha)
  · show _ = lsumF g.2 _
    rw [lsumF_eq]

theorem rows0_sum (n w T : Nat) (R : List Row0) (τ : T4) :
    lsumf R (fun r => semRow0 n w T r τ) = rows0TF n w T R τ := by
  unfold rows0TF
  by_cases h : τ.c = 0
  · rw [h]; show _ = lsumF R _; rw [lsumF_eq]
  · have : Nat.beq τ.c 0 = false := by
      cases e : Nat.beq τ.c 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e) h
    rw [this]
    exact lsumf_eq_zero (fun r _ => semRow0_zero n w T r τ h)

theorem Etot_eq_EF (C : Cert) (hS : staticOK C = true) (τ : T4) : Etot C τ = EF C τ := by
  simp only [staticOK, rowsOK, Bool.and_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨⟨_, hB⟩, hH⟩, _⟩, _⟩ := hS
  unfold Etot EF
  rw [base_sum C.n C.w C.base hB τ, rows_sum, rows0_sum]
  have hh : lsumf C.holes (fun G => lsumf G.es (fun e => semHole C.n C.w G e τ)) = holesTF C.n C.w C.holes τ := by
    unfold holesTF; rw [lsumF_eq]; apply lsumf_congr; intro G hG
    have := all_mem hH G hG
    simp only [holeOK, Bool.and_eq_true] at this
    exact hole_sum C.n C.w G this.2 τ
  rw [hh]; rfl

end TripleSum
