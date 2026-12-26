import WeightBound.Fast
/-!
# WeightBound.Cert

A certificate: block matrices given as symmetric tables, each with a weighted Gram certificate
`s · M = ∑ d_e v_e v_eᵀ` (`s > 0`, `d_e ≥ 0`), local rows with cap chains and shell rows.  `Etot` is
the total function of a triple type built from the definitions used in the proofs; its code-triple sum
is nonnegative once the finite checks `staticOK` hold.
-/
namespace TripleSum

/-! ## tables with a weighted Gram certificate -/

structure PSDT where
  lim : Nat
  t : List (List Int)
  s : Nat
  rows : List Nat
  D : List (Int × List Int)

def PSDT.M (p : PSDT) (x y : Nat) : Int := tabG p.t p.lim x y

def psdOK (p : PSDT) : Bool :=
  decide (0 < p.s) && p.D.all (fun e => decide (0 ≤ e.1)) && p.rows.all (fun r => Nat.ble r p.lim)
    && triChk p.lim (fun x y => Int.mul (Int.ofNat p.s) (tabG p.t p.lim x y)
      == lsumF p.D (fun e => Int.mul e.1 (Int.mul (vatF p.rows e.2 x) (vatF p.rows e.2 y))))

theorem all_mem {α : Type} {l : List α} {p : α → Bool} (h : l.all p = true) : ∀ x ∈ l, p x = true := by
  simpa using h

theorem psd_eq {p : PSDT} (hp : psdOK p = true) (x y : Nat) :
    (p.s : Int) * p.M x y = lsumf p.D (fun e => e.1 * (vatF p.rows e.2 x * vatF p.rows e.2 y)) := by
  simp only [psdOK, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨_, _⟩, hr⟩, ht⟩ := hp
  unfold PSDT.M
  by_cases h : x ≤ p.lim ∧ y ≤ p.lim
  · have key : ∀ x y, x ≤ y → y ≤ p.lim → (p.s : Int) * tabG p.t p.lim x y
        = lsumf p.D (fun e => e.1 * (vatF p.rows e.2 x * vatF p.rows e.2 y)) := by
      intro x y hxy hy
      have := eq_of_beq (triChk_sound ht x y hxy hy)
      rw [i_mul, i_ofn, lsumF_eq] at this
      rw [this]; apply lsumf_congr; intro e _; rfl
    rcases Nat.le_total x y with hxy | hxy
    · exact key x y hxy h.2
    · rw [tabG_symm, key y x hxy h.1]
      apply lsumf_congr; intro e _; rw [Int.mul_comm (vatF p.rows e.2 y)]
  · rw [tabG_out h, Int.mul_zero]
    symm; apply lsumf_eq_zero; intro e _
    by_cases hx : x ≤ p.lim
    · have hy : p.lim < y := by omega
      rw [vatF_out p.rows e.2 y (memN_out hr hy)]; simp
    · rw [vatF_out p.rows e.2 x (memN_out hr (by omega))]; simp

/-! ## functionals linear in the block matrix -/

def LinF (F : (Nat → Nat → Int) → Int) : Prop :=
  (∀ (D : List (Int × List Int)) (N : List Int → Nat → Nat → Int),
      F (fun x y => lsumf D (fun e => e.1 * N e.2 x y)) = lsumf D (fun e => e.1 * F (N e.2)))
  ∧ (∀ (c : Int) (M : Nat → Nat → Int), F (fun x y => c * M x y) = c * F M)

theorem LinF_congr {F G : (Nat → Nat → Int) → Int} (h : ∀ M, F M = G M) (hG : LinF G) : LinF F := by
  have : F = G := funext h
  rw [this]; exact hG

theorem LinF_pt (x y : Nat) (c : Int) : LinF (fun M => M x y * c) := by
  constructor
  · intro D N; dsimp only
    rw [lsumf_mul_right]; apply lsumf_congr; intro e _; rw [Int.mul_assoc]
  · intro c' M; dsimp only; rw [Int.mul_assoc]

theorem LinF_sub {F G : (Nat → Nat → Int) → Int} (hF : LinF F) (hG : LinF G) : LinF (fun M => F M - G M) := by
  constructor
  · intro D N; dsimp only
    rw [hF.1, hG.1]
    have : ∀ e : Int × List Int, e.1 * (F (N e.2) - G (N e.2)) = e.1 * F (N e.2) + (-1) * (e.1 * G (N e.2)) := by
      intro e; rw [Int.mul_sub]; omega
    rw [lsumf_congr (fun e _ => this e), lsumf_add, lsumf_mul]; omega
  · intro c M; dsimp only; rw [hF.2, hG.2, Int.mul_sub]

theorem LinF_cmul (q : Int) {F : (Nat → Nat → Int) → Int} (hF : LinF F) : LinF (fun M => q * F M) := by
  constructor
  · intro D N; dsimp only
    rw [hF.1, ← lsumf_mul]; apply lsumf_congr; intro e _; rw [Int.mul_left_comm]
  · intro c M; dsimp only; rw [hF.2, Int.mul_left_comm]

theorem LinF_ite (P : Prop) [Decidable P] {F : (Nat → Nat → Int) → Int} (hF : LinF F) :
    LinF (fun M => if P then F M else 0) := by
  by_cases h : P
  · simp only [h, ite_true]; exact hF
  · simp only [h, ite_false]
    constructor
    · intro D N; symm; apply lsumf_eq_zero; intro e _; exact Int.mul_zero _
    · intro c M; exact (Int.mul_zero _).symm

theorem LinF_compSum (L : List Nat) (j : Nat) (G : (Nat → Nat → Int) → List Nat → Int)
    (hG : ∀ z, LinF (fun M => G M z)) : LinF (fun M => compSum L j (G M)) := by
  constructor
  · intro D N; dsimp only
    rw [compSum_congr L j (fun z => (hG z).1 D N), compSum_lsumf]
    apply lsumf_congr; intro e _; exact compSum_mul L j e.1 (G (N e.2))
  · intro c M; dsimp only
    rw [compSum_congr L j (fun z => (hG z).2 c M), compSum_mul]

theorem LinF_S3 (n : Nat) (χ : Word → Bool) (Φ : (Nat → Nat → Int) → Word → Word → Word → Int)
    (h : ∀ Z X Y, LinF (fun M => Φ M Z X Y)) : LinF (fun M => S3 n χ (Φ M)) := by
  constructor
  · intro D N; dsimp only
    rw [S3_congr (fun Z X Y _ _ _ => (h Z X Y).1 D N), S3_lsumf]
    apply lsumf_congr; intro e _; exact S3_mul n χ e.1 (Φ (N e.2))
  · intro c M; dsimp only
    rw [S3_congr (fun Z X Y _ _ _ => (h Z X Y).2 c M), S3_mul]

theorem LinF_pt2 (x y : Nat) (c d : Int) : LinF (fun M => M x y * c * d) :=
  LinF_congr (fun _ => Int.mul_assoc _ _ _) (LinF_pt x y (c * d))

theorem gB_LinF (n w k h : Nat) (τ : T4) : LinF (fun M => gB n w M k h τ) := by
  unfold gB gE; exact LinF_pt2 _ _ _ _

theorem Gw_LinF (n w k h i : Nat) : LinF (fun M => Gw n w M k h i) := by
  unfold Gw
  apply LinF_compSum; intro z
  unfold gZ gE; exact LinF_pt2 _ _ _ _

theorem phiH_LinF (k h : Nat) (P s : List Nat) : LinF (fun M => phiH M k h P s) := by
  unfold phiH; exact LinF_pt2 _ _ _ _

theorem Psi2_LinF (n w k h j i : Nat) : LinF (fun M => Psi2 n w M k h j i) := by
  unfold Psi2
  exact LinF_compSum _ j _ (fun z => phiH_LinF k h _ z)

theorem Psi3_LinF (n w k h j r q : Nat) (τ : T4) : LinF (fun M => Psi3 n w M k h j r q τ) := by
  unfold Psi3
  exact LinF_compSum _ j _ (fun y => LinF_cmul _ (phiH_LinF k h _ _))

/-- a functional linear in the matrix and nonnegative on rank-one Gram matrices is nonnegative on a
certified table -/
theorem psd_nonneg {Φ : (Nat → Nat → Int) → Int} (hF : LinF Φ) (h1 : ∀ r : Nat → Int, 0 ≤ Φ (fun x y => r x * r y))
    {p : PSDT} (hp : psdOK p = true) : 0 ≤ Φ p.M := by
  have hD : ∀ e ∈ p.D, 0 ≤ e.1 := by
    have h' := hp
    simp only [psdOK, Bool.and_eq_true, decide_eq_true_eq] at h'
    intro e he; have := all_mem h'.1.1.2 e he; simpa using this
  have hs : 0 < (p.s : Int) := by
    have h' := hp
    simp only [psdOK, Bool.and_eq_true, decide_eq_true_eq] at h'
    exact Int.ofNat_lt.mpr h'.1.1.1
  have e1 : (fun x y => (p.s : Int) * p.M x y)
      = (fun x y => lsumf p.D (fun e => e.1 * (fun v x y => vatF p.rows v x * vatF p.rows v y) e.2 x y)) :=
    funext (fun x => funext (fun y => psd_eq hp x y))
  have e2 : (p.s : Int) * Φ p.M = lsumf p.D (fun e => e.1 * Φ (fun x y => vatF p.rows e.2 x * vatF p.rows e.2 y)) := by
    rw [← hF.2, e1]; exact hF.1 p.D (fun v x y => vatF p.rows v x * vatF p.rows v y)
  have hnn : 0 ≤ lsumf p.D (fun e => e.1 * Φ (fun x y => vatF p.rows e.2 x * vatF p.rows e.2 y)) :=
    lsumf_nonneg (fun e he => Int.mul_nonneg (hD e he) (h1 _))
  rw [← e2] at hnn
  rcases Int.lt_or_le (Φ p.M) 0 with hl | hl
  · have := Int.mul_neg_of_pos_of_neg hs hl; omega
  · exact hl

theorem rankOne_gram (r : Nat → Int) (x y : Nat) : r x * r y = lsumf [r] (fun v => v x * v y) := by
  rw [lsumf_cons, lsumf_nil, Int.add_zero]

/-! ## the certificate -/

/-- the base blocks of one degree pair `(k, h)`: prime block `P0`, block `P1` with the pair term, and the
table of `P0 - P1` -/
structure BaseG where
  k : Nat
  h : Nat
  P0 : PSDT
  P1 : PSDT
  tB : List (List Int)

structure HoleE where
  k : Nat
  h : Nat
  P : PSDT

structure HoleG where
  j : Nat
  r : Nat
  q : Nat
  es : List HoleE

/-- rows of one shell `i` -/
inductive RowD where
  | merge (m0 m1 m2 m3 : Nat) (x : List Nat) (A : List (Nat × Nat)) (cc : CapCert) (Mu Q : Int)
  | wmerge (m0 m1 m2 m3 : Nat) (x : List Nat) (h : Nat) (A : List (Nat × Nat)) (cc : CapCert) (Mu Q : Int)
  | marg (s : Int)

/-- rows that live on the pairs `X = Y` only -/
inductive Row0 where
  | kkt1 (i : Nat) (cc : CapCert) (Mu Q : Int)
  | kkt2 (i1 i2 c2 q : Nat) (cc1 cc2 : CapCert) (L : List (List Nat × List (Nat × Nat) × CapCert)) (Mu Q : Int)
  | lp (k : Nat) (Mu : Int)
  | mom (k z : Nat) (Mu : Int)

structure Cert where
  n : Nat
  w : Nat
  δ : Nat
  T : Nat
  base : List BaseG
  holes : List HoleG
  rows : List (Nat × List RowD)
  rows0 : List Row0

/-! ## the total function -/

def semBase (n w : Nat) (g : BaseG) (τ : T4) : Int :=
  gB n w g.P0.M g.k g.h τ + ((if τ.c = 0 then Gw n w g.P1.M g.k g.h τ.a else 0) - gB n w g.P1.M g.k g.h τ)

def semHole (n w : Nat) (G : HoleG) (e : HoleE) (τ : T4) : Int :=
  (if τ.c = 0 then (G.q : Int) * Psi2 n w e.P.M e.k e.h G.j τ.a else 0) - Psi3 n w e.P.M e.k e.h G.j G.r G.q τ

def semRow (w T i : Nat) : RowD → T4 → Int
  | .merge m0 m1 m2 m3 x _ _ Mu Q, τ => rowMerge w i [m0, m1, m2, m3] x Mu Q τ
  | .wmerge m0 m1 m2 m3 x h _ _ Mu Q, τ => rowWMerge w i [m0, m1, m2, m3] x h Mu Q τ
  | .marg s, τ => rowMarg T i s τ

def semRow0 (n w T : Nat) : Row0 → T4 → Int
  | .kkt1 i _ Mu Q, τ => rowK1 i Mu Q τ
  | .kkt2 i1 i2 c2 _ _ _ _ Mu Q, τ => rowK2 i1 i2 c2 Mu Q τ
  | .lp k Mu, τ => rowLP n w k Mu τ
  | .mom k z Mu, τ => rowMom n w T k z Mu τ

def Etot (C : Cert) (τ : T4) : Int :=
  lsumf C.base (fun g => semBase C.n C.w g τ)
  + lsumf C.holes (fun G => lsumf G.es (fun e => semHole C.n C.w G e τ))
  + lsumf C.rows (fun g => lsumf g.2 (fun r => semRow C.w C.T g.1 r τ))
  + lsumf C.rows0 (fun r => semRow0 C.n C.w C.T r τ)

/-! ## the finite checks -/

def baseOK (w : Nat) (g : BaseG) : Bool :=
  Nat.beq g.P0.lim w && Nat.beq g.P1.lim w && psdOK g.P0 && psdOK g.P1
    && triChk w (fun x y => tabG g.tB w x y == Int.sub (tabG g.P0.t w x y) (tabG g.P1.t w x y))

def holeEOK (j : Nat) (e : HoleE) : Bool := Nat.beq e.P.lim j && psdOK e.P

def holeOK (n w δ : Nat) (G : HoleG) : Bool :=
  decide (G.j + (w - δ) ≤ 2 * G.r)
    && decide ((0 < G.j - G.r ∧ G.j / (G.j - G.r) ≤ G.q) ∨ (0 < w - G.r ∧ (n - G.j) / (w - G.r) ≤ G.q))
    && G.es.all (holeEOK G.j)

def wA (m0 m1 m2 m3 h : Nat) (A : List (Nat × Nat)) : List (Nat × Nat) :=
  rset A ([m0, m1, m2, m3].getD h 0) ((rget A ([m0, m1, m2, m3].getD h 0)).1 - 1, (rget A ([m0, m1, m2, m3].getD h 0)).2 - 1)

def rowOK (n w δ i : Nat) : RowD → Bool
  | .merge m0 m1 m2 m3 x A cc Mu Q =>
    regOK [m0, m1, m2, m3] (cellsZX n w i) x A && capChk (2 * δ) A cc && decide (0 ≤ Mu)
      && decide (Mu * (capVal A cc : Int) ≤ Q)
  | .wmerge m0 m1 m2 m3 x h A cc Mu Q =>
    regOK [m0, m1, m2, m3] (cellsZX n w i) x A && decide (h < 4) && capChk (2 * δ) (wA m0 m1 m2 m3 h A) cc
      && decide (0 ≤ Mu) && decide (Mu * (((cellsZX n w i).getD h 0 * capVal (wA m0 m1 m2 m3 h A) cc : Nat) : Int) ≤ Q)
  | .marg _ => true

def row0OK (n w δ : Nat) : Row0 → Bool
  | .kkt1 i cc Mu Q =>
    capChk (2 * δ) [(w, w - i), (n - w, i)] cc && decide (0 ≤ Mu)
      && decide (Mu * (capVal [(w, w - i), (n - w, i)] cc : Int) ≤ Q)
  | .kkt2 i1 i2 c2 q cc1 cc2 L Mu Q =>
    capChk (2 * δ) [(w, w - i1), (n - w, i1)] cc1 && decide (capVal [(w, w - i1), (n - w, i1)] cc1 ≤ q)
      && capChk (2 * δ) [(w, w - i2), (n - w, i2)] cc2 && decide (capVal [(w, w - i2), (n - w, i2)] cc2 ≤ 1)
      && covOK n w δ i1 i2 (L.map Prod.fst) && patsOK n w δ i2 L && decide (patsVal L + c2 ≤ q)
      && decide (0 ≤ Mu) && decide (Mu * (q : Int) ≤ Q)
  | .lp _ Mu => decide (0 ≤ Mu)
  | .mom _ _ Mu => decide (0 ≤ Mu)

def rowsOK (n w δ : Nat) (R : List (Nat × List RowD)) : Bool := R.all (fun g => g.2.all (rowOK n w δ g.1))

def staticOK (C : Cert) : Bool :=
  decide (C.δ ≤ C.w) && C.base.all (baseOK C.w) && C.holes.all (holeOK C.n C.w C.δ)
    && rowsOK C.n C.w C.δ C.rows && C.rows0.all (row0OK C.n C.w C.δ)

/-! ## nonnegativity of the code-triple sum -/

theorem base_part {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (g : BaseG) (hg : baseOK w g = true) :
    0 ≤ S3 n χ (fun Z X Y => semBase n w g (typ n Z X Y)) := by
  simp only [baseOK, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨_, _⟩, h0⟩, h1⟩, _⟩ := hg
  unfold semBase
  rw [S3_add]
  apply Int.add_nonneg
  · refine psd_nonneg (Φ := fun M => S3 n χ (fun Z X Y => gB n w M g.k g.h (typ n Z X Y)))
      (LinF_S3 n χ _ (fun Z X Y => gB_LinF n w g.k g.h _)) (fun r => ?_) h0
    exact base0_ok hC _ [r] (fun x y _ _ => rankOne_gram r x y) g.k g.h
  · refine psd_nonneg (Φ := fun M => S3 n χ (fun Z X Y => (if (typ n Z X Y).c = 0 then Gw n w M g.k g.h (typ n Z X Y).a else 0)
        - gB n w M g.k g.h (typ n Z X Y)))
      (LinF_S3 n χ _ (fun Z X Y => LinF_sub (LinF_ite _ (Gw_LinF n w g.k g.h _)) (gB_LinF n w g.k g.h _))) (fun r => ?_) h1
    exact base1_ok hC _ [r] (fun x y _ _ => rankOne_gram r x y) g.k g.h

theorem hole_part {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (hδ : δ ≤ w) (G : HoleG)
    (hG : holeOK n w δ G = true) (e : HoleE) (he : e ∈ G.es) :
    0 ≤ S3 n χ (fun Z X Y => semHole n w G e (typ n Z X Y)) := by
  simp only [holeOK, Bool.and_eq_true, decide_eq_true_eq] at hG
  obtain ⟨⟨hr, hq⟩, hes⟩ := hG
  have he' := all_mem hes e he
  simp only [holeEOK, Bool.and_eq_true] at he'
  unfold semHole
  refine psd_nonneg (Φ := fun M => S3 n χ (fun Z X Y => (if (typ n Z X Y).c = 0 then (G.q : Int) * Psi2 n w M e.k e.h G.j (typ n Z X Y).a else 0)
      - Psi3 n w M e.k e.h G.j G.r G.q (typ n Z X Y)))
    (LinF_S3 n χ _ (fun Z X Y => LinF_sub (LinF_ite _ (LinF_cmul _ (Psi2_LinF n w e.k e.h G.j _)))
      (Psi3_LinF n w e.k e.h G.j G.r G.q _))) (fun r => ?_) he'.2
  exact hole_ok hC _ [r] (fun x y _ _ => rankOne_gram r x y) e.k e.h G.r G.q hr hδ hq

theorem row_part {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (T : Nat) (hT : card n χ = T) (i : Nat)
    (r : RowD) (hr : rowOK n w δ i r = true) : 0 ≤ S3 n χ (fun Z X Y => semRow w T i r (typ n Z X Y)) := by
  cases r with
  | merge m0 m1 m2 m3 x A cc Mu Q =>
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hr
    exact merge_ok hC i m0 m1 m2 m3 x A (capVal A cc) h1 (cap_sound _ cc A h2) Mu Q h3 h4
  | wmerge m0 m1 m2 m3 x h A cc Mu Q =>
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hr
    exact wmerge_ok hC i m0 m1 m2 m3 x A h1 h h2 _ (cap_sound _ cc _ h3) Mu Q h4 h5
  | marg s => exact marg_ok hC T hT i s

theorem row0_part {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (T : Nat) (hT : card n χ = T)
    (r : Row0) (hr : row0OK n w δ r = true) : 0 ≤ S3 n χ (fun Z X Y => semRow0 n w T r (typ n Z X Y)) := by
  cases r with
  | kkt1 i cc Mu Q =>
    simp only [row0OK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨h1, h2⟩, h3⟩ := hr
    exact kkt1_ok hC i _ (cap_sound _ cc _ h1) Mu Q h2 h3
  | kkt2 i1 i2 c2 q cc1 cc2 L Mu Q =>
    simp only [row0OK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hr
    exact kkt2_ok hC i1 i2 c2 q _ _ (cap_sound _ cc1 _ h1) h2 (cap_sound _ cc2 _ h3) h4 L h5 h6 h7 Mu Q h8 h9
  | lp k Mu =>
    simp only [row0OK, decide_eq_true_eq] at hr
    exact lp_ok hC k Mu hr
  | mom k z Mu =>
    simp only [row0OK, decide_eq_true_eq] at hr
    exact mom_ok hC T hT k z Mu hr

theorem Etot_nonneg (C : Cert) (hS : staticOK C = true) {χ : Word → Bool} (hC : IsCode C.n C.w C.δ χ)
    (hT : card C.n χ = C.T) : 0 ≤ S3 C.n χ (fun Z X Y => Etot C (typ C.n Z X Y)) := by
  simp only [staticOK, rowsOK, Bool.and_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨⟨hδ, hB⟩, hH⟩, hR⟩, hR0⟩ := hS
  unfold Etot
  rw [S3_add, S3_add, S3_add, S3_lsumf, S3_lsumf, S3_lsumf, S3_lsumf]
  refine Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ?_ ?_) ?_) ?_
  · exact lsumf_nonneg (fun g hg => base_part hC g (all_mem hB g hg))
  · apply lsumf_nonneg; intro G hG
    rw [S3_lsumf]
    exact lsumf_nonneg (fun e he => hole_part hC hδ G (all_mem hH G hG) e he)
  · apply lsumf_nonneg; intro g hg
    rw [S3_lsumf]
    have := all_mem hR g hg
    exact lsumf_nonneg (fun r hr => row_part hC C.T hT g.1 r (all_mem this r hr))
  · exact lsumf_nonneg (fun r hr => row0_part hC C.T hT r (all_mem hR0 r hr))

end TripleSum
