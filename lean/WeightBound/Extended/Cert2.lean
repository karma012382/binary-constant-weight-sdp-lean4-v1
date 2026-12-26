import WeightBound.Sound
import WeightBound.Extended.Ivl
import WeightBound.Extended.ClipRow
import WeightBound.Extended.Hist
import WeightBound.Extended.Par
/-!
# WeightBound.Extended.Cert2

The base certificate `Cert` with four more row kinds: histogram rows (`HistR`, on all pairs and triples),
and, per shell `i`, general interval rows, clipped projection rows and parent rows (`RowX`).
`Etot2_nonneg`: on a code of exactly `T` words the code-triple sum of the total is nonnegative.
-/
namespace TripleSum

/-- rows of one shell `i` -/
inductive RowX where
  | ivl (s0 s1 s2 s3 r0 r1 r2 r3 : Nat) (cc : CapCert) (Mu Q : Int)
  | clip (q0 q1 q2 q3 v e S : Int) (Z : List (Nat × Nat × Int)) (Mu Qc : Int)
  | par (σ : List Nat) (Mu Q : Int)

/-- a histogram row: `J` of size `j`, level `l`, cap `q`, values `v`, offset `b`; `t` is the table of `histM` -/
structure HistR where
  j : Nat
  l : Nat
  q : Nat
  v : List Int
  b : Int
  t : List (List Int)
  cc : CapCert
  Mu : Int

structure Cert2 where
  C : Cert
  hist : List HistR
  rowsX : List (Nat × List RowX)

/-! ## the total function -/

def semX (n w i : Nat) : RowX → T4 → Int
  | .ivl s0 s1 s2 s3 r0 r1 r2 r3 _ Mu Q, τ => rowIvl n w i s0 s1 s2 s3 r0 r1 r2 r3 Mu Q τ
  | .clip q0 q1 q2 q3 v _ S _ Mu Qc, τ => rowClip n w i q0 q1 q2 q3 S v Mu Qc τ
  | .par σ Mu Q, τ => rowPar w i σ Mu Q τ

def semHist (n w : Nat) (h : HistR) (τ : T4) : Int :=
  h.Mu * ((if τ.c = 0 then (h.q : Int) * Psi2 n w (tabG h.t h.j) 0 0 h.j τ.a else 0)
    - Psi3 n w (tabG h.t h.j) 0 0 h.j h.l 0 τ)

def Etot2 (D : Cert2) (τ : T4) : Int :=
  Etot D.C τ + lsumf D.hist (fun h => semHist D.C.n D.C.w h τ)
    + lsumf D.rowsX (fun g => lsumf g.2 (fun r => semX D.C.n D.C.w g.1 r τ))

/-! ## the finite checks -/

def prodBF : List Nat → List Nat → Nat
  | [], [] => 1
  | s :: ss, z :: zs => Nat.mul (binT s z) (prodBF ss zs)
  | _, _ => 0

theorem prodBF_eq : ∀ (ss zs : List Nat), prodBF ss zs = prodB ss zs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | s :: ss, z :: zs => by
    show Nat.mul (binT s z) (prodBF ss zs) = binom s z * prodB ss zs
    rw [binT_eq, prodBF_eq ss zs]; rfl


def ivA (n w i s0 s1 s2 s3 r0 r1 r2 r3 : Nat) : List (Nat × Nat) :=
  [(ivM (cellsZX n w i) s0 s1 s2 s3 r0 r1 r2 r3, w - (s0 + s1 + s2 + s3))]

/-- `ivF` from the table -/
def ivFF (K : List Nat) (s0 s1 s2 s3 r0 r1 r2 r3 : Nat) : Nat :=
  prodBF K [s0, s1, s2, s3] * prodBF (e8 K [s0, s1, s2, s3]) [0, 0, 0, 0, r0, r1, r2, r3]

theorem ivFF_eq (K : List Nat) (s0 s1 s2 s3 r0 r1 r2 r3 : Nat) :
    ivFF K s0 s1 s2 s3 r0 r1 r2 r3 = ivF K s0 s1 s2 s3 r0 r1 r2 r3 := by
  unfold ivFF ivF; rw [prodBF_eq, prodBF_eq]

def xOK (n w δ i : Nat) : RowX → Bool
  | .ivl s0 s1 s2 s3 r0 r1 r2 r3 cc Mu Q =>
    decide (ivLe (cellsZX n w i) s0 s1 s2 s3 r0 r1 r2 r3) && capChk (2 * δ) (ivA n w i s0 s1 s2 s3 r0 r1 r2 r3) cc
      && decide (0 ≤ Mu)
      && decide (Mu * ((capVal (ivA n w i s0 s1 s2 s3 r0 r1 r2 r3) cc * ivFF (cellsZX n w i) s0 s1 s2 s3 r0 r1 r2 r3 : Nat) : Int) ≤ Q)
  | .clip q0 q1 q2 q3 v e S Z Mu Qc =>
    clipChk n w δ (cellsZX n w i) q0 q1 q2 q3 v e S Z && decide (0 ≤ Mu) && decide (Mu * e ≤ Qc)
  | .par σ Mu Q => decide (σ.length = 4) && decide (0 ≤ Mu) && decide (Mu * (prodBF (cellsZX n w i) σ : Int) ≤ Q)

def histOK (n w δ T : Nat) (h : HistR) : Bool :=
  capChk (2 * δ) [(h.j, h.l), (n - h.j, w - h.l)] h.cc && decide (capVal [(h.j, h.l), (n - h.j, w - h.l)] h.cc ≤ h.q)
    && triChk h.j (fun x y => tabG h.t h.j x y == histM T h.v h.b x y) && decide (0 ≤ h.Mu)

def rowsXOK (n w δ : Nat) (R : List (Nat × List RowX)) : Bool := R.all (fun g => g.2.all (xOK n w δ g.1))

def staticOK2 (D : Cert2) : Bool :=
  staticOK D.C && D.hist.all (histOK D.C.n D.C.w D.C.δ D.C.T) && rowsXOK D.C.n D.C.w D.C.δ D.rowsX

/-! ## nonnegativity -/

theorem capOK_mono {d : Nat} {A : List (Nat × Nat)} {v q : Nat} (h : CapOK d A v) (hq : v ≤ q) : CapOK d A q := by
  intro n cls φ hF
  have := h n cls φ hF
  omega

theorem histM_symm (T : Nat) (v : List Int) (b : Int) (x y : Nat) : histM T v b x y = histM T v b y x := by
  unfold histM
  rw [Int.mul_right_comm 2 (hy T v b x) (hy T v b y)]
  omega

theorem hist_tab {T : Nat} {h : HistR} (hc : triChk h.j (fun x y => tabG h.t h.j x y == histM T h.v h.b x y) = true) :
    ∀ x y, x ≤ h.j → y ≤ h.j → tabG h.t h.j x y = histM T h.v h.b x y := by
  intro x y hx hy
  rcases Nat.le_total x y with hxy | hxy
  · exact eq_of_beq (triChk_sound hc x y hxy hy)
  · rw [tabG_symm, histM_symm]
    exact eq_of_beq (triChk_sound hc y x hxy hx)

theorem hist_part {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (T : Nat) (hT : card n χ = T) (h : HistR)
    (hh : histOK n w δ T h = true) : 0 ≤ S3 n χ (fun Z X Y => semHist n w h (typ n Z X Y)) := by
  simp only [histOK, Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hh
  unfold semHist
  rw [S3_mul]
  exact Int.mul_nonneg h4 (hist_ok hC T hT h.v h.b (tabG h.t h.j) h.j h.l h.q (hist_tab h3)
    (capOK_mono (cap_sound _ h.cc _ h1) h2))

theorem x_part {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (i : Nat) (r : RowX)
    (hr : xOK n w δ i r = true) : 0 ≤ S3 n χ (fun Z X Y => semX n w i r (typ n Z X Y)) := by
  cases r with
  | ivl s0 s1 s2 s3 r0 r1 r2 r3 cc Mu Q =>
    simp only [xOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hr
    rw [ivFF_eq] at h4
    exact ivl_ok hC i s0 s1 s2 s3 r0 r1 r2 r3 h1 _ (cap_sound _ cc _ h2) Mu Q h3 h4
  | clip q0 q1 q2 q3 v e S Z Mu Qc =>
    simp only [xOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨h1, h2⟩, h3⟩ := hr
    exact clip_ok hC i q0 q1 q2 q3 v e S Z h1 Mu Qc h2 h3
  | par σ Mu Q =>
    simp only [xOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨h1, h2⟩, h3⟩ := hr
    rw [prodBF_eq] at h3
    exact par_ok hC i σ h1 Mu Q h2 h3

theorem Etot2_nonneg (D : Cert2) (hS : staticOK2 D = true) {χ : Word → Bool} (hC : IsCode D.C.n D.C.w D.C.δ χ)
    (hT : card D.C.n χ = D.C.T) : 0 ≤ S3 D.C.n χ (fun Z X Y => Etot2 D (typ D.C.n Z X Y)) := by
  simp only [staticOK2, rowsXOK, Bool.and_eq_true] at hS
  obtain ⟨⟨h0, hH⟩, hR⟩ := hS
  unfold Etot2
  rw [S3_add, S3_add, S3_lsumf, S3_lsumf]
  refine Int.add_nonneg (Int.add_nonneg (Etot_nonneg D.C h0 hC hT) ?_) ?_
  · exact lsumf_nonneg (fun h hm => hist_part hC D.C.T hT h (all_mem hH h hm))
  · apply lsumf_nonneg; intro g hg
    rw [S3_lsumf]
    have := all_mem hR g hg
    exact lsumf_nonneg (fun r hr => x_part hC g.1 r (all_mem this r hr))

end TripleSum
