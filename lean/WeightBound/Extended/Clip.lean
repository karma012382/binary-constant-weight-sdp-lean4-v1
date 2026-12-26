import WeightBound.Extended.Ivl
/-!
# WeightBound.Extended.Clip

**Clipped projection rows.**  Fix code words `Z, X` at distance `i`, their four cells (sizes `K`) and an
integer weight `q_g` per cell.  The score of a word `Y` is `Σ_x q(x) (2 Y_x - 1) = Σ_g q_g (2 p_g - K_g)`.
For the `k` code words `Y` with `S · score(Y) > v` let `R` be the sum of their scores; then
`Σ_Y max(0, S · score(Y) - v) = S R - v k`, and the check gives `S R - v k ≤ e`:

* `k ≥ K` (`K` = length of the list `Z`): Cauchy–Schwarz for the vectors `n q - m` and `n u - k t`, where
  `u_x = 2 c_x - k`, `c_x` the column sums, `Σ c_x = w k`, `Σ c_x² ≤ w k² - δ k (k-1)`, and the quadratic
  `U k² + V k + E²` is nonnegative for `k ≥ K`;
* `k < K`: `b Σ q c ≤ Σ_x max_{0 ≤ r ≤ k} ((b q_x - c) r - a r²) + a Σ c² + c Σ c` with the entry `(a, b, c)`
  of the list at place `k`.
-/
namespace TripleSum

/-! ## sums over positions -/

theorem psum_const (n : Nat) (c : Int) : psum n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [psum]
  | succ n ih => simp only [psum]; rw [ih]; push_cast; grind

theorem psum_ge_term {n : Nat} {f : Nat → Int} (h : ∀ p, p < n → 0 ≤ f p) {x : Nat} (hx : x < n) :
    f x ≤ psum n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [psum]
    by_cases e : x = n
    · subst e; have := psum_nonneg (n := x) (f := f) (fun p hp => h p (by omega)); omega
    · have := ih (fun p hp => h p (by omega)) (by omega); have := h n (by omega); omega

/-- integer Cauchy–Schwarz -/
theorem psum_cs (n : Nat) (a b : Nat → Int) :
    psum n (fun x => a x * b x) * psum n (fun x => a x * b x)
      ≤ psum n (fun x => a x * a x) * psum n (fun x => b x * b x) := by
  have hA : 0 ≤ psum n (fun x => a x * a x) := psum_nonneg (fun x _ => sq_nonneg' (a x))
  generalize hAe : psum n (fun x => a x * a x) = A at hA ⊢
  generalize hBe : psum n (fun x => b x * b x) = B
  generalize hCe : psum n (fun x => a x * b x) = C
  have hexp : psum n (fun x => (C * a x - A * b x) * (C * a x - A * b x)) = C * C * A - 2 * C * A * C + A * A * B := by
    have pt : ∀ x, (C * a x - A * b x) * (C * a x - A * b x)
        = (C * C) * (a x * a x) - (2 * C * A) * (a x * b x) + (A * A) * (b x * b x) := by intro x; grind
    rw [psum_congr (fun x _ => pt x), psum_add, psum_sub, psum_mul, psum_mul, psum_mul, hAe, hBe, hCe]
  have h0 : 0 ≤ psum n (fun x => (C * a x - A * b x) * (C * a x - A * b x)) :=
    psum_nonneg (fun x _ => sq_nonneg' _)
  rw [hexp] at h0
  have h1 : 0 ≤ A * (A * B - C * C) := by
    have : A * (A * B - C * C) = C * C * A - 2 * C * A * C + A * A * B := by grind
    rw [this]; exact h0
  rcases Int.lt_or_eq_of_le hA with hpos | hz
  · by_cases hneg : A * B - C * C < 0
    · have := Int.mul_neg_of_pos_of_neg hpos hneg; omega
    · omega
  · -- A = 0: every a x vanishes
    have ha : ∀ x, x < n → a x = 0 := by
      intro x hx
      have := psum_ge_term (f := fun x => a x * a x) (fun p _ => sq_nonneg' (a p)) hx
      rw [hAe, ← hz] at this
      have h2 := sq_nonneg' (a x)
      have h3 : a x * a x = 0 := by omega
      rcases Int.mul_eq_zero.mp h3 with h4 | h4 <;> exact h4
    have hC0 : C = 0 := by
      rw [← hCe, psum_congr (g := fun _ => 0) (fun x hx => by rw [ha x hx, Int.zero_mul]), psum_zero]
    rw [hC0, ← hz]; simp

/-! ## cells -/

def qAt (q0 q1 q2 q3 : Int) : Nat → Int
  | 0 => q0
  | 1 => q1
  | 2 => q2
  | _ => q3

/-- a function of the cell, summed over the positions -/
theorem psum_cls {cls : Nat → Nat} (F : Nat → Int) : ∀ {n : Nat}, (∀ p, p < n → cls p < 4) →
    psum n (fun x => F (cls x)) = (c4 n cls (fun _ => true) 0 : Int) * F 0 + (c4 n cls (fun _ => true) 1 : Int) * F 1
      + (c4 n cls (fun _ => true) 2 : Int) * F 2 + (c4 n cls (fun _ => true) 3 : Int) * F 3
  | 0, _ => by simp [psum, c4, cnt]
  | n+1, hcls => by
    have ih := psum_cls (cls := cls) F (n := n) (fun p hp => hcls p (by omega))
    simp only [psum]; rw [ih]
    unfold c4; simp only [cnt_succ]
    have hc := hcls n (by omega)
    have : cls n = 0 ∨ cls n = 1 ∨ cls n = 2 ∨ cls n = 3 := by omega
    rcases this with e | e | e | e <;> simp [e] <;> push_cast <;> grind

/-- the cell score as a sum over positions -/
def sc4 (K p : List Nat) (q0 q1 q2 q3 : Int) : Int :=
  q0 * (2 * (p.getD 0 0 : Int) - (K.getD 0 0 : Int)) + q1 * (2 * (p.getD 1 0 : Int) - (K.getD 1 0 : Int))
    + q2 * (2 * (p.getD 2 0 : Int) - (K.getD 2 0 : Int)) + q3 * (2 * (p.getD 3 0 : Int) - (K.getD 3 0 : Int))

theorem psum_cls_bI {cls : Nat → Nat} (F : Nat → Int) (Y : Word) : ∀ {n : Nat}, (∀ p, p < n → cls p < 4) →
    psum n (fun x => F (cls x) * bI (Y x)) = (c4 n cls Y 0 : Int) * F 0 + (c4 n cls Y 1 : Int) * F 1
      + (c4 n cls Y 2 : Int) * F 2 + (c4 n cls Y 3 : Int) * F 3
  | 0, _ => by simp [psum, c4, cnt]
  | n+1, hcls => by
    have ih := psum_cls_bI (cls := cls) F Y (n := n) (fun p hp => hcls p (by omega))
    simp only [psum]; rw [ih]
    unfold c4; simp only [cnt_succ]
    have hc := hcls n (by omega)
    have : cls n = 0 ∨ cls n = 1 ∨ cls n = 2 ∨ cls n = 3 := by omega
    cases hY : Y n <;> rcases this with e | e | e | e <;> simp [e, bI] <;> push_cast <;> grind

theorem sc4_psum {n : Nat} {cls : Nat → Nat} (hcls : ∀ p, p < n → cls p < 4) (Y : Word) (q0 q1 q2 q3 : Int) :
    sc4 (sizes n 4 cls) (comps n 4 cls Y) q0 q1 q2 q3 = psum n (fun x => qAt q0 q1 q2 q3 (cls x) * (2 * bI (Y x) - 1)) := by
  have e : ∀ x, qAt q0 q1 q2 q3 (cls x) * (2 * bI (Y x) - 1)
      = 2 * (qAt q0 q1 q2 q3 (cls x) * bI (Y x)) - qAt q0 q1 q2 q3 (cls x) := by intro x; grind
  rw [psum_congr (fun x _ => e x), psum_sub, psum_mul, psum_cls_bI _ Y hcls, psum_cls _ hcls]
  unfold sc4
  rw [comps4_c4, sizes4_get 0 (by omega), sizes4_get 1 (by omega), sizes4_get 2 (by omega), sizes4_get 3 (by omega)]
  simp only [List.getD_cons_zero, List.getD_cons_succ, qAt]
  grind

/-! ## the check -/

def mxv : Nat → Int → Int → Int
  | 0, _, _ => 0
  | k+1, β, a => max (mxv k β a) (β * ((k+1 : Nat) : Int) - a * ((k+1 : Nat) : Int) * ((k+1 : Nat) : Int))

theorem mxv_ge (β a : Int) : ∀ (k r : Nat), r ≤ k → β * (r : Int) - a * (r : Int) * (r : Int) ≤ mxv k β a
  | 0, r, h => by
    have : r = 0 := by omega
    subst this; simp [mxv]
  | k+1, r, h => by
    simp only [mxv]
    by_cases e : r = k + 1
    · subst e; exact Int.le_max_right _ _
    · exact Int.le_trans (mxv_ge β a k r (by omega)) (Int.le_max_left _ _)

def clM (K : List Nat) (q0 q1 q2 q3 : Int) : Int :=
  (K.getD 0 0 : Int) * q0 + (K.getD 1 0 : Int) * q1 + (K.getD 2 0 : Int) * q2 + (K.getD 3 0 : Int) * q3
def clSq (K : List Nat) (q0 q1 q2 q3 : Int) : Int :=
  (K.getD 0 0 : Int) * (q0 * q0) + (K.getD 1 0 : Int) * (q1 * q1) + (K.getD 2 0 : Int) * (q2 * q2)
    + (K.getD 3 0 : Int) * (q3 * q3)
def clT (n w : Nat) : Int := 2 * (w : Int) - (n : Int)
def clTp (n : Nat) (K : List Nat) (q0 q1 q2 q3 : Int) : Int := (n : Int) * clSq K q0 q1 q2 q3 - clM K q0 q1 q2 q3 * clM K q0 q1 q2 q3
def clA (n w : Nat) (K : List Nat) (q0 q1 q2 q3 v S : Int) : Int := (n : Int) * v - S * clM K q0 q1 q2 q3 * clT n w
def clH (n : Nat) (K : List Nat) (q0 q1 q2 q3 S : Int) : Int := S * S * clTp n K q0 q1 q2 q3
def clB (n w δ : Nat) : Int := (n : Int) * ((n : Int) - 4 * (δ : Int)) - clT n w * clT n w
def clU (n w δ : Nat) (K : List Nat) (q0 q1 q2 q3 v S : Int) : Int :=
  clA n w K q0 q1 q2 q3 v S * clA n w K q0 q1 q2 q3 v S - clH n K q0 q1 q2 q3 S * clB n w δ
def clV (n w δ : Nat) (K : List Nat) (q0 q1 q2 q3 v e S : Int) : Int :=
  2 * clA n w K q0 q1 q2 q3 v S * ((n : Int) * e) - 4 * (n : Int) * (δ : Int) * clH n K q0 q1 q2 q3 S

/-- the bound for `k` words from the column sums, entry `(a, b, c)` -/
def rbV (w δ : Nat) (K : List Nat) (q0 q1 q2 q3 : Int) (k a b : Nat) (c : Int) : Int :=
  (a : Int) * ((w : Int) * k * k - (δ : Int) * k * ((k : Int) - 1)) + c * w * k
    + (K.getD 0 0 : Int) * mxv k (b * q0 - c) a + (K.getD 1 0 : Int) * mxv k (b * q1 - c) a
    + (K.getD 2 0 : Int) * mxv k (b * q2 - c) a + (K.getD 3 0 : Int) * mxv k (b * q3 - c) a

def zOK (w δ : Nat) (K : List Nat) (q0 q1 q2 q3 m S v e : Int) : Nat → List (Nat × Nat × Int) → Bool
  | _, [] => true
  | k, (a, b, c) :: Z => decide (0 < b) && decide (S * (2 * (rbV w δ K q0 q1 q2 q3 k a b c / (b : Int)) - m * k) ≤ v * k + e)
      && zOK w δ K q0 q1 q2 q3 m S v e (k+1) Z

theorem zOK_at (w δ : Nat) (K : List Nat) (q0 q1 q2 q3 m S v e : Int) :
    ∀ (Z : List (Nat × Nat × Int)) (k0 : Nat), zOK w δ K q0 q1 q2 q3 m S v e k0 Z = true →
      ∀ k, k0 ≤ k → k < k0 + Z.length → ∃ a b c, 0 < b ∧
        S * (2 * (rbV w δ K q0 q1 q2 q3 k a b c / (b : Int)) - m * k) ≤ v * k + e
  | [], _, _, k, h1, h2 => by simp at h2; omega
  | (a, b, c) :: Z, k0, h, k, h1, h2 => by
    simp only [zOK, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hke : k = k0
    · subst hke; exact ⟨a, b, c, h.1.1, h.1.2⟩
    · exact zOK_at w δ K q0 q1 q2 q3 m S v e Z (k0 + 1) h.2 k (by omega) (by simp at h2; omega)

def clipChk (n w δ : Nat) (K : List Nat) (q0 q1 q2 q3 v e S : Int) (Z : List (Nat × Nat × Int)) : Bool :=
  decide (0 < n) && decide (0 ≤ e) && decide (0 < S) && decide (0 ≤ clTp n K q0 q1 q2 q3)
    && decide (0 ≤ clA n w K q0 q1 q2 q3 v S) && decide (0 ≤ clU n w δ K q0 q1 q2 q3 v S)
    && decide (0 ≤ 2 * clU n w δ K q0 q1 q2 q3 v S * Z.length + clV n w δ K q0 q1 q2 q3 v e S)
    && decide (0 ≤ (clU n w δ K q0 q1 q2 q3 v S * Z.length + clV n w δ K q0 q1 q2 q3 v e S) * Z.length
        + ((n : Int) * e) * ((n : Int) * e))
    && zOK w δ K q0 q1 q2 q3 (clM K q0 q1 q2 q3) S v e 0 Z

/-! ## the large case: pure algebra -/

theorem clip_big (n δ k L R m t Tp v e S U2 U V : Int) (hn : 0 < n) (he : 0 ≤ e) (hS : 0 < S) (hT : 0 ≤ Tp)
    (hL0 : 0 ≤ L) (hL : L ≤ k)
    (hu2 : n * U2 - k * k * t * t ≤ (n * (n - 4 * δ) - t * t) * k * k + 4 * δ * n * k)
    (hcs : (n * R - m * k * t) * (n * R - m * k * t) ≤ Tp * (n * U2 - k * k * t * t))
    (hA : 0 ≤ n * v - S * m * t)
    (hUd : U = (n * v - S * m * t) * (n * v - S * m * t) - S * S * Tp * (n * (n - 4 * δ) - t * t))
    (hVd : V = 2 * (n * v - S * m * t) * (n * e) - 4 * n * δ * (S * S * Tp))
    (hU : 0 ≤ U) (hD1 : 0 ≤ 2 * U * L + V) (hD2 : 0 ≤ (U * L + V) * L + (n * e) * (n * e)) :
    S * R - v * k ≤ e := by
  apply Int.not_lt.mp
  intro hbig
  have hk0 : 0 ≤ k := by omega
  have h1 : n * e < n * (S * R - v * k) := Int.mul_lt_mul_of_pos_left hbig hn
  have e7 : S * (n * R - m * k * t) = n * (S * R - v * k) + (n * v - S * m * t) * k := by grind
  have hSX : (n * v - S * m * t) * k + n * e < S * (n * R - m * k * t) := by rw [e7]; omega
  have hAk : 0 ≤ (n * v - S * m * t) * k + n * e :=
    Int.add_nonneg (Int.mul_nonneg hA hk0) (Int.mul_nonneg (Int.le_of_lt hn) he)
  have hsq := Int.mul_self_lt_mul_self hAk hSX
  have hX2 : (n * R - m * k * t) * (n * R - m * k * t) ≤ Tp * ((n * (n - 4 * δ) - t * t) * k * k + 4 * δ * n * k) :=
    Int.le_trans hcs (Int.mul_le_mul_of_nonneg_left hu2 hT)
  have hSX2 : S * (n * R - m * k * t) * (S * (n * R - m * k * t))
      ≤ S * S * Tp * ((n * (n - 4 * δ) - t * t) * k * k + 4 * δ * n * k) := by
    have := Int.mul_le_mul_of_nonneg_left hX2 (sq_nonneg' S)
    have e8 : S * (n * R - m * k * t) * (S * (n * R - m * k * t)) = S * S * ((n * R - m * k * t) * (n * R - m * k * t)) := by grind
    have e9 : S * S * Tp * ((n * (n - 4 * δ) - t * t) * k * k + 4 * δ * n * k)
        = S * S * (Tp * ((n * (n - 4 * δ) - t * t) * k * k + 4 * δ * n * k)) := by grind
    rw [e8, e9]; exact this
  have e6 : U * k * k + V * k + (n * e) * (n * e) = ((U * L + V) * L + (n * e) * (n * e)) + (k - L) * (U * (k + L) + V) := by
    grind
  have h7 : 0 ≤ U * (k + L) + V := by
    have h9 : 0 ≤ U * (k - L) := Int.mul_nonneg hU (by omega)
    have e11 : U * (k + L) = 2 * U * L + U * (k - L) := by grind
    omega
  have h8 : 0 ≤ (k - L) * (U * (k + L) + V) := Int.mul_nonneg (by omega) h7
  have e10 : ((n * v - S * m * t) * k + n * e) * ((n * v - S * m * t) * k + n * e)
      - S * S * Tp * ((n * (n - 4 * δ) - t * t) * k * k + 4 * δ * n * k) = U * k * k + V * k + (n * e) * (n * e) := by
    rw [hUd, hVd]; grind
  omega

/-! ## the core inequality for column sums -/

theorem clip_core {n w δ : Nat} {cls : Nat → Nat} (hcls : ∀ x, x < n → cls x < 4) (q0 q1 q2 q3 v e S : Int)
    (Z : List (Nat × Nat × Int)) (hchk : clipChk n w δ (sizes n 4 cls) q0 q1 q2 q3 v e S Z = true)
    (c : Nat → Int) (k : Nat) (hc0 : ∀ x, x < n → 0 ≤ c x) (hck : ∀ x, x < n → c x ≤ k)
    (h1 : psum n c = (w : Int) * k)
    (h2 : psum n (fun x => c x * c x) ≤ (w : Int) * k * k - (δ : Int) * k * ((k : Int) - 1)) :
    S * psum n (fun x => qAt q0 q1 q2 q3 (cls x) * (2 * c x - k)) - v * k ≤ e := by
  simp only [clipChk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, he⟩, hS⟩, hT⟩, hA⟩, hU⟩, hD1⟩, hD2⟩, hZ⟩ := hchk
  have hm : psum n (fun x => qAt q0 q1 q2 q3 (cls x)) = clM (sizes n 4 cls) q0 q1 q2 q3 := by
    rw [psum_cls _ hcls]; unfold clM
    rw [sizes4_get 0 (by omega), sizes4_get 1 (by omega), sizes4_get 2 (by omega), sizes4_get 3 (by omega)]
    simp only [qAt]
  have hsq : psum n (fun x => qAt q0 q1 q2 q3 (cls x) * qAt q0 q1 q2 q3 (cls x)) = clSq (sizes n 4 cls) q0 q1 q2 q3 := by
    rw [psum_cls (fun g => qAt q0 q1 q2 q3 g * qAt q0 q1 q2 q3 g) hcls]; unfold clSq
    rw [sizes4_get 0 (by omega), sizes4_get 1 (by omega), sizes4_get 2 (by omega), sizes4_get 3 (by omega)]
    simp only [qAt]
  have hqc : psum n (fun x => qAt q0 q1 q2 q3 (cls x) * (2 * c x - k))
      = 2 * psum n (fun x => qAt q0 q1 q2 q3 (cls x) * c x) - (k : Int) * clM (sizes n 4 cls) q0 q1 q2 q3 := by
    have pt : ∀ x, qAt q0 q1 q2 q3 (cls x) * (2 * c x - k) = 2 * (qAt q0 q1 q2 q3 (cls x) * c x) - (k : Int) * qAt q0 q1 q2 q3 (cls x) := by
      intro x; grind
    rw [psum_congr (fun x _ => pt x), psum_sub, psum_mul, psum_mul, hm]
  have hnI : (0 : Int) < (n : Int) := by exact_mod_cast hn
  by_cases hk : k < Z.length
  · -- few words: the entry at place `k`
    obtain ⟨a, b, cc, hb, hrow⟩ := zOK_at w δ (sizes n 4 cls) q0 q1 q2 q3 (clM (sizes n 4 cls) q0 q1 q2 q3) S v e Z 0 hZ k
      (Nat.zero_le _) (by omega)
    have hbI : (0 : Int) < (b : Int) := by exact_mod_cast hb
    have hmx : psum n (fun x => mxv k ((b : Int) * qAt q0 q1 q2 q3 (cls x) - cc) a)
        = ((sizes n 4 cls).getD 0 0 : Int) * mxv k (b * q0 - cc) a + ((sizes n 4 cls).getD 1 0 : Int) * mxv k (b * q1 - cc) a
          + ((sizes n 4 cls).getD 2 0 : Int) * mxv k (b * q2 - cc) a + ((sizes n 4 cls).getD 3 0 : Int) * mxv k (b * q3 - cc) a := by
      rw [psum_cls (fun g => mxv k ((b : Int) * qAt q0 q1 q2 q3 g - cc) a) hcls]
      rw [sizes4_get 0 (by omega), sizes4_get 1 (by omega), sizes4_get 2 (by omega), sizes4_get 3 (by omega)]
      simp only [qAt]
    have hpt : ∀ x, x < n → (b : Int) * (qAt q0 q1 q2 q3 (cls x) * c x)
        ≤ mxv k ((b : Int) * qAt q0 q1 q2 q3 (cls x) - cc) a + (a : Int) * (c x * c x) + cc * c x := by
      intro x hx
      have h0 := hc0 x hx
      have hr := mxv_ge ((b : Int) * qAt q0 q1 q2 q3 (cls x) - cc) a k (c x).toNat (by have := hck x hx; omega)
      rw [Int.toNat_of_nonneg h0] at hr
      have : (b : Int) * (qAt q0 q1 q2 q3 (cls x) * c x)
          = (((b : Int) * qAt q0 q1 q2 q3 (cls x) - cc) * c x - (a : Int) * c x * c x) + (a : Int) * (c x * c x) + cc * c x := by
        grind
      omega
    have hsum : (b : Int) * psum n (fun x => qAt q0 q1 q2 q3 (cls x) * c x)
        ≤ rbV w δ (sizes n 4 cls) q0 q1 q2 q3 k a b cc := by
      have := psum_le (n := n) (f := fun x => (b : Int) * (qAt q0 q1 q2 q3 (cls x) * c x))
        (g := fun x => mxv k ((b : Int) * qAt q0 q1 q2 q3 (cls x) - cc) a + (a : Int) * (c x * c x) + cc * c x) hpt
      rw [psum_add, psum_add, psum_mul, psum_mul, psum_mul, hmx, h1] at this
      have hA2 := Int.mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg a)
      unfold rbV
      have e1 : cc * ((w : Int) * k) = cc * w * k := by grind
      omega
    have hdiv : psum n (fun x => qAt q0 q1 q2 q3 (cls x) * c x) ≤ rbV w δ (sizes n 4 cls) q0 q1 q2 q3 k a b cc / (b : Int) :=
      (Int.le_ediv_iff_mul_le hbI).mpr (by rw [Int.mul_comm]; exact hsum)
    rw [hqc]
    have := Int.mul_le_mul_of_nonneg_left
      (show 2 * psum n (fun x => qAt q0 q1 q2 q3 (cls x) * c x) - (k : Int) * clM (sizes n 4 cls) q0 q1 q2 q3
          ≤ 2 * (rbV w δ (sizes n 4 cls) q0 q1 q2 q3 k a b cc / (b : Int)) - clM (sizes n 4 cls) q0 q1 q2 q3 * k by
        have : (k : Int) * clM (sizes n 4 cls) q0 q1 q2 q3 = clM (sizes n 4 cls) q0 q1 q2 q3 * k := Int.mul_comm _ _
        omega) (Int.le_of_lt hS)
    omega
  · -- many words: Cauchy–Schwarz
    have hk' : Z.length ≤ k := by omega
    have hu : psum n (fun x => 2 * c x - (k : Int)) = (k : Int) * clT n w := by
      rw [psum_sub, psum_mul, h1, psum_const]; unfold clT; grind
    have hu2 : (n : Int) * psum n (fun x => (2 * c x - (k : Int)) * (2 * c x - (k : Int))) - (k : Int) * k * clT n w * clT n w
        ≤ ((n : Int) * ((n : Int) - 4 * (δ : Int)) - clT n w * clT n w) * k * k + 4 * (δ : Int) * n * k := by
      have pt : ∀ x, (2 * c x - (k : Int)) * (2 * c x - (k : Int)) = 4 * (c x * c x) - (4 * (k : Int)) * c x + (k : Int) * k := by
        intro x; grind
      rw [psum_congr (fun x _ => pt x), psum_add, psum_sub, psum_mul, psum_mul, h1, psum_const]
      have h4 := Int.mul_le_mul_of_nonneg_left h2 (show (0 : Int) ≤ 4 * (n : Int) by omega)
      have e2 : (n : Int) * (4 * psum n (fun x => c x * c x) - 4 * (k : Int) * ((w : Int) * k) + (n : Int) * ((k : Int) * k))
          - (k : Int) * k * clT n w * clT n w
          = 4 * (n : Int) * psum n (fun x => c x * c x) - 4 * (n : Int) * (k : Int) * ((w : Int) * k) + (n : Int) * ((n : Int) * ((k : Int) * k))
            - (k : Int) * k * clT n w * clT n w := by grind
      have e3 : 4 * (n : Int) * ((w : Int) * k * k - (δ : Int) * k * ((k : Int) - 1)) - 4 * (n : Int) * (k : Int) * ((w : Int) * k)
            + (n : Int) * ((n : Int) * ((k : Int) * k)) - (k : Int) * k * clT n w * clT n w
          = ((n : Int) * ((n : Int) - 4 * (δ : Int)) - clT n w * clT n w) * k * k + 4 * (δ : Int) * n * k := by grind
      omega
    generalize hRe : psum n (fun x => qAt q0 q1 q2 q3 (cls x) * (2 * c x - k)) = R
    have hab : psum n (fun x => ((n : Int) * qAt q0 q1 q2 q3 (cls x) - clM (sizes n 4 cls) q0 q1 q2 q3)
          * ((n : Int) * (2 * c x - (k : Int)) - (k : Int) * clT n w))
        = (n : Int) * ((n : Int) * R - clM (sizes n 4 cls) q0 q1 q2 q3 * k * clT n w) := by
      have pt : ∀ x, ((n : Int) * qAt q0 q1 q2 q3 (cls x) - clM (sizes n 4 cls) q0 q1 q2 q3)
            * ((n : Int) * (2 * c x - (k : Int)) - (k : Int) * clT n w)
          = ((n : Int) * (n : Int)) * (qAt q0 q1 q2 q3 (cls x) * (2 * c x - k))
            - ((n : Int) * k * clT n w) * qAt q0 q1 q2 q3 (cls x)
            - (clM (sizes n 4 cls) q0 q1 q2 q3 * (n : Int)) * (2 * c x - (k : Int))
            + clM (sizes n 4 cls) q0 q1 q2 q3 * k * clT n w := by intro x; grind
      rw [psum_congr (fun x _ => pt x), psum_add, psum_sub, psum_sub, psum_mul, psum_mul, psum_mul, psum_const, hm, hu, hRe]
      grind
    have haa : psum n (fun x => ((n : Int) * qAt q0 q1 q2 q3 (cls x) - clM (sizes n 4 cls) q0 q1 q2 q3)
          * ((n : Int) * qAt q0 q1 q2 q3 (cls x) - clM (sizes n 4 cls) q0 q1 q2 q3))
        = (n : Int) * clTp n (sizes n 4 cls) q0 q1 q2 q3 := by
      have pt : ∀ x, ((n : Int) * qAt q0 q1 q2 q3 (cls x) - clM (sizes n 4 cls) q0 q1 q2 q3)
            * ((n : Int) * qAt q0 q1 q2 q3 (cls x) - clM (sizes n 4 cls) q0 q1 q2 q3)
          = ((n : Int) * (n : Int)) * (qAt q0 q1 q2 q3 (cls x) * qAt q0 q1 q2 q3 (cls x))
            - (2 * (n : Int) * clM (sizes n 4 cls) q0 q1 q2 q3) * qAt q0 q1 q2 q3 (cls x)
            + clM (sizes n 4 cls) q0 q1 q2 q3 * clM (sizes n 4 cls) q0 q1 q2 q3 := by intro x; grind
      rw [psum_congr (fun x _ => pt x), psum_add, psum_sub, psum_mul, psum_mul, psum_const, hm, hsq]
      unfold clTp; grind
    have hbb : psum n (fun x => ((n : Int) * (2 * c x - (k : Int)) - (k : Int) * clT n w)
          * ((n : Int) * (2 * c x - (k : Int)) - (k : Int) * clT n w))
        = (n : Int) * ((n : Int) * psum n (fun x => (2 * c x - (k : Int)) * (2 * c x - (k : Int)))
            - (k : Int) * k * clT n w * clT n w) := by
      have pt : ∀ x, ((n : Int) * (2 * c x - (k : Int)) - (k : Int) * clT n w)
            * ((n : Int) * (2 * c x - (k : Int)) - (k : Int) * clT n w)
          = ((n : Int) * (n : Int)) * ((2 * c x - (k : Int)) * (2 * c x - (k : Int)))
            - (2 * (n : Int) * k * clT n w) * (2 * c x - (k : Int)) + (k : Int) * clT n w * ((k : Int) * clT n w) := by
        intro x; grind
      rw [psum_congr (fun x _ => pt x), psum_add, psum_sub, psum_mul, psum_mul, psum_const, hu]
      grind
    have hcs := psum_cs n (fun x => (n : Int) * qAt q0 q1 q2 q3 (cls x) - clM (sizes n 4 cls) q0 q1 q2 q3)
      (fun x => (n : Int) * (2 * c x - (k : Int)) - (k : Int) * clT n w)
    rw [hab, haa, hbb] at hcs
    have hcs' : ((n : Int) * R - clM (sizes n 4 cls) q0 q1 q2 q3 * k * clT n w) * ((n : Int) * R - clM (sizes n 4 cls) q0 q1 q2 q3 * k * clT n w)
        ≤ clTp n (sizes n 4 cls) q0 q1 q2 q3 * ((n : Int) * psum n (fun x => (2 * c x - (k : Int)) * (2 * c x - (k : Int)))
            - (k : Int) * k * clT n w * clT n w) := by
      apply Int.le_of_mul_le_mul_left (a := (n : Int) * (n : Int)) _ (Int.mul_pos hnI hnI)
      have e3 : (n : Int) * ((n : Int) * R - clM (sizes n 4 cls) q0 q1 q2 q3 * k * clT n w)
            * ((n : Int) * ((n : Int) * R - clM (sizes n 4 cls) q0 q1 q2 q3 * k * clT n w))
          = (n : Int) * (n : Int) * (((n : Int) * R - clM (sizes n 4 cls) q0 q1 q2 q3 * k * clT n w)
            * ((n : Int) * R - clM (sizes n 4 cls) q0 q1 q2 q3 * k * clT n w)) := by grind
      have e4 : (n : Int) * clTp n (sizes n 4 cls) q0 q1 q2 q3
            * ((n : Int) * ((n : Int) * psum n (fun x => (2 * c x - (k : Int)) * (2 * c x - (k : Int)))
              - (k : Int) * k * clT n w * clT n w))
          = (n : Int) * (n : Int) * (clTp n (sizes n 4 cls) q0 q1 q2 q3
            * ((n : Int) * psum n (fun x => (2 * c x - (k : Int)) * (2 * c x - (k : Int))) - (k : Int) * k * clT n w * clT n w)) := by
        grind
      rw [← e3, ← e4]; exact hcs
    exact clip_big (n : Int) (δ : Int) (k : Int) (Z.length : Int) R (clM (sizes n 4 cls) q0 q1 q2 q3) (clT n w)
      (clTp n (sizes n 4 cls) q0 q1 q2 q3) v e S (psum n (fun x => (2 * c x - (k : Int)) * (2 * c x - (k : Int))))
      (clU n w δ (sizes n 4 cls) q0 q1 q2 q3 v S) (clV n w δ (sizes n 4 cls) q0 q1 q2 q3 v e S)
      hnI he hS hT (Int.natCast_nonneg _) (by exact_mod_cast hk') hu2 hcs' hA rfl rfl hU hD1 hD2

end TripleSum
