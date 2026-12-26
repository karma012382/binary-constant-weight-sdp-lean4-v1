import WeightBound.Extended.Clip
/-!
# WeightBound.Extended.ClipRow

The clipped projection row on the code: the words with a positive clipped score form a subcode, their
column sums satisfy `Σ c = w k` and `Σ c² ≤ w k² - δ k (k-1)`, and `clip_core` bounds the clipped sum by `e`.
-/
namespace TripleSum

def clipV (S v x : Int) : Int := if 0 < S * x - v then S * x - v else 0

/-- the row: `Qc` on the pairs at distance `i`, minus `Mu · max(0, S · score - v)` on the triples -/
def rowClip (n w i : Nat) (q0 q1 q2 q3 S v Mu Qc : Int) (τ : T4) : Int :=
  (if τ.c = 0 then (if τ.a = i then Qc else 0) else 0)
    - (if τ.a = i then Mu * clipV S v (sc4 (cellsZX n w i) (patL w τ) q0 q1 q2 q3) else 0)

theorem subcode {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (P : Word → Bool)
    (hP : ∀ Y, P Y = true → χ Y = true) : IsCode n w δ P :=
  ⟨fun X h => hC.canon X (hP X h), fun X h => hC.weight X (hP X h),
   fun X Y hX hY hne => hC.dist X Y (hP X hX) (hP Y hY) hne⟩

theorem S1_const (n : Nat) (χ : Word → Bool) (c : Int) : S1 n χ (fun _ => c) = c * card n χ := by
  unfold card; rw [← S1_mul]; simp

theorem bI_mul (a b : Bool) : bI a * bI b = bI (a && b) := by cases a <;> cases b <;> rfl

theorem psum_bI (n : Nat) (f : Nat → Bool) : psum n (fun x => bI (f x)) = (cnt n f : Int) := psum_cnt n f

theorem clip_bound {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {Z0 X0 : Word} (hZ : χ Z0 = true)
    (hX : χ X0 = true) (q0 q1 q2 q3 v e S : Int) (Z : List (Nat × Nat × Int))
    (hchk : clipChk n w δ (cellsZX n w (hd n Z0 X0)) q0 q1 q2 q3 v e S Z = true) :
    S1 n χ (fun Y => clipV S v (sc4 (cellsZX n w (hd n Z0 X0)) (patL w (typ n Z0 X0 Y)) q0 q1 q2 q3)) ≤ e := by
  have hcls : ∀ p, p < n → clsZX Z0 X0 p < 4 := fun p _ => clsZX_lt Z0 X0 p
  rw [← sizes_ZX hC hZ hX] at hchk ⊢
  have e1 : S1 n χ (fun Y => clipV S v (sc4 (sizes n 4 (clsZX Z0 X0)) (patL w (typ n Z0 X0 Y)) q0 q1 q2 q3))
      = S1 n χ (fun Y => clipV S v (psum n (fun x => qAt q0 q1 q2 q3 (clsZX Z0 X0 x) * (2 * bI (Y x) - 1)))) :=
    S1_congr (fun Y hY => by rw [patL_comps hC hZ hX hY, sc4_psum hcls])
  rw [e1]
  obtain ⟨sc, hsc⟩ : ∃ sc : Word → Int,
      ∀ Y, sc Y = psum n (fun x => qAt q0 q1 q2 q3 (clsZX Z0 X0 x) * (2 * bI (Y x) - 1)) := ⟨_, fun _ => rfl⟩
  rw [S1_congr (G := fun Y => clipV S v (sc Y)) (fun Y _ => by rw [hsc Y])]
  let P : Word → Bool := fun Y => χ Y && decide (0 < S * sc Y - v)
  have hPC : IsCode n w δ P := subcode hC P (fun Y h => by simp only [P, Bool.and_eq_true] at h; exact h.1)
  have e2 : S1 n χ (fun Y => clipV S v (sc Y)) = S1 n P (fun Y => S * sc Y - v) := by
    unfold S1; apply ssum_congr; intro Y _
    by_cases hY : χ Y = true
    · by_cases hp : 0 < S * sc Y - v
      · simp [P, hY, clipV]
      · simp [P, hY, clipV]
    · simp [P, hY]
  rw [e2]
  have hk0 : 0 ≤ card n P := S1_nonneg (fun _ _ => by omega)
  obtain ⟨k, hk⟩ : ∃ k : Nat, card n P = (k : Int) := ⟨(card n P).toNat, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c : Nat → Int, ∀ x, c x = S1 n P (fun Y => bI (Y x)) := ⟨_, fun _ => rfl⟩
  have hcard : S1 n P (fun _ => (1 : Int)) = k := hk
  have e3 : S1 n P (fun Y => S * sc Y - v)
      = S * psum n (fun x => qAt q0 q1 q2 q3 (clsZX Z0 X0 x) * (2 * c x - k)) - v * k := by
    rw [S1_congr (G := fun Y => S * psum n (fun x => qAt q0 q1 q2 q3 (clsZX Z0 X0 x) * (2 * bI (Y x) - 1)) - v)
      (fun Y _ => by rw [hsc Y])]
    rw [S1_sub, S1_mul, S1_const, hk, S1_psum n n P (fun Y x => qAt q0 q1 q2 q3 (clsZX Z0 X0 x) * (2 * bI (Y x) - 1))]
    have e : ∀ x, S1 n P (fun Y => qAt q0 q1 q2 q3 (clsZX Z0 X0 x) * (2 * bI (Y x) - 1))
        = qAt q0 q1 q2 q3 (clsZX Z0 X0 x) * (2 * c x - k) := by
      intro x
      rw [S1_mul, S1_sub, S1_mul, S1_const, hk, hc x, Int.one_mul]
    rw [psum_congr (fun x _ => e x), Int.mul_comm v]
  have hW : ∀ Y, P Y = true → (cnt n Y : Int) = w := fun Y h => by rw [hPC.weight Y h]
  have h1 : psum n c = (w : Int) * k := by
    rw [psum_congr (fun x _ => hc x), ← S1_psum n n P (fun Y x => bI (Y x)),
      S1_congr (G := fun _ => (w : Int)) (fun Y h => by rw [psum_bI]; exact hW Y h), S1_const, hk]
  have h2 : psum n (fun x => c x * c x) ≤ (w : Int) * k * k - (δ : Int) * k * ((k : Int) - 1) := by
    have e4 : ∀ x, c x * c x = S1 n P (fun Y => S1 n P (fun Y' => bI (Y x) * bI (Y' x))) := by
      intro x
      rw [hc x, ← S1_mul]; apply S1_congr; intro Y _
      rw [Int.mul_comm, ← S1_mul]
    rw [psum_congr (fun x _ => e4 x), ← S1_psum n n P (fun Y x => S1 n P (fun Y' => bI (Y x) * bI (Y' x))),
      S1_congr (fun Y _ => (S1_psum n n P (fun Y' x => bI (Y x) * bI (Y' x))).symm)]
    have bd : ∀ Y, P Y = true → ∀ Y', P Y' = true →
        psum n (fun x => bI (Y x) * bI (Y' x)) ≤ ((w : Int) - δ) + (δ : Int) * (if hd n Y Y' = 0 then 1 else 0) := by
      intro Y hY Y' hY'
      rw [psum_congr (fun x _ => bI_mul (Y x) (Y' x)), psum_bI]
      have hs := cnt_split n Y Y'
      have hw := hPC.weight Y hY
      have hdd : hd n Y Y' = cnt n (fun p => Y p && !Y' p) := rfl
      by_cases h0 : hd n Y Y' = 0
      · simp only [h0, ite_true]; omega
      · have hne : Y ≠ Y' := fun e => h0 (by rw [e]; exact hd_self n Y')
        have := hPC.dist Y Y' hY hY' hne
        simp only [h0, ite_false]; omega
    have h3 : S1 n P (fun Y => S1 n P (fun Y' => psum n (fun x => bI (Y x) * bI (Y' x))))
        ≤ S1 n P (fun Y => S1 n P (fun Y' => ((w : Int) - δ) + (δ : Int) * (if hd n Y Y' = 0 then 1 else 0))) :=
      S1_le (fun Y hY => S1_le (fun Y' hY' => bd Y hY Y' hY'))
    have e5 : S1 n P (fun Y => S1 n P (fun Y' => ((w : Int) - δ) + (δ : Int) * (if hd n Y Y' = 0 then 1 else 0)))
        = (k : Int) * (((w : Int) - δ) * k + δ) := by
      rw [S1_congr (G := fun _ => ((w : Int) - δ) * k + δ) (fun Y hY => by
        rw [S1_add, S1_const, hk, S1_mul]
        have := S1_delta hPC hY (fun _ => (1 : Int))
        rw [this, Int.mul_one])]
      rw [S1_const, hk, Int.mul_comm]
    rw [e5] at h3
    have e6 : (k : Int) * (((w : Int) - δ) * k + δ) = (w : Int) * k * k - (δ : Int) * k * ((k : Int) - 1) := by grind
    omega
  have hc0 : ∀ x, x < n → 0 ≤ c x := fun x _ => by rw [hc x]; exact S1_nonneg (fun Y _ => by unfold bI; split <;> omega)
  have hck : ∀ x, x < n → c x ≤ k := by
    intro x _
    have : S1 n P (fun Y => bI (Y x)) ≤ S1 n P (fun _ => 1) := S1_le (fun Y _ => by unfold bI; split <;> omega)
    rw [hc x]; omega
  rw [e3]
  exact clip_core hcls q0 q1 q2 q3 v e S Z hchk c k hc0 hck h1 h2

/-- **clipped projection row** -/
theorem clip_ok {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (i : Nat) (q0 q1 q2 q3 v e S : Int)
    (Z : List (Nat × Nat × Int)) (hchk : clipChk n w δ (cellsZX n w i) q0 q1 q2 q3 v e S Z = true)
    (Mu Qc : Int) (hMu : 0 ≤ Mu) (hQ : Mu * e ≤ Qc) :
    0 ≤ S3 n χ (fun Z' X Y => rowClip n w i q0 q1 q2 q3 S v Mu Qc (typ n Z' X Y)) := by
  unfold rowClip
  rw [S3_sub, S3_pair hC (fun a => if a = i then Qc else 0)]
  unfold S3 S2; rw [← S1_sub]; apply S1_nonneg; intro Z0 hZ; try dsimp only
  rw [← S1_sub]; apply S1_nonneg; intro X0 hX; try dsimp only
  show 0 ≤ (if hd n Z0 X0 = i then Qc else 0)
    - S1 n χ (fun Y => if hd n Z0 X0 = i then Mu * clipV S v (sc4 (cellsZX n w i) (patL w (typ n Z0 X0 Y)) q0 q1 q2 q3) else 0)
  by_cases h : hd n Z0 X0 = i
  · simp only [h, ite_true]
    have hc := clip_bound hC hZ hX q0 q1 q2 q3 v e S Z (by rw [h]; exact hchk)
    rw [h] at hc
    rw [S1_mul]
    have := Int.mul_le_mul_of_nonneg_left hc hMu
    omega
  · simp only [h, ite_false]; rw [S1_zero]; omega

end TripleSum
