import WeightBound.PartsR
/-!
# WeightBound.PartsM

Marginal rows (equalities when the code has exactly `T` words), Delsarte LP rows and the
`k`-subset moment rows `Σ_K (m_K - z)(m_K - z - 1) ≥ 0`.
-/
namespace TripleSum

/-! ## marginal rows -/

def rowMarg (T i : Nat) (s : Int) (τ : T4) : Int :=
  s * ((if τ.c = 0 then (if τ.a = i then -(T : Int) else 0) else 0) + (if τ.a = i then 1 else 0))

theorem marg_ok {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (T : Nat) (hT : card n χ = T) (i : Nat) (s : Int) :
    0 ≤ S3 n χ (fun Z X Y => rowMarg T i s (typ n Z X Y)) := by
  unfold rowMarg
  rw [S3_mul, S3_add, S3_pair hC (fun a => if a = i then -(T : Int) else 0)]
  rw [show S3 n χ (fun Z X Y => if (typ n Z X Y).a = i then (1:Int) else 0)
      = card n χ * S2 n χ (fun Z X => if hd n Z X = i then (1:Int) else 0) from S3_aterm n χ (fun a => if a = i then (1:Int) else 0), hT]
  have e2 : S2 n χ (fun Z X => if hd n Z X = i then -(T : Int) else 0)
      = -(T : Int) * S2 n χ (fun Z X => if hd n Z X = i then (1:Int) else 0) := by
    unfold S2; rw [← S1_mul]; apply S1_congr; intro Z _; rw [← S1_mul]; apply S1_congr; intro X _
    dsimp only; split <;> simp
  rw [e2]
  have : -(T : Int) * S2 n χ (fun Z X => if hd n Z X = i then (1:Int) else 0)
      + (T : Int) * S2 n χ (fun Z X => if hd n Z X = i then (1:Int) else 0) = 0 := by
    grind
  rw [this]; simp

/-! ## LP rows -/

def rowLP (n w k : Nat) (Mu : Int) (τ : T4) : Int :=
  if τ.c = 0 then Mu * Hz k (n - w - τ.a) τ.a τ.a (w - τ.a) else 0

theorem kp_all {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {Z X : Word} (hZ : χ Z = true) (hX : χ X = true) (k : Nat) :
    Kp n k (fun _ => true) Z X = Hz k (n - w - hd n Z X) (hd n Z X) (hd n Z X) (w - hd n Z X) := by
  rw [Kp_eq]
  have wZ := hC.weight Z hZ; have wX := hC.weight X hX
  have t := cnt_lin n (fun _ => true) [fun p => Z p && X p, fun p => Z p && !X p, fun p => !Z p && X p, fun p => !Z p && !X p]
    (fun p => by simp only [List.map, nsumL]; cases Z p <;> cases X p <;> rfl)
  rw [cnt_true] at t; simp only [List.map, nsumL] at t
  have s1 := cnt_split n Z X
  have s2 := cnt_split n X Z
  have hc := hd_comm (n := n) (A := Z) (B := X) (by rw [wZ, wX])
  have e1 : cnt n (fun p => X p && Z p) = cnt n (fun p => Z p && X p) := cnt_congr (fun p _ => by cases Z p <;> cases X p <;> rfl)
  have e2 : cnt n (fun p => X p && !Z p) = cnt n (fun p => !Z p && X p) := cnt_congr (fun p _ => by cases Z p <;> cases X p <;> rfl)
  unfold hd at hc ⊢
  have a1 : cA n (fun _ => true) Z X = cnt n (fun p => !Z p && !X p) := cnt_congr (fun p _ => by cases Z p <;> cases X p <;> rfl)
  have a2 : cB n (fun _ => true) Z X = cnt n (fun p => !Z p && X p) := cnt_congr (fun p _ => by cases Z p <;> cases X p <;> rfl)
  have a3 : cC n (fun _ => true) Z X = cnt n (fun p => Z p && !X p) := cnt_congr (fun p _ => by cases Z p <;> cases X p <;> rfl)
  have a4 : cZ n (fun _ => true) Z X = cnt n (fun p => Z p && X p) := cnt_congr (fun p _ => by cases Z p <;> cases X p <;> rfl)
  rw [a1, a2, a3, a4]
  congr 1 <;> omega

theorem lp_ok {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (k : Nat) (Mu : Int) (hMu : 0 ≤ Mu) :
    0 ≤ S3 n χ (fun Z X Y => rowLP n w k Mu (typ n Z X Y)) := by
  unfold rowLP
  rw [S3_pair hC (fun a => Mu * Hz k (n - w - a) a a (w - a))]
  have e : S2 n χ (fun Z X => Mu * Hz k (n - w - hd n Z X) (hd n Z X) (hd n Z X) (w - hd n Z X))
      = Mu * S1 n χ (fun Z => S1 n χ (fun X => (fun _ _ => (1:Int)) ((fun _ => 0) Z) ((fun _ => 0) X)
          * (fun Z X => Kp n k (fun _ => true) Z X * (Kp n 0 (fun _ => true) Z X * 1)) Z X)) := by
    unfold S2; rw [← S1_mul]; apply S1_congr; intro Z hZ; rw [← S1_mul]; apply S1_congr; intro X hX
    dsimp only; rw [kp_all hC hZ hX]; simp [Kp]
  rw [e]
  apply Int.mul_nonneg hMu
  exact code_psd (w := 0) χ (fun _ => 0) (fun _ _ => Nat.le_refl 0) (fun _ _ => 1) [fun _ => 1]
    (fun _ _ _ _ => by simp [lsumf, lsum]) _ (psd_KK n k 0 _ _)

/-! ## moment rows -/

theorem cnt_zero_iff {n : Nat} {f : Nat → Bool} : cnt n f = 0 ↔ ∀ p, p < n → f p = false :=
  ⟨cnt_eq_zero, fun h => by rw [cnt_congr h]; exact cnt_false n⟩

/-- the number of `k`-subsets of `S` -/
theorem sub_count (n : Nat) (S : Word) (k : Nat) :
    ssum n (fun K => if cnt n K = k ∧ cnt n (fun p => K p && !S p) = 0 then 1 else 0) = (binom (cnt n S) k : Int) := by
  let cls : Nat → Nat := fun p => if S p = true then 0 else 1
  have hcls : ∀ p, p < n → cls p < 2 := fun p _ => by simp only [cls]; split <;> omega
  have e1 := ssum_comps hcls (fun ys => if ys = [k, 0] then (1:Int) else 0)
  rw [boxSum_ind (sizes n 2 cls) [k, 0] rfl 1] at e1
  have hs : sizes n 2 cls = [cnt n S, cnt n (fun p => !S p)] := by
    simp only [sizes, vecF]
    refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩ <;>
    · apply cnt_congr; intro p _; simp only [cls]; cases S p <;> rfl
  rw [hs] at e1; simp only [prodB, binom_zero_right, Nat.mul_one] at e1
  have pt : ∀ K, (if cnt n K = k ∧ cnt n (fun p => K p && !S p) = 0 then (1:Int) else 0)
      = if comps n 2 cls K = [k, 0] then 1 else 0 := by
    intro K
    have hc : comps n 2 cls K = [cnt n (fun p => K p && S p), cnt n (fun p => K p && !S p)] := by
      simp only [comps, vecF]
      refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩ <;>
      · apply cnt_congr; intro p _; simp only [cls]; cases S p <;> cases K p <;> rfl
    rw [hc]
    have := cnt_split n K S
    by_cases h1 : cnt n K = k ∧ cnt n (fun p => K p && !S p) = 0
    · have h2 : [cnt n (fun p => K p && S p), cnt n (fun p => K p && !S p)] = [k, 0] := by
        rw [h1.2]; congr 1; omega
      rw [if_pos h1, if_pos h2]
    · have h2 : ¬ [cnt n (fun p => K p && S p), cnt n (fun p => K p && !S p)] = [k, 0] := by
        intro h; simp only [List.cons.injEq, and_true] at h; omega
      rw [if_neg h1, if_neg h2]
  rw [ssum_congr (fun K _ => pt K), e1]; simp

theorem S1_prod (n : Nat) (χ : Word → Bool) (f g : Word → Int) :
    S1 n χ f * S1 n χ g = S1 n χ (fun Z => S1 n χ (fun X => f Z * g X)) := by
  calc S1 n χ f * S1 n χ g = S1 n χ g * S1 n χ f := Int.mul_comm _ _
    _ = S1 n χ (fun Z => S1 n χ g * f Z) := (S1_mul n χ (S1 n χ g) f).symm
    _ = S1 n χ (fun Z => S1 n χ (fun X => f Z * g X)) := S1_congr (fun Z _ => by rw [Int.mul_comm, ← S1_mul])

def rowMom (n w T k z : Nat) (Mu : Int) (τ : T4) : Int :=
  if τ.c = 0 then Mu * ((T : Int) * (binom (w - τ.a) k : Int)
    + (if τ.a = 0 then ((z * (z + 1) * binom n k : Nat) : Int) - (((2 * z + 1) * T * binom w k : Nat) : Int) else 0)) else 0

theorem mom_ok {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (T : Nat) (hT : card n χ = T) (k z : Nat)
    (Mu : Int) (hMu : 0 ≤ Mu) : 0 ≤ S3 n χ (fun Z X Y => rowMom n w T k z Mu (typ n Z X Y)) := by
  unfold rowMom
  let A0 : Int := ((z * (z + 1) * binom n k : Nat) : Int) - (((2 * z + 1) * T * binom w k : Nat) : Int)
  rw [S3_pair hC (fun a => Mu * ((T : Int) * (binom (w - a) k : Int) + (if a = 0 then A0 else 0)))]
  let mK : Word → Int := fun K => S1 n χ (fun Z => if cnt n (fun p => K p && !Z p) = 0 then 1 else 0)
  -- the three sums over `k`-sets
  have hsq : ssum n (fun K => if cnt n K = k then mK K * mK K else 0) = S2 n χ (fun Z X => (binom (w - hd n Z X) k : Int)) := by
    have pt : ∀ K, (if cnt n K = k then mK K * mK K else 0)
        = S1 n χ (fun Z => S1 n χ (fun X => if cnt n K = k ∧ cnt n (fun p => K p && !(Z p && X p)) = 0 then 1 else 0)) := by
      intro K; simp only [mK]; rw [S1_prod]
      by_cases hk : cnt n K = k
      · simp only [hk, ite_true, true_and]
        apply S1_congr; intro Z _; apply S1_congr; intro X _
        by_cases h1 : cnt n (fun p => K p && !Z p) = 0 <;> by_cases h2 : cnt n (fun p => K p && !X p) = 0
        · have : cnt n (fun p => K p && !(Z p && X p)) = 0 := by
            rw [cnt_zero_iff] at *; intro p hp; have a := h1 p hp; have b := h2 p hp
            revert a b; cases K p <;> cases Z p <;> cases X p <;> simp
          simp only [h1, h2, this, ite_true, ite_false, Int.mul_one, Int.mul_zero, Int.zero_mul, if_pos, if_neg, reduceIte]
        · have : cnt n (fun p => K p && !(Z p && X p)) ≠ 0 := by
            intro h; apply h2; rw [cnt_zero_iff] at *; intro p hp; have a := h p hp
            revert a; cases K p <;> cases Z p <;> cases X p <;> simp
          simp only [h1, h2, this, ite_true, ite_false, Int.mul_one, Int.mul_zero, Int.zero_mul, if_pos, if_neg, reduceIte]
        · have : cnt n (fun p => K p && !(Z p && X p)) ≠ 0 := by
            intro h; apply h1; rw [cnt_zero_iff] at *; intro p hp; have a := h p hp
            revert a; cases K p <;> cases Z p <;> cases X p <;> simp
          simp only [h1, h2, this, ite_true, ite_false, Int.mul_one, Int.mul_zero, Int.zero_mul, if_pos, if_neg, reduceIte]
        · have : cnt n (fun p => K p && !(Z p && X p)) ≠ 0 := by
            intro h; apply h1; rw [cnt_zero_iff] at *; intro p hp; have a := h p hp
            revert a; cases K p <;> cases Z p <;> cases X p <;> simp
          simp only [h1, h2, this, ite_true, ite_false, Int.mul_one, Int.mul_zero, Int.zero_mul, if_pos, if_neg, reduceIte]
      · simp only [hk, ite_false, false_and]
        symm; apply S1_eq_zero; intro Z _; exact S1_zero n χ
    rw [ssum_congr (fun K _ => pt K)]
    rw [← S1_ssum_comm]; unfold S2; apply S1_congr; intro Z hZ
    rw [← S1_ssum_comm]; apply S1_congr; intro X hX
    rw [sub_count]
    congr 2
    have := cnt_split n Z X
    have wZ := hC.weight Z hZ
    unfold hd; omega
  have hlin : ssum n (fun K => if cnt n K = k then mK K else 0) = card n χ * (binom w k : Int) := by
    have pt : ∀ K, (if cnt n K = k then mK K else 0)
        = S1 n χ (fun Z => if cnt n K = k ∧ cnt n (fun p => K p && !Z p) = 0 then 1 else 0) := by
      intro K
      by_cases hk : cnt n K = k
      · simp only [hk, ite_true, true_and, mK]
      · simp only [hk, ite_false, false_and]; exact (S1_zero n χ).symm
    rw [ssum_congr (fun K _ => pt K), ← S1_ssum_comm]
    unfold card; rw [Int.mul_comm, ← S1_mul]; apply S1_congr; intro Z hZ
    rw [sub_count, hC.weight Z hZ, Int.mul_one]
  have hone : ssum n (fun K => if cnt n K = k then (1:Int) else 0) = (binom n k : Int) := by
    have := sub_count n (fun _ => true) k
    rw [cnt_true] at this; rw [← this]; apply ssum_congr; intro K _
    simp [cnt_false]
  have hnn : 0 ≤ ssum n (fun K => if cnt n K = k then (mK K - z) * (mK K - z - 1) else 0) := by
    apply ssum_nonneg; intro K _
    split
    · rcases Int.lt_or_le (mK K - z) 1 with h | h
      · have : (mK K - z) * (mK K - z - 1) = (-(mK K - z)) * (1 - (mK K - z)) := by grind
        rw [this]; exact Int.mul_nonneg (by omega) (by omega)
      · exact Int.mul_nonneg (by omega) (by omega)
    · exact Int.le_refl 0
  have hexp : ssum n (fun K => if cnt n K = k then (mK K - z) * (mK K - z - 1) else 0)
      = ssum n (fun K => if cnt n K = k then mK K * mK K else 0)
        - (2 * (z : Int) + 1) * ssum n (fun K => if cnt n K = k then mK K else 0)
        + ((z : Int) * (z + 1)) * ssum n (fun K => if cnt n K = k then (1:Int) else 0) := by
    rw [← ssum_mul, ← ssum_mul, ← ssum_sub, ← ssum_add]; apply ssum_congr; intro K _
    split
    · grind
    · simp
  rw [hsq, hlin, hone, hT] at hexp
  -- the pair sum
  have h1 : ∀ Z, χ Z = true → S1 n χ (fun X => Mu * ((T : Int) * (binom (w - hd n Z X) k : Int) + (if hd n Z X = 0 then A0 else 0)))
      = Mu * ((T : Int) * S1 n χ (fun X => (binom (w - hd n Z X) k : Int)) + A0) := by
    intro Z hZ
    rw [S1_congr (G := fun X => Mu * ((T : Int) * (binom (w - hd n Z X) k : Int)) + Mu * (if hd n Z X = 0 then A0 else 0))
      (fun X _ => Int.mul_add _ _ _)]
    rw [S1_add, S1_mul, S1_mul, S1_mul, S1_delta hC hZ (fun _ => A0), Int.mul_add]
  have hS2 : S2 n χ (fun Z X => Mu * ((T : Int) * (binom (w - hd n Z X) k : Int) + (if hd n Z X = 0 then A0 else 0)))
      = Mu * ((T : Int) * S2 n χ (fun Z X => (binom (w - hd n Z X) k : Int)) + card n χ * A0) := by
    unfold S2
    rw [S1_congr (fun Z hZ => h1 Z hZ), S1_mul, S1_add, S1_mul]
    have : S1 n χ (fun _ => A0) = card n χ * A0 := by unfold card; rw [Int.mul_comm, ← S1_mul]; simp
    rw [this]
  rw [hS2, hT]
  apply Int.mul_nonneg hMu
  have : (T : Int) * S2 n χ (fun Z X => (binom (w - hd n Z X) k : Int)) + (T : Int) * A0
      = (T : Int) * (S2 n χ (fun Z X => (binom (w - hd n Z X) k : Int))
        - (2 * (z : Int) + 1) * ((T : Int) * (binom w k : Int)) + ((z : Int) * (z + 1)) * (binom n k : Int)) := by
    simp only [A0]; push_cast; grind
  rw [this, ← hexp]
  exact Int.mul_nonneg (by omega) hnn

end TripleSum
