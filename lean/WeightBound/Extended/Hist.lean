import WeightBound.PartsH
import WeightBound.PartsR
/-!
# WeightBound.Extended.Hist

The histogram row.  For every `j`-set `J` let `W(J) = #{Z ∈ C : |J ∩ Z| = l}`; the family is capped by `q`.
With `y(x) = T v(x) - b` and `M(x,x') = 2 y(x) y(x') - y(x) - y(x')`, for a code of exactly `T` words
`Σ_{X,Y} M(|J∩X|, |J∩Y|) = 2 T² (V - b)(V - b - 1) ≥ 0` (`V` an integer), so `Σ_J (q - W(J)) Σ_{X,Y} M ≥ 0`.
No positive semidefiniteness is used: only integrality of `V`.
-/
namespace TripleSum

def hy (T : Nat) (v : List Int) (b : Int) (x : Nat) : Int := (T : Int) * v.getD x 0 - b
def histM (T : Nat) (v : List Int) (b : Int) (x y : Nat) : Int :=
  2 * hy T v b x * hy T v b y - hy T v b x - hy T v b y

theorem int_xx1 (x : Int) : 0 ≤ x * (x - 1) := by
  by_cases h : x ≤ 0
  · have := Int.mul_nonneg (a := -x) (b := 1 - x) (by omega) (by omega)
    have e : (-x) * (1 - x) = x * (x - 1) := by grind
    omega
  · exact Int.mul_nonneg (by omega) (by omega)

theorem S1_const' (n : Nat) (χ : Word → Bool) (c : Int) : S1 n χ (fun _ => c) = c * card n χ := by
  unfold card; rw [← S1_mul]; simp

theorem hist_psd {n : Nat} {χ : Word → Bool} (T : Nat) (hT : card n χ = T) (v : List Int) (b : Int) (J : Word) :
    0 ≤ S2 n χ (QJ n (histM T v b) 0 0 J) := by
  obtain ⟨s, hs⟩ : ∃ s : Int, S1 n χ (fun X => hy T v b (fJ n J X)) = s := ⟨_, rfl⟩
  have e1 : ∀ X, S1 n χ (fun Y => QJ n (histM T v b) 0 0 J X Y)
      = 2 * hy T v b (fJ n J X) * s - hy T v b (fJ n J X) * T - s := by
    intro X
    have : ∀ Y, QJ n (histM T v b) 0 0 J X Y
        = 2 * hy T v b (fJ n J X) * hy T v b (fJ n J Y) - hy T v b (fJ n J X) - hy T v b (fJ n J Y) := by
      intro Y; simp only [QJ, Kp, histM, Int.mul_one]
    rw [S1_congr (fun Y _ => this Y), S1_sub, S1_sub, S1_mul, S1_const', hT, hs]
  have e2 : S2 n χ (QJ n (histM T v b) 0 0 J) = 2 * s * s - s * T - s * T := by
    unfold S2
    rw [S1_congr (fun X _ => e1 X), S1_sub, S1_sub, S1_congr (G := fun X => (2 * s) * hy T v b (fJ n J X))
      (fun X _ => Int.mul_right_comm 2 _ s),
      S1_mul, hs, S1_congr (G := fun X => (T : Int) * hy T v b (fJ n J X)) (fun X _ => Int.mul_comm _ _), S1_mul, hs,
      S1_const', hT]
    grind
  have hsV : s = (T : Int) * (S1 n χ (fun X => v.getD (fJ n J X) 0) - b) := by
    rw [← hs]; unfold hy
    rw [S1_sub, S1_mul, S1_const', hT]; grind
  rw [e2, hsV]
  have e3 : 2 * ((T : Int) * (S1 n χ (fun X => v.getD (fJ n J X) 0) - b)) * ((T : Int) * (S1 n χ (fun X => v.getD (fJ n J X) 0) - b))
      - (T : Int) * (S1 n χ (fun X => v.getD (fJ n J X) 0) - b) * T - (T : Int) * (S1 n χ (fun X => v.getD (fJ n J X) 0) - b) * T
      = (2 * ((T : Int) * T)) * ((S1 n χ (fun X => v.getD (fJ n J X) 0) - b) * ((S1 n χ (fun X => v.getD (fJ n J X) 0) - b) - 1)) := by
    grind
  rw [e3]
  exact Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))) (int_xx1 _)

theorem hist_fam {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {J : Word} {j : Nat} (hj : cnt n J = j) (l : Nat) :
    RegFam (2 * δ) n [(j, l), (n - j, w - l)] (fun p => if J p = true then 0 else 1) (fun Z => χ Z && (fJ n J Z == l)) := by
  have hn := cnt_split n (fun _ => true) J
  rw [cnt_true] at hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg
    have : g = 0 ∨ g = 1 := by simp at hg; omega
    rcases this with e | e <;> subst e
    · show cnt n (fun x => (if J x = true then 0 else 1) == 0) = j
      rw [← hj]; apply cnt_congr; intro x _; cases J x <;> rfl
    · show cnt n (fun x => (if J x = true then 0 else 1) == 1) = n - j
      have : cnt n (fun x => (if J x = true then 0 else 1) == 1) = cnt n (fun p => true && !J p) :=
        cnt_congr (fun x _ => by cases J x <;> rfl)
      have e2 : cnt n (fun p => true && J p) = cnt n J := cnt_congr (fun x _ => by cases J x <;> rfl)
      omega
  · intro Z _ hZ g hg
    simp only [Bool.and_eq_true, beq_iff_eq] at hZ
    have wZ := hC.weight Z hZ.1
    have hs := cnt_split n Z J
    have hf : fJ n J Z = cnt n (fun p => Z p && J p) := cnt_congr (fun x _ => by cases J x <;> cases Z x <;> rfl)
    have : g = 0 ∨ g = 1 := by simp at hg; omega
    rcases this with e | e <;> subst e
    · show cnt n (fun x => Z x && ((if J x = true then 0 else 1) == 0)) = l
      have : cnt n (fun x => Z x && ((if J x = true then 0 else 1) == 0)) = cnt n (fun p => Z p && J p) :=
        cnt_congr (fun x _ => by cases J x <;> cases Z x <;> rfl)
      omega
    · show cnt n (fun x => Z x && ((if J x = true then 0 else 1) == 1)) = w - l
      have : cnt n (fun x => Z x && ((if J x = true then 0 else 1) == 1)) = cnt n (fun p => Z p && !J p) :=
        cnt_congr (fun x _ => by cases J x <;> cases Z x <;> rfl)
      omega
  · intro _ _ _ _ _ _ x _ hL
    exfalso; simp at hL; split at hL <;> omega
  · intro Y Y' _ _ hY hY' hne; simp only [Bool.and_eq_true] at hY hY'; exact code_dst hC hY.1 hY'.1 hne

theorem om_l0 (l x : Nat) : om l 0 x = if x = l then 1 else 0 := by
  unfold om
  by_cases h1 : x < l
  · simp [h1, show x ≠ l from by omega]
  · by_cases h2 : x = l
    · simp [h2]
    · simp [h1, h2]

theorem hist_W {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {J : Word} {j : Nat} (hj : cnt n J = j)
    (l q : Nat) (hcap : CapOK (2 * δ) [(j, l), (n - j, w - l)] q) :
    S1 n χ (fun Z => om l 0 (fJ n J Z)) ≤ q := by
  have e : S1 n χ (fun Z => om l 0 (fJ n J Z)) = fcount n (fun Z => χ Z && (fJ n J Z == l)) := by
    unfold S1 fcount; apply ssum_congr; intro Z _
    dsimp only; rw [om_l0]
    by_cases hZ : χ Z = true
    · by_cases h : fJ n J Z = l <;> simp [hZ, h]
    · simp [hZ]
  rw [e]; exact hcap n _ _ (hist_fam hC hj l)

theorem hist_S2 {n : Nat} {χ : Word → Bool} (T : Nat) (hT : card n χ = T) (v : List Int) (b : Int)
    (M : Nat → Nat → Int) {j : Nat} (hM : ∀ x y, x ≤ j → y ≤ j → M x y = histM T v b x y) (J : Word) (hj : cnt n J = j) :
    0 ≤ S2 n χ (QJ n M 0 0 J) := by
  have e : S2 n χ (QJ n M 0 0 J) = S2 n χ (QJ n (histM T v b) 0 0 J) := by
    unfold S2; apply S1_congr; intro X _; apply S1_congr; intro Y _
    unfold QJ
    rw [hM _ _ (by have := fJ_le n J X; omega) (by have := fJ_le n J Y; omega)]
  rw [e]; exact hist_psd T hT v b J

/-- **histogram block**, for any matrix `M` that agrees with `histM` on `[0, j]²` -/
theorem hist_ok {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (T : Nat) (hT : card n χ = T)
    (v : List Int) (b : Int) (M : Nat → Nat → Int) (j l q : Nat) (hM : ∀ x y, x ≤ j → y ≤ j → M x y = histM T v b x y)
    (hcap : CapOK (2 * δ) [(j, l), (n - j, w - l)] q) :
    0 ≤ S3 n χ (fun Z X Y => (if (typ n Z X Y).c = 0 then (q:Int) * Psi2 n w M 0 0 j (typ n Z X Y).a else 0)
      - Psi3 n w M 0 0 j l 0 (typ n Z X Y)) := by
  let W : Word → Int := fun J => S1 n χ (fun Z => om l 0 (fJ n J Z))
  have p1 : S2 n χ (fun X Y => (q:Int) * Psi2 n w M 0 0 j (hd n X Y))
      = ssum n (fun J => if cnt n J = j then (q:Int) * S2 n χ (QJ n M 0 0 J) else 0) := by
    have e : ∀ J, (if cnt n J = j then (q:Int) * S2 n χ (QJ n M 0 0 J) else 0)
        = S1 n χ (fun X => S1 n χ (fun Y => if cnt n J = j then (q:Int) * QJ n M 0 0 J X Y else 0)) := by
      intro J
      rw [S1_congr (fun X _ => S1_ite n χ _ _), S1_ite]
      unfold S2; rw [← S1_mul]
      congr; funext X; rw [← S1_mul]
    calc S2 n χ (fun X Y => (q:Int) * Psi2 n w M 0 0 j (hd n X Y))
        = S1 n χ (fun X => S1 n χ (fun Y => ssum n (fun J => if cnt n J = j then (q:Int) * QJ n M 0 0 J X Y else 0))) := by
          unfold S2; apply S1_congr; intro X hX; apply S1_congr; intro Y hY
          dsimp only
          rw [← hole_sum2 hC hX hY, ← ssum_mul]; apply ssum_congr; intro J _
          by_cases hJ : cnt n J = j
          · simp only [hJ, ite_true]
          · simp only [hJ, ite_false, Int.mul_zero]
      _ = S1 n χ (fun X => ssum n (fun J => S1 n χ (fun Y => if cnt n J = j then (q:Int) * QJ n M 0 0 J X Y else 0))) :=
          S1_congr (fun X _ => S1_ssum_comm n χ (fun Y J => if cnt n J = j then (q:Int) * QJ n M 0 0 J X Y else 0))
      _ = ssum n (fun J => S1 n χ (fun X => S1 n χ (fun Y => if cnt n J = j then (q:Int) * QJ n M 0 0 J X Y else 0))) :=
          S1_ssum_comm n χ (fun X J => S1 n χ (fun Y => if cnt n J = j then (q:Int) * QJ n M 0 0 J X Y else 0))
      _ = _ := ssum_congr (fun J _ => (e J).symm)
  have p2 : S3 n χ (fun Z X Y => Psi3 n w M 0 0 j l 0 (typ n Z X Y))
      = ssum n (fun J => if cnt n J = j then W J * S2 n χ (QJ n M 0 0 J) else 0) := by
    have e : ∀ J, (if cnt n J = j then W J * S2 n χ (QJ n M 0 0 J) else 0)
        = S1 n χ (fun Z => S1 n χ (fun X => S1 n χ (fun Y => if cnt n J = j then om l 0 (fJ n J Z) * QJ n M 0 0 J X Y else 0))) := by
      intro J
      rw [S1_congr (fun Z _ => S1_congr (fun X _ => S1_ite n χ _ _)), S1_congr (fun Z _ => S1_ite n χ _ _), S1_ite]
      congr 1
      simp only [W]; unfold S2
      rw [Int.mul_comm, ← S1_mul]; congr; funext Z
      rw [Int.mul_comm, ← S1_mul]; congr; funext X
      rw [← S1_mul]
    calc S3 n χ (fun Z X Y => Psi3 n w M 0 0 j l 0 (typ n Z X Y))
        = S1 n χ (fun Z => S1 n χ (fun X => S1 n χ (fun Y =>
            ssum n (fun J => if cnt n J = j then om l 0 (fJ n J Z) * QJ n M 0 0 J X Y else 0)))) := by
          unfold S3; apply S1_congr; intro Z hZ; apply S1_congr; intro X hX; apply S1_congr; intro Y hY
          dsimp only
          rw [hole_sum3 hC hZ hX hY]
      _ = S1 n χ (fun Z => S1 n χ (fun X => ssum n (fun J => S1 n χ (fun Y =>
            if cnt n J = j then om l 0 (fJ n J Z) * QJ n M 0 0 J X Y else 0)))) :=
          S1_congr (fun Z _ => S1_congr (fun X _ => S1_ssum_comm n χ (fun Y J => if cnt n J = j then om l 0 (fJ n J Z) * QJ n M 0 0 J X Y else 0)))
      _ = S1 n χ (fun Z => ssum n (fun J => S1 n χ (fun X => S1 n χ (fun Y =>
            if cnt n J = j then om l 0 (fJ n J Z) * QJ n M 0 0 J X Y else 0)))) :=
          S1_congr (fun Z _ => S1_ssum_comm n χ (fun X J => S1 n χ (fun Y => if cnt n J = j then om l 0 (fJ n J Z) * QJ n M 0 0 J X Y else 0)))
      _ = ssum n (fun J => S1 n χ (fun Z => S1 n χ (fun X => S1 n χ (fun Y =>
            if cnt n J = j then om l 0 (fJ n J Z) * QJ n M 0 0 J X Y else 0)))) :=
          S1_ssum_comm n χ (fun Z J => S1 n χ (fun X => S1 n χ (fun Y => if cnt n J = j then om l 0 (fJ n J Z) * QJ n M 0 0 J X Y else 0)))
      _ = _ := ssum_congr (fun J _ => (e J).symm)
  rw [S3_sub, S3_pair hC (fun a => (q:Int) * Psi2 n w M 0 0 j a), p1, p2, ← ssum_sub]
  apply ssum_nonneg; intro J _
  by_cases hj : cnt n J = j
  · simp only [hj, ite_true]
    rw [← Int.sub_mul]
    apply Int.mul_nonneg
    · have := hist_W hC hj l q hcap
      simp only [W]; omega
    · exact hist_S2 T hT v b M hM J hj
  · simp only [hj, ite_false]; omega

end TripleSum
