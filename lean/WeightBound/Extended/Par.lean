import WeightBound.Extended.Count
/-!
# WeightBound.Extended.Par

The parent row: for a pair `(Z, X)` of the code at distance `l`, the number of code words `Y` whose cell
counts over `(Z∩X, Z∖X, X∖Z, rest)` equal `σ` is at most the number `Π C(K_g, σ_g)` of all such words.
No capacity certificate is needed.
-/
namespace TripleSum

def rowPar (w l : Nat) (σ : List Nat) (Mu Q : Int) (τ : T4) : Int :=
  (if τ.c = 0 then (if τ.a = l then Q else 0) else 0)
    - (if τ.a = l then (if patL w τ = σ then Mu else 0) else 0)

theorem par_count {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {Z X : Word} (hZ : χ Z = true)
    (hX : χ X = true) (σ : List Nat) (hσ : σ.length = 4) :
    S1 n χ (fun Y => if patL w (typ n Z X Y) = σ then 1 else 0) ≤ (prodB (cellsZX n w (hd n Z X)) σ : Int) := by
  rw [← sizes_ZX hC hZ hX, ← cnt_sub4 (fun p _ => clsZX_lt Z X p) σ hσ]
  unfold S1; apply ssum_le; intro Y _
  by_cases hY : χ Y = true
  · simp only [hY, ite_true]; rw [patL_comps hC hZ hX hY]; exact Int.le_refl _
  · have h0 : χ Y = false := by simpa using hY
    simp only [h0, Bool.false_eq_true, ite_false]; split <;> omega

/-- **parent row** -/
theorem par_ok {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (l : Nat) (σ : List Nat) (hσ : σ.length = 4)
    (Mu Q : Int) (hMu : 0 ≤ Mu) (hQ : Mu * (prodB (cellsZX n w l) σ : Int) ≤ Q) :
    0 ≤ S3 n χ (fun Z X Y => rowPar w l σ Mu Q (typ n Z X Y)) := by
  unfold rowPar
  rw [S3_sub, S3_pair hC (fun a => if a = l then Q else 0)]
  unfold S3 S2; rw [← S1_sub]; apply S1_nonneg; intro Z0 hZ; try dsimp only
  rw [← S1_sub]; apply S1_nonneg; intro X0 hX; try dsimp only
  show 0 ≤ (if hd n Z0 X0 = l then Q else 0)
    - S1 n χ (fun Y => if hd n Z0 X0 = l then (if patL w (typ n Z0 X0 Y) = σ then Mu else 0) else 0)
  by_cases h : hd n Z0 X0 = l
  · simp only [h, ite_true]
    have hc := par_count hC hZ hX σ hσ
    rw [h] at hc
    rw [S1_congr (G := fun Y => Mu * (if patL w (typ n Z0 X0 Y) = σ then 1 else 0)) (fun Y _ => by split <;> simp),
      S1_mul]
    have := Int.mul_le_mul_of_nonneg_left hc hMu
    omega
  · simp only [h, ite_false]; rw [S1_zero]; omega

end TripleSum
