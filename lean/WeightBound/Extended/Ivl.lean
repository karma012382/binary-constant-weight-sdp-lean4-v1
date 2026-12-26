import WeightBound.Extended.Count
/-!
# WeightBound.Extended.Ivl

**General interval rows.**  Fix code words `Z, X` at distance `i` and their four cells of sizes `K`.  For
counts `σ` (ones fixed in a set `S`) and `ρ` (zeros fixed in a set `O`), every code word `Y` lies in
`∏ C(p_g, σ_g) · ∏ C(K_g - p_g, ρ_g)` pairs `(S, O)` with `S ⊆ Y`, `O ∩ Y = ∅` (`p` = cell counts of `Y`).
For one pair, the words `Y` form a region family on the free positions with one region of size
`Σ (K_g - σ_g - ρ_g)` and weight `w - Σ σ_g`; a cap certificate bounds it by `B`.  Summing over the pairs
`(S, O)` gives `Σ_Y ivW ≤ B · ∏ C(K_g, σ_g) C(K_g - σ_g, ρ_g)`.
-/
namespace TripleSum

/-- the eight counts `(p, K - p)` -/
def e8 (K p : List Nat) : List Nat :=
  [p.getD 0 0, p.getD 1 0, p.getD 2 0, p.getD 3 0,
   K.getD 0 0 - p.getD 0 0, K.getD 1 0 - p.getD 1 0, K.getD 2 0 - p.getD 2 0, K.getD 3 0 - p.getD 3 0]

/-- interval weight `∏ C(p_g, σ_g) · ∏ C(K_g - p_g, ρ_g)` -/
def ivW (K p : List Nat) (s0 s1 s2 s3 r0 r1 r2 r3 : Nat) : Nat :=
  prodB (e8 K p) [s0, s1, s2, s3, 0, 0, 0, 0] * prodB (e8 K p) [0, 0, 0, 0, r0, r1, r2, r3]

/-- number of pairs `(S, O)`: `∏ C(K_g, σ_g) C(K_g - σ_g, ρ_g)` -/
def ivF (K : List Nat) (s0 s1 s2 s3 r0 r1 r2 r3 : Nat) : Nat :=
  prodB K [s0, s1, s2, s3] * prodB (e8 K [s0, s1, s2, s3]) [0, 0, 0, 0, r0, r1, r2, r3]

/-- free positions of one pair -/
def ivM (K : List Nat) (s0 s1 s2 s3 r0 r1 r2 r3 : Nat) : Nat :=
  (K.getD 0 0 - s0 - r0) + (K.getD 1 0 - s1 - r1) + (K.getD 2 0 - s2 - r2) + (K.getD 3 0 - s3 - r3)

def ivLe (K : List Nat) (s0 s1 s2 s3 r0 r1 r2 r3 : Nat) : Prop :=
  s0 + r0 ≤ K.getD 0 0 ∧ s1 + r1 ≤ K.getD 1 0 ∧ s2 + r2 ≤ K.getD 2 0 ∧ s3 + r3 ≤ K.getD 3 0

instance (K : List Nat) (s0 s1 s2 s3 r0 r1 r2 r3 : Nat) : Decidable (ivLe K s0 s1 s2 s3 r0 r1 r2 r3) := by
  unfold ivLe; exact inferInstance

/-- the row: `Q` on the pairs at distance `i`, minus `Mu · ivW` on the triples -/
def rowIvl (n w i : Nat) (s0 s1 s2 s3 r0 r1 r2 r3 : Nat) (Mu Q : Int) (τ : T4) : Int :=
  (if τ.c = 0 then (if τ.a = i then Q else 0) else 0)
    - (if τ.a = i then Mu * (ivW (cellsZX n w i) (patL w τ) s0 s1 s2 s3 r0 r1 r2 r3 : Int) else 0)

theorem ssum_prod_ind (n : Nat) (a b : Word → Int) :
    ssum n (fun S => ssum n (fun O => a S * b O)) = ssum n a * ssum n b := by
  rw [ssum_congr (fun S _ => ssum_mul n (a S) b), ssum_congr (G := fun S => ssum n b * a S) (fun S _ => Int.mul_comm _ _),
    ssum_mul, Int.mul_comm]

theorem sizes4_get {n : Nat} {cls : Nat → Nat} (g : Nat) (hg : g < 4) :
    (sizes n 4 cls).getD g 0 = c4 n cls (fun _ => true) g := by
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by omega
  rcases this with e | e | e | e <;> subst e <;> rfl

theorem c4_true (n : Nat) (cls : Nat → Nat) (Y : Word) (g : Nat) :
    c4 n cls (fun _ => true) g = c4 n cls Y g + cout n cls Y (fun _ => true) g := by
  rw [c4_split n cls Y]; congr 1

theorem sizes8_e8 {n : Nat} {cls : Nat → Nat} (hcls : ∀ p, p < n → cls p < 4) (Y : Word) :
    sizes n 8 (cY Y cls) = e8 (sizes n 4 cls) (comps n 4 cls Y) := by
  rw [sizes8_eq hcls, comps4_c4]
  simp only [e8, List.getD_cons_zero, List.getD_cons_succ]
  rw [sizes4_get 0 (by omega), sizes4_get 1 (by omega), sizes4_get 2 (by omega), sizes4_get 3 (by omega),
    c4_true n cls Y 0, c4_true n cls Y 1, c4_true n cls Y 2, c4_true n cls Y 3]
  have hin : ∀ g, cin n cls Y (fun _ => true) g = c4 n cls Y g := by
    intro g; unfold cin c4; apply cnt_congr; intro p _; cases Y p <;> rfl
  rw [hin 0, hin 1, hin 2, hin 3]
  simp only [Nat.add_sub_cancel_left]

/-- the interval weight of one word as a double sum over pairs `(S, O)` -/
theorem ivW_pairs {n : Nat} {cls : Nat → Nat} (hcls : ∀ p, p < n → cls p < 4) (Y : Word)
    (s0 s1 s2 s3 r0 r1 r2 r3 : Nat) :
    (ivW (sizes n 4 cls) (comps n 4 cls Y) s0 s1 s2 s3 r0 r1 r2 r3 : Int)
      = ssum n (fun S => ssum n (fun O => (if comps n 8 (cY Y cls) S = [s0, s1, s2, s3, 0, 0, 0, 0] then 1 else 0)
          * (if comps n 8 (cY Y cls) O = [0, 0, 0, 0, r0, r1, r2, r3] then 1 else 0))) := by
  rw [ssum_prod_ind, cnt_sub hcls Y _ rfl, cnt_sub hcls Y _ rfl, sizes8_e8 hcls]
  unfold ivW; push_cast; rfl

/-- one pair `(S, O)`: at most `B` code words -/
theorem ivl_pair {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {cls : Nat → Nat}
    (hcls : ∀ p, p < n → cls p < 4) (s0 s1 s2 s3 r0 r1 r2 r3 : Nat)
    (hle : ivLe (sizes n 4 cls) s0 s1 s2 s3 r0 r1 r2 r3) (B : Nat)
    (hcap : CapOK (2 * δ) [(ivM (sizes n 4 cls) s0 s1 s2 s3 r0 r1 r2 r3, w - (s0 + s1 + s2 + s3))] B) (S O : Word) :
    S1 n χ (fun Y => (if comps n 8 (cY Y cls) S = [s0, s1, s2, s3, 0, 0, 0, 0] then 1 else 0)
        * (if comps n 8 (cY Y cls) O = [0, 0, 0, 0, r0, r1, r2, r3] then 1 else 0))
      ≤ (B : Int) * (if comps n 4 cls S = [s0, s1, s2, s3] then
          (if comps n 8 (cY S cls) O = [0, 0, 0, 0, r0, r1, r2, r3] then 1 else 0) else 0) := by
  let φ : Word → Bool := fun Y => χ Y && decide (comps n 8 (cY Y cls) S = [s0, s1, s2, s3, 0, 0, 0, 0]
    ∧ comps n 8 (cY Y cls) O = [0, 0, 0, 0, r0, r1, r2, r3])
  have e : S1 n χ (fun Y => (if comps n 8 (cY Y cls) S = [s0, s1, s2, s3, 0, 0, 0, 0] then (1:Int) else 0)
        * (if comps n 8 (cY Y cls) O = [0, 0, 0, 0, r0, r1, r2, r3] then 1 else 0)) = fcount n φ := by
    unfold S1 fcount; apply ssum_congr; intro Y _
    by_cases hY : χ Y = true
    · by_cases h1 : comps n 8 (cY Y cls) S = [s0, s1, s2, s3, 0, 0, 0, 0]
      · by_cases h2 : comps n 8 (cY Y cls) O = [0, 0, 0, 0, r0, r1, r2, r3]
        · simp [φ, hY, h1, h2]
        · simp [φ, hY, h1, h2]
      · simp [φ, hY, h1]
    · simp [φ, hY]
  rw [e]
  by_cases hex : ∃ Y0, Canon n Y0 ∧ φ Y0 = true
  · obtain ⟨Y0, _, hY0⟩ := hex
    simp only [φ, Bool.and_eq_true, decide_eq_true_eq] at hY0
    obtain ⟨hY0c, h1, h2⟩ := hY0
    obtain ⟨hSY, hS4⟩ := (sub_iff hcls Y0 S s0 s1 s2 s3).mp h1
    obtain ⟨hOY, hO4⟩ := (dis_iff hcls Y0 O r0 r1 r2 r3).mp h2
    have hSO : ∀ p, p < n → O p = true → S p = false := by
      intro p hp hO
      cases hS : S p
      · rfl
      · have := hSY p hp hS; rw [hOY p hp hO] at this; cases this
    have hO8 : comps n 8 (cY S cls) O = [0, 0, 0, 0, r0, r1, r2, r3] := (dis_iff hcls S O r0 r1 r2 r3).mpr ⟨hSO, hO4⟩
    simp only [hS4, hO8, ite_true, Int.mul_one]
    -- sizes
    have hcS : cnt n S = s0 + s1 + s2 + s3 := by
      rw [cnt_of_c4 S hcls]; rw [comps4_c4] at hS4; simp only [List.cons.injEq] at hS4; omega
    have hcO : cnt n O = r0 + r1 + r2 + r3 := by
      rw [cnt_of_c4 O hcls]; rw [comps4_c4] at hO4; simp only [List.cons.injEq] at hO4; omega
    have hcn : n = (sizes n 4 cls).getD 0 0 + (sizes n 4 cls).getD 1 0 + (sizes n 4 cls).getD 2 0 + (sizes n 4 cls).getD 3 0 := by
      rw [sizes4_get 0 (by omega), sizes4_get 1 (by omega), sizes4_get 2 (by omega), sizes4_get 3 (by omega),
        ← cnt_of_c4 (fun _ => true) hcls, cnt_true]
    let clsF : Nat → Nat := fun p => if (S p || O p) = true then 1 else 0
    have hF : RegFam (2 * δ) n [(ivM (sizes n 4 cls) s0 s1 s2 s3 r0 r1 r2 r3, w - (s0 + s1 + s2 + s3))] clsF φ := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro g hg
        have hg0 : g = 0 := by simp at hg; omega
        subst hg0
        show cnt n (fun x => clsF x == 0) = ivM (sizes n 4 cls) s0 s1 s2 s3 r0 r1 r2 r3
        have e1 : cnt n (fun x => clsF x == 0) = cnt n (fun x => !(S x || O x)) := by
          apply cnt_congr; intro x _; simp only [clsF]; cases (S x || O x) <;> rfl
        have e2 := cnt_split n (fun _ => true) (fun x => S x || O x)
        have e3 : cnt n (fun x => true && (S x || O x)) = cnt n S + cnt n O := by
          rw [← cnt_add_disj n S O (fun p hp => by
            cases hO : O p
            · simp
            · simp [hSO p hp hO])]
          apply cnt_congr; intro x _; simp
        have e4 : cnt n (fun x => true && !(S x || O x)) = cnt n (fun x => !(S x || O x)) :=
          cnt_congr (fun x _ => by simp)
        rw [cnt_true] at e2
        unfold ivLe at hle
        unfold ivM
        omega
      · intro Y hYc hY g hg
        have hg0 : g = 0 := by simp at hg; omega
        subst hg0
        simp only [φ, Bool.and_eq_true, decide_eq_true_eq] at hY
        obtain ⟨hYc', k1, k2⟩ := hY
        obtain ⟨hSY', _⟩ := (sub_iff hcls Y S s0 s1 s2 s3).mp k1
        obtain ⟨hOY', _⟩ := (dis_iff hcls Y O r0 r1 r2 r3).mp k2
        show cnt n (fun x => Y x && (clsF x == 0)) = w - (s0 + s1 + s2 + s3)
        have hw := hC.weight Y hYc'
        have e1 := cnt_split n Y (fun x => S x || O x)
        have e2 : cnt n (fun x => Y x && (S x || O x)) = cnt n S := by
          apply cnt_congr; intro x hx
          cases hS : S x
          · cases hO : O x
            · simp
            · simp [hOY' x hx hO]
          · simp [hSY' x hx hS]
        have e3 : cnt n (fun x => Y x && (clsF x == 0)) = cnt n (fun x => Y x && !(S x || O x)) := by
          apply cnt_congr; intro x _; simp only [clsF]; cases (S x || O x) <;> rfl
        omega
      · intro Y Y' _ _ hY hY' x hx hL
        simp only [φ, Bool.and_eq_true, decide_eq_true_eq] at hY hY'
        obtain ⟨hSY1, _⟩ := (sub_iff hcls Y S s0 s1 s2 s3).mp hY.2.1
        obtain ⟨hOY1, _⟩ := (dis_iff hcls Y O r0 r1 r2 r3).mp hY.2.2
        obtain ⟨hSY2, _⟩ := (sub_iff hcls Y' S s0 s1 s2 s3).mp hY'.2.1
        obtain ⟨hOY2, _⟩ := (dis_iff hcls Y' O r0 r1 r2 r3).mp hY'.2.2
        have hSO' : (S x || O x) = true := by
          simp only [List.length_cons, List.length_nil, clsF] at hL
          cases e : (S x || O x)
          · simp [e] at hL
          · rfl
        cases hS : S x
        · have hO : O x = true := by simpa [hS] using hSO'
          rw [hOY1 x hx hO, hOY2 x hx hO]
        · rw [hSY1 x hx hS, hSY2 x hx hS]
      · intro Y Y' _ _ hY hY' hne
        simp only [φ, Bool.and_eq_true] at hY hY'
        exact code_dst hC hY.1 hY'.1 hne
    exact hcap n clsF φ hF
  · have : fcount n φ = 0 := ssum_eq_zero (fun Y hY => by
      have : φ Y = false := by
        cases e : φ Y
        · rfl
        · exact absurd ⟨Y, hY, e⟩ hex
      simp [this])
    rw [this]
    apply Int.mul_nonneg (Int.natCast_nonneg B)
    split
    · split <;> omega
    · omega

/-- summing the pairs `(S, O)` -/
theorem ivl_pairs_sum {n : Nat} {cls : Nat → Nat} (hcls : ∀ p, p < n → cls p < 4) (s0 s1 s2 s3 r0 r1 r2 r3 : Nat) :
    ssum n (fun S => ssum n (fun O => (if comps n 4 cls S = [s0, s1, s2, s3] then
        (if comps n 8 (cY S cls) O = [0, 0, 0, 0, r0, r1, r2, r3] then (1:Int) else 0) else 0)))
      = (ivF (sizes n 4 cls) s0 s1 s2 s3 r0 r1 r2 r3 : Int) := by
  have e : ∀ S, ssum n (fun O => (if comps n 4 cls S = [s0, s1, s2, s3] then
        (if comps n 8 (cY S cls) O = [0, 0, 0, 0, r0, r1, r2, r3] then (1:Int) else 0) else 0))
      = (if comps n 4 cls S = [s0, s1, s2, s3] then 1 else 0)
          * (prodB (e8 (sizes n 4 cls) [s0, s1, s2, s3]) [0, 0, 0, 0, r0, r1, r2, r3] : Int) := by
    intro S
    by_cases h : comps n 4 cls S = [s0, s1, s2, s3]
    · simp only [h, ite_true, Int.one_mul]
      rw [cnt_sub hcls S _ rfl, sizes8_e8 hcls, h]
    · simp only [h, ite_false, Int.zero_mul]; exact ssum_zero n
  rw [ssum_congr (fun S _ => e S)]
  rw [ssum_congr (G := fun S => (prodB (e8 (sizes n 4 cls) [s0, s1, s2, s3]) [0, 0, 0, 0, r0, r1, r2, r3] : Int)
      * (if comps n 4 cls S = [s0, s1, s2, s3] then 1 else 0)) (fun S _ => Int.mul_comm _ _), ssum_mul,
    cnt_sub4 hcls _ rfl]
  unfold ivF; push_cast; rw [Int.mul_comm]

/-- **interval count** for one pair of code words -/
theorem ivl_count {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {Z X : Word} (hZ : χ Z = true)
    (hX : χ X = true) (s0 s1 s2 s3 r0 r1 r2 r3 : Nat)
    (hle : ivLe (cellsZX n w (hd n Z X)) s0 s1 s2 s3 r0 r1 r2 r3) (B : Nat)
    (hcap : CapOK (2 * δ) [(ivM (cellsZX n w (hd n Z X)) s0 s1 s2 s3 r0 r1 r2 r3, w - (s0 + s1 + s2 + s3))] B) :
    S1 n χ (fun Y => (ivW (cellsZX n w (hd n Z X)) (patL w (typ n Z X Y)) s0 s1 s2 s3 r0 r1 r2 r3 : Int))
      ≤ (B : Int) * ivF (cellsZX n w (hd n Z X)) s0 s1 s2 s3 r0 r1 r2 r3 := by
  have hcls : ∀ p, p < n → clsZX Z X p < 4 := fun p _ => clsZX_lt Z X p
  have hK := sizes_ZX hC hZ hX
  rw [← hK] at hle hcap ⊢
  have e1 : S1 n χ (fun Y => (ivW (sizes n 4 (clsZX Z X)) (patL w (typ n Z X Y)) s0 s1 s2 s3 r0 r1 r2 r3 : Int))
      = S1 n χ (fun Y => ssum n (fun S => ssum n (fun O =>
          (if comps n 8 (cY Y (clsZX Z X)) S = [s0, s1, s2, s3, 0, 0, 0, 0] then 1 else 0)
          * (if comps n 8 (cY Y (clsZX Z X)) O = [0, 0, 0, 0, r0, r1, r2, r3] then 1 else 0)))) := by
    apply S1_congr; intro Y hY
    rw [patL_comps hC hZ hX hY, ivW_pairs hcls]
  rw [e1, S1_ssum_comm, ssum_congr (fun S _ => S1_ssum_comm n χ _), ← ivl_pairs_sum hcls, ← ssum_mul]
  apply ssum_le; intro S _
  rw [← ssum_mul]
  apply ssum_le; intro O _
  exact ivl_pair hC hcls s0 s1 s2 s3 r0 r1 r2 r3 hle B hcap S O

/-- **interval row** -/
theorem ivl_ok {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (i s0 s1 s2 s3 r0 r1 r2 r3 : Nat)
    (hle : ivLe (cellsZX n w i) s0 s1 s2 s3 r0 r1 r2 r3) (B : Nat)
    (hcap : CapOK (2 * δ) [(ivM (cellsZX n w i) s0 s1 s2 s3 r0 r1 r2 r3, w - (s0 + s1 + s2 + s3))] B)
    (Mu Q : Int) (hMu : 0 ≤ Mu) (hQ : Mu * ((B * ivF (cellsZX n w i) s0 s1 s2 s3 r0 r1 r2 r3 : Nat) : Int) ≤ Q) :
    0 ≤ S3 n χ (fun Z X Y => rowIvl n w i s0 s1 s2 s3 r0 r1 r2 r3 Mu Q (typ n Z X Y)) := by
  unfold rowIvl
  rw [S3_sub, S3_pair hC (fun a => if a = i then Q else 0)]
  unfold S3 S2; rw [← S1_sub]; apply S1_nonneg; intro Z hZ; try dsimp only
  rw [← S1_sub]; apply S1_nonneg; intro X hX; try dsimp only
  show 0 ≤ (if hd n Z X = i then Q else 0)
    - S1 n χ (fun Y => if hd n Z X = i then Mu * (ivW (cellsZX n w i) (patL w (typ n Z X Y)) s0 s1 s2 s3 r0 r1 r2 r3 : Int)
        else 0)
  by_cases h : hd n Z X = i
  · simp only [h, ite_true]
    have hc := ivl_count hC hZ hX s0 s1 s2 s3 r0 r1 r2 r3 (by rw [h]; exact hle) B (by rw [h]; exact hcap)
    rw [h] at hc
    rw [S1_mul]
    have := Int.mul_le_mul_of_nonneg_left hc hMu
    push_cast at hQ
    omega
  · simp only [h, ite_false]; rw [S1_zero]; omega

end TripleSum
