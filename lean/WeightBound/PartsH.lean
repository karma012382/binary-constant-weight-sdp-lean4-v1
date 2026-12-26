import WeightBound.PartsA
/-!
# WeightBound.PartsH

Hole blocks: for every `j`-set `J`, the weighted count `W(J) = Σ_{Z ∈ C} ω(|J ∩ Z|)` is at most `q`,
and `Σ_J (q - W(J)) Q_J ≥ 0` with positive forms `Q_J`.
-/
namespace TripleSum

def om (r q l : Nat) : Int := if l < r then 0 else if l = r then 1 else (q : Int)

theorem cnt_eq_of_mono {n : Nat} {f g : Nat → Bool} (h : ∀ p, p < n → f p = true → g p = true) (he : cnt n f = cnt n g) :
    ∀ p, p < n → g p = true → f p = true := by
  intro p hp hg
  cases hf : f p
  · exfalso
    have : cnt n f < cnt n g := by
      have h1 := cnt_split n g f
      have h2 : cnt n (fun x => g x && f x) = cnt n f := cnt_congr (fun x hx => by
        cases hfx : f x
        · simp
        · simp [h x hx hfx])
      have h3 : 0 < cnt n (fun x => g x && !f x) := by
        have := cnt_mono (n := n) (f := fun x => x == p) (g := fun x => g x && !f x) (fun x hx e => by
          have : x = p := by simpa using e
          subst this; simp [hg, hf])
        have h4 : 0 < cnt n (fun x => x == p) := by
          have := cnt_rm1 hp (fun x => x == p); simp at this; omega
        omega
      omega
    omega
  · rfl

theorem S1_le_one {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (P : Word → Bool)
    (h : ∀ Z Z', χ Z = true → χ Z' = true → P Z = true → P Z' = true → Z = Z') :
    S1 n χ (fun Z => if P Z = true then 1 else 0) ≤ 1 := by
  by_cases hex : ∃ Z0, χ Z0 = true ∧ P Z0 = true
  · obtain ⟨Z0, hZ0, hP0⟩ := hex
    rw [S1_congr (G := fun Z => if hd n Z0 Z = 0 then (fun _ => (1:Int)) Z else 0) (fun Z hZ => by
      by_cases hPZ : P Z = true
      · have := h Z Z0 hZ hZ0 hPZ hP0; subst this; simp [hPZ, hd_self]
      · have : hd n Z0 Z ≠ 0 := by
          intro h0
          have := eq_of_hd_zero (hC.canon Z0 hZ0) (hC.canon Z hZ) (by rw [hC.weight Z0 hZ0, hC.weight Z hZ]) h0
          subst this; exact hPZ hP0
        simp [hPZ, this])]
    rw [S1_delta hC hZ0]; omega
  · rw [S1_eq_zero (fun Z hZ => by
      have : ¬ P Z = true := fun hP => hex ⟨Z, hZ, hP⟩
      simp [this])]; omega

theorem S1_psum (n m : Nat) (χ : Word → Bool) (F : Word → Nat → Int) :
    S1 n χ (fun Z => psum m (fun p => F Z p)) = psum m (fun p => S1 n χ (fun Z => F Z p)) := by
  unfold S1
  have : ∀ Z, (if χ Z = true then psum m (fun p => F Z p) else 0) = psum m (fun p => if χ Z = true then F Z p else 0) := by
    intro Z; by_cases hZ : χ Z = true
    · simp [hZ]
    · simp [hZ]; exact (psum_zero m).symm
  rw [ssum_congr (fun Z _ => this Z), ssum_psum]

def fJ (n : Nat) (J Z : Word) : Nat := cnt n (fun p => J p && Z p)

theorem window_pair {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {J : Word} {j : Nat} (hj : cnt n J = j)
    (r : Nat) (hr : j + (w - δ) ≤ 2 * r) (Z Z' : Word) (hZ : χ Z = true) (hZ' : χ Z' = true) (hne : Z ≠ Z')
    (h1 : r ≤ fJ n J Z) (h2 : r ≤ fJ n J Z') :
    fJ n J Z = r ∧ fJ n J Z' = r ∧ (∀ p, p < n → J p = true → Z p = true ∨ Z' p = true) ∧
      (∀ p, p < n → Z p = true → Z' p = true → J p = true) := by
  unfold fJ at *
  have ie := cnt_lin n (fun _ => true) [fun p => J p && Z p, fun p => J p && !Z p && Z' p, fun p => J p && !Z p && !Z' p,
    fun p => !J p] (fun p => by
      simp only [List.map, nsumL]
      generalize J p = a; generalize Z p = b; generalize Z' p = c
      cases a <;> cases b <;> cases c <;> rfl)
  have ie2 := cnt_lin n (fun p => J p && Z' p) [fun p => J p && Z p && Z' p, fun p => J p && !Z p && Z' p]
    (fun p => by
      simp only [List.map, nsumL]
      generalize J p = a; generalize Z p = b; generalize Z' p = c
      cases a <;> cases b <;> cases c <;> rfl)
  have ie3 := cnt_lin n J [fun p => J p && Z p, fun p => J p && !Z p && Z' p, fun p => J p && !Z p && !Z' p]
    (fun p => by
      simp only [List.map, nsumL]
      generalize J p = a; generalize Z p = b; generalize Z' p = c
      cases a <;> cases b <;> cases c <;> rfl)
  simp only [List.map, nsumL, cnt_true] at ie ie2 ie3
  have hzz := cnt_split n Z Z'
  have hd1 := hC.dist Z Z' hZ hZ' hne
  have wZ := hC.weight Z hZ
  have m1 : cnt n (fun p => J p && Z p && Z' p) ≤ cnt n (fun p => Z p && Z' p) := cnt_mono (fun p _ h => by
    revert h; generalize J p = a; generalize Z p = b; generalize Z' p = c
    cases a <;> cases b <;> cases c <;> simp)
  unfold hd at hd1
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro p hp hJp
    have hcnt : cnt n (fun p => J p && !Z p && !Z' p) = 0 := by omega
    have := cnt_eq_zero hcnt p hp
    revert this hJp; generalize J p = a; generalize Z p = b; generalize Z' p = c
    cases a <;> cases b <;> cases c <;> simp
  · intro p hp hZp hZ'p
    have := cnt_eq_of_mono (n := n) (f := fun p => J p && Z p && Z' p) (g := fun p => Z p && Z' p)
      (fun p _ h => by
        revert h; generalize J p = a; generalize Z p = b; generalize Z' p = c
        cases a <;> cases b <;> cases c <;> simp) (by omega)
      p hp (by simp [hZp, hZ'p])
    revert this; generalize J p = a; cases a <;> simp

/-- the window lemma -/
theorem W_le {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {J : Word} (hJ : Canon n J) {j : Nat} (hj : cnt n J = j)
    (r q : Nat) (hr : j + (w - δ) ≤ 2 * r) (hδ : δ ≤ w)
    (hq : (0 < j - r ∧ j / (j - r) ≤ q) ∨ (0 < w - r ∧ (n - j) / (w - r) ≤ q)) :
    S1 n χ (fun Z => om r q (cnt n (fun p => J p && Z p))) ≤ q := by
  have pw : ∀ Z Z', χ Z = true → χ Z' = true → Z ≠ Z' → r ≤ fJ n J Z → r ≤ fJ n J Z' →
      fJ n J Z = r ∧ fJ n J Z' = r ∧ (∀ p, p < n → J p = true → Z p = true ∨ Z' p = true) ∧
        (∀ p, p < n → Z p = true → Z' p = true → J p = true) :=
    fun Z Z' hZ hZ' hne h1 h2 => window_pair hC hj r hr Z Z' hZ hZ' hne h1 h2
  show S1 n χ (fun Z => om r q (fJ n J Z)) ≤ q
  by_cases hA : ∃ Z0, χ Z0 = true ∧ r < fJ n J Z0
  · obtain ⟨Z0, hZ0, hr0⟩ := hA
    rw [S1_congr (G := fun Z => if hd n Z0 Z = 0 then om r q (fJ n J Z) else 0) (fun Z hZ => by
      by_cases h0 : hd n Z0 Z = 0
      · simp [h0]
      · have hne : Z0 ≠ Z := fun e => by subst e; exact h0 (hd_self n Z0)
        have : fJ n J Z < r := by
          rcases Nat.lt_or_ge (fJ n J Z) r with h | h
          · exact h
          · have := (pw Z0 Z hZ0 hZ hne (by omega) h).1; omega
        simp only [h0, ite_false]; unfold om; simp [this])]
    rw [S1_delta hC hZ0]
    unfold om; simp only [show ¬ fJ n J Z0 < r from by omega, show ¬ fJ n J Z0 = r from by omega, ite_false]; exact Int.le_refl _
  · have hB : ∀ Z, χ Z = true → fJ n J Z ≤ r := fun Z hZ => by
      rcases Nat.lt_or_ge r (fJ n J Z) with h | h
      · exact absurd ⟨Z, hZ, h⟩ hA
      · exact h
    -- the count of boundary words
    let c : Int := S1 n χ (fun Z => if fJ n J Z = r then 1 else 0)
    have hc : S1 n χ (fun Z => om r q (fJ n J Z)) = c := by
      apply S1_congr; intro Z hZ
      have := hB Z hZ
      unfold om
      by_cases e : fJ n J Z = r
      · simp [e]
      · simp [e, show fJ n J Z < r from by omega]
    rw [hc]
    have c0 : 0 ≤ c := S1_nonneg (fun Z _ => by split <;> omega)
    -- c (j - r) ≤ j
    have cJ : c * ((j - r : Nat) : Int) ≤ (j : Int) := by
      have e : c * ((j - r : Nat) : Int) = psum n (fun p => if J p = true then S1 n χ (fun Z => if (fJ n J Z == r && !Z p) = true then 1 else 0) else 0) := by
        simp only [c]; rw [Int.mul_comm, ← S1_mul]
        rw [S1_congr (G := fun Z => psum n (fun p => if J p = true then (if (fJ n J Z == r && !Z p) = true then 1 else 0) else 0)) (fun Z hZ => by
          by_cases e : fJ n J Z = r
          · have hs := cnt_split n J Z
            have : cnt n (fun p => J p && !Z p) = j - r := by unfold fJ at e; omega
            simp only [e, ite_true, Int.mul_one, beq_self_eq_true, Bool.true_and]
            rw [← this, ← psum_cnt]; apply psum_congr; intro p _; cases J p <;> cases Z p <;> rfl
          · have : (fJ n J Z == r) = false := by simp [e]
            simp only [e, ite_false, Int.mul_zero, this, Bool.false_and]; simp; exact (psum_zero n).symm)]
        rw [S1_psum]; apply psum_congr; intro p _
        by_cases hJp : J p = true
        · simp [hJp]
        · simp [hJp]; exact S1_zero n χ
      rw [e, ← hj, ← psum_cnt]
      apply psum_le; intro p hp
      by_cases hJp : J p = true
      · simp only [hJp, ite_true]
        apply S1_le_one hC
        intro Z Z' hZ hZ' h1 h2
        by_cases hne : Z = Z'
        · exact hne
        · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1 h2
          have := (pw Z Z' hZ hZ' hne (by omega) (by omega)).2.2.1 p hp hJp
          simp_all
      · simp [hJp]
    -- c (w - r) ≤ n - j
    have cN : c * ((w - r : Nat) : Int) ≤ ((n - j : Nat) : Int) := by
      have e : c * ((w - r : Nat) : Int) = psum n (fun p => if J p = false then S1 n χ (fun Z => if (fJ n J Z == r && Z p) = true then 1 else 0) else 0) := by
        simp only [c]; rw [Int.mul_comm, ← S1_mul]
        rw [S1_congr (G := fun Z => psum n (fun p => if J p = false then (if (fJ n J Z == r && Z p) = true then 1 else 0) else 0)) (fun Z hZ => by
          by_cases e : fJ n J Z = r
          · have hs := cnt_split n Z J
            have e2 : cnt n (fun p => Z p && J p) = cnt n (fun p => J p && Z p) := cnt_congr (fun p _ => by cases J p <;> cases Z p <;> rfl)
            have wZ := hC.weight Z hZ
            have : cnt n (fun p => Z p && !J p) = w - r := by unfold fJ at e; omega
            simp only [e, ite_true, Int.mul_one, beq_self_eq_true, Bool.true_and]
            rw [← this, ← psum_cnt]; apply psum_congr; intro p _; cases J p <;> cases Z p <;> rfl
          · have : (fJ n J Z == r) = false := by simp [e]
            simp only [e, ite_false, Int.mul_zero, this, Bool.false_and]; simp; exact (psum_zero n).symm)]
        rw [S1_psum]; apply psum_congr; intro p _
        by_cases hJp : J p = false
        · simp [hJp]
        · simp [hJp]; exact S1_zero n χ
      have hJc : n - j = cnt n (fun p => !J p) := by
        have := cnt_lin n (fun p => true) [J, fun p => !J p] (fun p => by simp only [List.map, nsumL]; cases J p <;> rfl)
        simp only [List.map, nsumL, cnt_true] at this; omega
      rw [e, hJc, ← psum_cnt]
      apply psum_le; intro p hp
      by_cases hJp : J p = false
      · simp only [hJp, ite_true]
        apply S1_le_one hC
        intro Z Z' hZ hZ' h1 h2
        by_cases hne : Z = Z'
        · exact hne
        · simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
          have := (pw Z Z' hZ hZ' hne (by omega) (by omega)).2.2.2 p hp h1.2 h2.2
          simp_all
      · have : J p = true := by cases h : J p <;> simp_all
        simp [this]
    -- conclude
    obtain ⟨c', hc'⟩ : ∃ c' : Nat, c = c' := ⟨c.toNat, (Int.toNat_of_nonneg c0).symm⟩
    rw [hc'] at cJ cN ⊢
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : c' * (j - r) ≤ j := by exact_mod_cast cJ
      have : c' ≤ j / (j - r) := (Nat.le_div_iff_mul_le h1).mpr this
      exact_mod_cast (Nat.le_trans this h2)
    · have : c' * (w - r) ≤ n - j := by exact_mod_cast cN
      have : c' ≤ (n - j) / (w - r) := (Nat.le_div_iff_mul_le h1).mpr this
      exact_mod_cast (Nat.le_trans this h2)

/-! ## the hole block -/

/-- kernel of a `j`-set `J` on the composition `s` of `J` over the cells `(X∩Y, X∖Y, Y∖X, rest)` of sizes `P` -/
def phiH (M : Nat → Nat → Int) (k h : Nat) (P s : List Nat) : Int :=
  M (s.getD 0 0 + s.getD 1 0) (s.getD 0 0 + s.getD 2 0) * Hz k (s.getD 3 0) (s.getD 2 0) (s.getD 1 0) (s.getD 0 0)
    * Hz h (P.getD 3 0 - s.getD 3 0) (P.getD 2 0 - s.getD 2 0) (P.getD 1 0 - s.getD 1 0) (P.getD 0 0 - s.getD 0 0)

def Psi2 (n w : Nat) (M : Nat → Nat → Int) (k h j i : Nat) : Int :=
  compSum (cellsZX n w i) j (fun s => phiH M k h (cellsZX n w i) s)

/-- the eight Venn cells `(111,110,101,100,011,010,001,000)` of a type -/
def cells8 (n w : Nat) (τ : T4) : List Nat :=
  [τ.t, w - τ.a - τ.t, w - τ.b - τ.t, τ.a + τ.b + τ.t - w, w - τ.c - τ.t, τ.a + τ.c + τ.t - w, τ.b + τ.c + τ.t - w,
    n - τ.a - τ.b - τ.c - τ.t]

def fold8 (y : List Nat) : List Nat :=
  [y.getD 0 0 + y.getD 4 0, y.getD 1 0 + y.getD 5 0, y.getD 2 0 + y.getD 6 0, y.getD 3 0 + y.getD 7 0]

def zsum4 (y : List Nat) : Nat := y.getD 0 0 + y.getD 1 0 + y.getD 2 0 + y.getD 3 0

def Psi3 (n w : Nat) (M : Nat → Nat → Int) (k h j r q : Nat) (τ : T4) : Int :=
  compSum (cells8 n w τ) j (fun y => om r q (zsum4 y) * phiH M k h (cellsZX n w τ.c) (fold8 y))

def QJ (n : Nat) (M : Nat → Nat → Int) (k h : Nat) (J X Y : Word) : Int :=
  M (fJ n J X) (fJ n J Y) * (Kp n k J X Y * (Kp n h (fun p => !J p) X Y * 1))

theorem QJ_eq {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {X Y : Word} (hX : χ X = true) (hY : χ Y = true)
    (M : Nat → Nat → Int) (k h : Nat) (J : Word) :
    QJ n M k h J X Y = phiH M k h (cellsZX n w (hd n X Y)) (comps n 4 (clsZX X Y) J) := by
  rw [comps_XY n J X Y, ← sizes_ZX hC hX hY, sizes_XY_cells]
  simp only [phiH, QJ, List.getD_cons_zero, List.getD_cons_succ]
  rw [Kp_eq, Kp_eq]
  have q : ∀ (f g : Nat → Bool), (∀ p, f p = g p) → cnt n f = cnt n g := fun f g h => cnt_congr (fun p _ => h p)
  have fX : fJ n J X = ec n J X Y true true true + ec n J X Y true true false := by
    unfold fJ ec
    rw [cnt_lin n (fun p => J p && X p) [fun p => (J p == true) && (X p == true) && (Y p == true),
      fun p => (J p == true) && (X p == true) && (Y p == false)]
      (fun p => by simp only [List.map, nsumL]; cases J p <;> cases X p <;> cases Y p <;> rfl)]
    simp only [List.map, nsumL]; omega
  have fY : fJ n J Y = ec n J X Y true true true + ec n J X Y true false true := by
    unfold fJ ec
    rw [cnt_lin n (fun p => J p && Y p) [fun p => (J p == true) && (X p == true) && (Y p == true),
      fun p => (J p == true) && (X p == false) && (Y p == true)]
      (fun p => by simp only [List.map, nsumL]; cases J p <;> cases X p <;> cases Y p <;> rfl)]
    simp only [List.map, nsumL]; omega
  have a1 : cA n J X Y = ec n J X Y true false false := q _ _ (fun p => by cases J p <;> cases X p <;> cases Y p <;> rfl)
  have a2 : cB n J X Y = ec n J X Y true false true := q _ _ (fun p => by cases J p <;> cases X p <;> cases Y p <;> rfl)
  have a3 : cC n J X Y = ec n J X Y true true false := q _ _ (fun p => by cases J p <;> cases X p <;> cases Y p <;> rfl)
  have a4 : cZ n J X Y = ec n J X Y true true true := q _ _ (fun p => by cases J p <;> cases X p <;> cases Y p <;> rfl)
  have b1 : cA n (fun p => !J p) X Y = cnt n (fun p => !X p && !Y p) - ec n J X Y true false false := by
    rw [← q (fun p => (X p == false) && (Y p == false)) _ (fun p => by cases X p <;> cases Y p <;> rfl), ← ec_compl]
    exact q _ _ (fun p => by dsimp only; cases J p <;> cases X p <;> cases Y p <;> rfl)
  have b2 : cB n (fun p => !J p) X Y = cnt n (fun p => !X p && Y p) - ec n J X Y true false true := by
    rw [← q (fun p => (X p == false) && (Y p == true)) _ (fun p => by cases X p <;> cases Y p <;> rfl), ← ec_compl]
    exact q _ _ (fun p => by dsimp only; cases J p <;> cases X p <;> cases Y p <;> rfl)
  have b3 : cC n (fun p => !J p) X Y = cnt n (fun p => X p && !Y p) - ec n J X Y true true false := by
    rw [← q (fun p => (X p == true) && (Y p == false)) _ (fun p => by cases X p <;> cases Y p <;> rfl), ← ec_compl]
    exact q _ _ (fun p => by dsimp only; cases J p <;> cases X p <;> cases Y p <;> rfl)
  have b4 : cZ n (fun p => !J p) X Y = cnt n (fun p => X p && Y p) - ec n J X Y true true true := by
    rw [← q (fun p => (X p == true) && (Y p == true)) _ (fun p => by cases X p <;> cases Y p <;> rfl), ← ec_compl]
    exact q _ _ (fun p => by dsimp only; cases J p <;> cases X p <;> cases Y p <;> rfl)
  rw [fX, fY, a1, a2, a3, a4, b1, b2, b3, b4, Int.mul_one, Int.mul_assoc]

theorem hole_sum2 {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {X Y : Word} (hX : χ X = true) (hY : χ Y = true)
    (M : Nat → Nat → Int) (k h j : Nat) :
    ssum n (fun J => if cnt n J = j then QJ n M k h J X Y else 0) = Psi2 n w M k h j (hd n X Y) := by
  unfold Psi2
  rw [← sizes_ZX hC hX hY, ← ssum_wt_comps (fun p _ => clsZX_lt X Y p)]
  apply ssum_congr; intro J _
  rw [QJ_eq hC hX hY, sizes_ZX hC hX hY]

def cls8 (Z X Y : Word) (p : Nat) : Nat := (if Z p = true then 0 else 4) + clsZX X Y p

theorem cls8_lt (Z X Y : Word) (p : Nat) : cls8 Z X Y p < 8 := by
  unfold cls8 clsZX; split <;> split <;> split <;> omega

def ec4 (n : Nat) (J Z X Y : Word) (z x y : Bool) : Nat :=
  cnt n (fun p => J p && (Z p == z) && (X p == x) && (Y p == y))

theorem comps8 (n : Nat) (J Z X Y : Word) :
    comps n 8 (cls8 Z X Y) J = [ec4 n J Z X Y true true true, ec4 n J Z X Y true true false, ec4 n J Z X Y true false true,
      ec4 n J Z X Y true false false, ec4 n J Z X Y false true true, ec4 n J Z X Y false true false,
      ec4 n J Z X Y false false true, ec4 n J Z X Y false false false] := by
  simp only [comps, vecF, ec4]
  refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_,
    List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩⟩⟩⟩⟩⟩⟩ <;>
  · apply cnt_congr; intro p _; unfold cls8 clsZX
    cases J p <;> cases Z p <;> cases X p <;> cases Y p <;> rfl

theorem sizes8 {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {Z X Y : Word}
    (hZ : χ Z = true) (hX : χ X = true) (hY : χ Y = true) :
    sizes n 8 (cls8 Z X Y) = cells8 n w (typ n Z X Y) := by
  obtain ⟨_, e1, e2, e3, e4, e5, e6, e7, e8⟩ := venn_code hC hZ hX hY
  have hs : sizes n 8 (cls8 Z X Y) = [ec n Z X Y true true true, ec n Z X Y true true false, ec n Z X Y true false true,
      ec n Z X Y true false false, ec n Z X Y false true true, ec n Z X Y false true false,
      ec n Z X Y false false true, ec n Z X Y false false false] := by
    simp only [sizes, vecF, ec]
    refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_,
      List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    · apply cnt_congr; intro p _; unfold cls8 clsZX
      cases Z p <;> cases X p <;> cases Y p <;> rfl
  rw [hs, e1, e2, e3, e4, e5, e6, e7, e8]; rfl

theorem fold8_comps (n : Nat) (J Z X Y : Word) :
    fold8 (comps n 8 (cls8 Z X Y) J) = comps n 4 (clsZX X Y) J := by
  rw [comps8, comps_XY]
  simp only [fold8, List.getD_cons_zero, List.getD_cons_succ, ec4, ec]
  have t : ∀ x y : Bool, cnt n (fun p => J p && (Z p == true) && (X p == x) && (Y p == y))
      + cnt n (fun p => J p && (Z p == false) && (X p == x) && (Y p == y))
      = cnt n (fun p => (J p == true) && (X p == x) && (Y p == y)) := by
    intro x y
    rw [cnt_lin n (fun p => (J p == true) && (X p == x) && (Y p == y))
      [fun p => J p && (Z p == true) && (X p == x) && (Y p == y), fun p => J p && (Z p == false) && (X p == x) && (Y p == y)]
      (fun p => by simp only [List.map, nsumL]; cases J p <;> cases Z p <;> cases X p <;> cases Y p <;> cases x <;> cases y <;> rfl)]
    simp only [List.map, nsumL]; omega
  rw [t, t, t, t]

theorem zsum4_comps (n : Nat) (J Z X Y : Word) :
    zsum4 (comps n 8 (cls8 Z X Y) J) = fJ n J Z := by
  rw [comps8]
  simp only [zsum4, List.getD_cons_zero, List.getD_cons_succ, ec4, fJ]
  rw [cnt_lin n (fun p => J p && Z p)
    [fun p => J p && (Z p == true) && (X p == true) && (Y p == true), fun p => J p && (Z p == true) && (X p == true) && (Y p == false),
     fun p => J p && (Z p == true) && (X p == false) && (Y p == true), fun p => J p && (Z p == true) && (X p == false) && (Y p == false)]
    (fun p => by simp only [List.map, nsumL]; cases J p <;> cases Z p <;> cases X p <;> cases Y p <;> rfl)]
  simp only [List.map, nsumL]; omega

theorem hole_sum3 {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {Z X Y : Word}
    (hZ : χ Z = true) (hX : χ X = true) (hY : χ Y = true) (M : Nat → Nat → Int) (k h j r q : Nat) :
    ssum n (fun J => if cnt n J = j then om r q (fJ n J Z) * QJ n M k h J X Y else 0) = Psi3 n w M k h j r q (typ n Z X Y) := by
  unfold Psi3
  rw [← sizes8 hC hZ hX hY, ← ssum_wt_comps (fun p _ => cls8_lt Z X Y p)]
  apply ssum_congr; intro J _
  rw [zsum4_comps, fold8_comps, QJ_eq hC hX hY]
  rfl

theorem fJ_le (n : Nat) (J X : Word) : fJ n J X ≤ cnt n J :=
  cnt_mono (fun p _ h => by revert h; cases J p <;> cases X p <;> simp)

theorem S1_ite (n : Nat) (χ : Word → Bool) (P : Prop) [Decidable P] (F : Word → Int) :
    S1 n χ (fun X => if P then F X else 0) = if P then S1 n χ F else 0 := by
  by_cases hP : P
  · simp only [hP, ite_true]
  · simp only [hP, ite_false]; exact S1_zero n χ

/-- **hole block**: `Σ_J (q - W(J)) Σ_{X,Y} Q_J(X,Y) ≥ 0` -/
theorem hole_ok {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ)
    (M : Nat → Nat → Int) (V : List (Nat → Int)) {j : Nat} (hM : ∀ x y, x ≤ j → y ≤ j → M x y = lsumf V (fun r => r x * r y))
    (k h r q : Nat) (hr : j + (w - δ) ≤ 2 * r) (hδ : δ ≤ w)
    (hq : (0 < j - r ∧ j / (j - r) ≤ q) ∨ (0 < w - r ∧ (n - j) / (w - r) ≤ q)) :
    0 ≤ S3 n χ (fun Z X Y => (if (typ n Z X Y).c = 0 then (q:Int) * Psi2 n w M k h j (typ n Z X Y).a else 0)
      - Psi3 n w M k h j r q (typ n Z X Y)) := by
  let W : Word → Int := fun J => S1 n χ (fun Z => om r q (fJ n J Z))
  have p1 : S2 n χ (fun X Y => (q:Int) * Psi2 n w M k h j (hd n X Y))
      = ssum n (fun J => if cnt n J = j then (q:Int) * S2 n χ (QJ n M k h J) else 0) := by
    have e : ∀ J, (if cnt n J = j then (q:Int) * S2 n χ (QJ n M k h J) else 0)
        = S1 n χ (fun X => S1 n χ (fun Y => if cnt n J = j then (q:Int) * QJ n M k h J X Y else 0)) := by
      intro J
      rw [S1_congr (fun X _ => S1_ite n χ _ _), S1_ite]
      unfold S2; rw [← S1_mul]
      congr; funext X; rw [← S1_mul]
    calc S2 n χ (fun X Y => (q:Int) * Psi2 n w M k h j (hd n X Y))
        = S1 n χ (fun X => S1 n χ (fun Y => ssum n (fun J => if cnt n J = j then (q:Int) * QJ n M k h J X Y else 0))) := by
          unfold S2; apply S1_congr; intro X hX; apply S1_congr; intro Y hY
          dsimp only
          rw [← hole_sum2 hC hX hY, ← ssum_mul]; apply ssum_congr; intro J _
          by_cases hJ : cnt n J = j
          · simp only [hJ, ite_true]
          · simp only [hJ, ite_false, Int.mul_zero]
      _ = S1 n χ (fun X => ssum n (fun J => S1 n χ (fun Y => if cnt n J = j then (q:Int) * QJ n M k h J X Y else 0))) :=
          S1_congr (fun X _ => S1_ssum_comm n χ (fun Y J => if cnt n J = j then (q:Int) * QJ n M k h J X Y else 0))
      _ = ssum n (fun J => S1 n χ (fun X => S1 n χ (fun Y => if cnt n J = j then (q:Int) * QJ n M k h J X Y else 0))) :=
          S1_ssum_comm n χ (fun X J => S1 n χ (fun Y => if cnt n J = j then (q:Int) * QJ n M k h J X Y else 0))
      _ = _ := ssum_congr (fun J _ => (e J).symm)
  have p2 : S3 n χ (fun Z X Y => Psi3 n w M k h j r q (typ n Z X Y))
      = ssum n (fun J => if cnt n J = j then W J * S2 n χ (QJ n M k h J) else 0) := by
    have e : ∀ J, (if cnt n J = j then W J * S2 n χ (QJ n M k h J) else 0)
        = S1 n χ (fun Z => S1 n χ (fun X => S1 n χ (fun Y => if cnt n J = j then om r q (fJ n J Z) * QJ n M k h J X Y else 0))) := by
      intro J
      rw [S1_congr (fun Z _ => S1_congr (fun X _ => S1_ite n χ _ _)), S1_congr (fun Z _ => S1_ite n χ _ _), S1_ite]
      congr 1
      simp only [W]; unfold S2
      rw [Int.mul_comm, ← S1_mul]; congr; funext Z
      rw [Int.mul_comm, ← S1_mul]; congr; funext X
      rw [← S1_mul]
    calc S3 n χ (fun Z X Y => Psi3 n w M k h j r q (typ n Z X Y))
        = S1 n χ (fun Z => S1 n χ (fun X => S1 n χ (fun Y =>
            ssum n (fun J => if cnt n J = j then om r q (fJ n J Z) * QJ n M k h J X Y else 0)))) := by
          unfold S3; apply S1_congr; intro Z hZ; apply S1_congr; intro X hX; apply S1_congr; intro Y hY
          dsimp only
          rw [hole_sum3 hC hZ hX hY]
      _ = S1 n χ (fun Z => S1 n χ (fun X => ssum n (fun J => S1 n χ (fun Y =>
            if cnt n J = j then om r q (fJ n J Z) * QJ n M k h J X Y else 0)))) :=
          S1_congr (fun Z _ => S1_congr (fun X _ => S1_ssum_comm n χ (fun Y J => if cnt n J = j then om r q (fJ n J Z) * QJ n M k h J X Y else 0)))
      _ = S1 n χ (fun Z => ssum n (fun J => S1 n χ (fun X => S1 n χ (fun Y =>
            if cnt n J = j then om r q (fJ n J Z) * QJ n M k h J X Y else 0)))) :=
          S1_congr (fun Z _ => S1_ssum_comm n χ (fun X J => S1 n χ (fun Y => if cnt n J = j then om r q (fJ n J Z) * QJ n M k h J X Y else 0)))
      _ = ssum n (fun J => S1 n χ (fun Z => S1 n χ (fun X => S1 n χ (fun Y =>
            if cnt n J = j then om r q (fJ n J Z) * QJ n M k h J X Y else 0)))) :=
          S1_ssum_comm n χ (fun Z J => S1 n χ (fun X => S1 n χ (fun Y => if cnt n J = j then om r q (fJ n J Z) * QJ n M k h J X Y else 0)))
      _ = _ := ssum_congr (fun J _ => (e J).symm)
  rw [S3_sub, S3_pair hC (fun a => (q:Int) * Psi2 n w M k h j a), p1, p2, ← ssum_sub]
  apply ssum_nonneg; intro J hJ
  by_cases hj : cnt n J = j
  · simp only [hj, ite_true]
    rw [← Int.sub_mul]
    apply Int.mul_nonneg
    · have := W_le hC hJ hj r q hr hδ hq
      simp only [W]; unfold fJ; omega
    · unfold S2 QJ
      exact code_psd (w := j) χ (fun X => fJ n J X) (fun X _ => by have := fJ_le n J X; omega) M V hM _ (psd_KK n k h J _)
  · simp only [hj, ite_false]; omega

end TripleSum
