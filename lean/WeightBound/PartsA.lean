import WeightBound.Finish
/-!
# WeightBound.PartsA

Generic semantic lemmas, the base SDP blocks (`base0_ok`, `base1_ok`) and the LP rows (`lp_ok`).
-/
namespace TripleSum

/-! ## pair terms -/

theorem S3_pair {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (F : Nat → Int) :
    S3 n χ (fun Z X Y => if (typ n Z X Y).c = 0 then F (typ n Z X Y).a else 0) = S2 n χ (fun Z X => F (hd n Z X)) := by
  unfold S3 S2; apply S1_congr; intro Z _; apply S1_congr; intro X hX
  exact S1_delta hC hX (fun _ => F (hd n Z X))

theorem S3_aterm (n : Nat) (χ : Word → Bool) (F : Nat → Int) :
    S3 n χ (fun Z X _ => F (hd n Z X)) = card n χ * S2 n χ (fun Z X => F (hd n Z X)) := by
  unfold S3 S2 card
  rw [← S1_mul]; apply S1_congr; intro Z _; rw [← S1_mul]; apply S1_congr; intro X _
  rw [Int.mul_comm, ← S1_mul]; simp

/-! ## counts of compositions -/

theorem nsum_addAt : ∀ (zs : List Nat) (r : Nat), r < zs.length → nsum (addAt r zs) = nsum zs + 1
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | z :: zs, 0, _ => by simp [addAt, nsum]; omega
  | z :: zs, r+1, h => by simp only [addAt, nsum]; rw [nsum_addAt zs r (by simp at h; omega)]; omega

theorem nsum_vecF_zero (m : Nat) : nsum (vecF m (fun _ => 0)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [vecF, nsum]; rw [ih]

theorem nsum_comps {n m : Nat} {cls : Nat → Nat} (hcls : ∀ p, p < n → cls p < m) (J : Word) :
    nsum (comps n m cls J) = cnt n J := by
  induction n with
  | zero => simp only [comps, cnt_zero]; exact nsum_vecF_zero m
  | succ n ih =>
    rw [cnt_succ, ← ih (fun p hp => hcls p (by omega))]
    cases hJ : J n
    · have : comps (n+1) m cls J = comps n m cls J := by
        unfold comps; apply vecF_congr; intro r _; rw [cnt_succ, hJ]; simp
      rw [this]; rfl
    · have : comps (n+1) m cls J = addAt (cls n) (comps n m cls J) := by
        unfold comps; apply vecF_addAt (hcls n (by omega)); intro r
        rw [cnt_succ, hJ]; by_cases e : r = cls n
        · subst e; simp
        · have : (cls n == r) = false := by simp; omega
          simp [this, e]
      rw [this, nsum_addAt _ _ (by unfold comps; rw [vecF_length]; exact hcls n (by omega))]; rfl

/-- summing a function of the cell counts over all words of weight `j` -/
theorem ssum_wt_comps {n m : Nat} {cls : Nat → Nat} (hcls : ∀ p, p < n → cls p < m) (j : Nat) (G : List Nat → Int) :
    ssum n (fun J => if cnt n J = j then G (comps n m cls J) else 0) = compSum (sizes n m cls) j G := by
  rw [← boxSum_eq_compSum, ← ssum_comps hcls]
  apply ssum_congr; intro J _
  rw [nsum_comps hcls]

theorem S1_ssum_comm (n : Nat) (χ : Word → Bool) (F : Word → Word → Int) :
    S1 n χ (fun Y => ssum n (fun Z => F Y Z)) = ssum n (fun Z => S1 n χ (fun Y => F Y Z)) := by
  unfold S1
  have : ∀ Y, (if χ Y = true then ssum n (fun Z => F Y Z) else 0) = ssum n (fun Z => if χ Y = true then F Y Z else 0) := by
    intro Y; by_cases hY : χ Y = true
    · simp [hY]
    · simp [hY]; exact (ssum_zero n).symm
  rw [ssum_congr (fun Y _ => this Y), ssum_comm]

/-! ## Gram matrices give positive forms -/

theorem code_psd {n w : Nat} (χ : Word → Bool) (g : Word → Nat) (hg : ∀ X, χ X = true → g X ≤ w)
    (M : Nat → Nat → Int) (V : List (Nat → Int)) (hM : ∀ x y, x ≤ w → y ≤ w → M x y = lsumf V (fun r => r x * r y))
    (K : Word → Word → Int) (hK : PSDk n K) :
    0 ≤ S1 n χ (fun X => S1 n χ (fun Y => M (g X) (g Y) * K X Y)) := by
  have h := psd_lsum n V (fun r X => if χ X = true then r (g X) else 0) K hK
  have e : S1 n χ (fun X => S1 n χ (fun Y => M (g X) (g Y) * K X Y))
      = ssum n (fun X => ssum n (fun Y => lsumf V (fun r => (if χ X = true then r (g X) else 0)
          * (if χ Y = true then r (g Y) else 0)) * K X Y)) := by
    unfold S1; apply ssum_congr; intro X _
    by_cases hX : χ X = true
    · simp only [hX, ite_true]; apply ssum_congr; intro Y _
      by_cases hY : χ Y = true
      · simp only [hY, ite_true]; rw [hM _ _ (hg X hX) (hg Y hY)]
      · simp only [hY, Bool.false_eq_true, ite_false, Int.mul_zero, lsumf_zero, Int.zero_mul]
    · simp only [hX, Bool.false_eq_true, ite_false, Int.zero_mul, lsumf_zero, ssum_zero]
  rw [e]; exact h

/-! ## the base kernel in terms of Venn counts -/

/-- `gE` on the eight cells `(111,110,101,100,011,010,001,000)` of `(Z,X,Y)` -/
def gE (M : Nat → Nat → Int) (k h : Nat) (e111 e110 e101 e100 e011 e010 e001 e000 : Nat) : Int :=
  M (e101 + e100) (e110 + e100) * Hz k e100 e101 e110 e111 * Hz h e000 e001 e010 e011

theorem core_id (n : Nat) (Z X Y : Word) (M : Nat → Nat → Int) (k h : Nat) :
    M (hd n Z X) (hd n Z Y) * (Kp n k Z X Y * (Kp n h (fun p => !Z p) X Y * 1))
      = gE M k h (ec n Z X Y true true true) (ec n Z X Y true true false) (ec n Z X Y true false true) (ec n Z X Y true false false)
          (ec n Z X Y false true true) (ec n Z X Y false true false) (ec n Z X Y false false true) (ec n Z X Y false false false) := by
  obtain ⟨_, _, _, _, v5, v6, _, _⟩ := venn_rel n Z X Y
  rw [Kp_eq, Kp_eq, ← v5, ← v6]
  unfold gE cA cB cC cZ ec
  have q : ∀ (f g : Nat → Bool), (∀ p, f p = g p) → cnt n f = cnt n g := fun f g h => cnt_congr (fun p _ => h p)
  rw [q (fun x => Z x && (!X x && !Y x)) (fun p => (Z p == true) && (X p == false) && (Y p == false)) (fun p => by cases Z p <;> cases X p <;> cases Y p <;> rfl),
    q (fun x => Z x && (!X x && Y x)) (fun p => (Z p == true) && (X p == false) && (Y p == true)) (fun p => by cases Z p <;> cases X p <;> cases Y p <;> rfl),
    q (fun x => Z x && (X x && !Y x)) (fun p => (Z p == true) && (X p == true) && (Y p == false)) (fun p => by cases Z p <;> cases X p <;> cases Y p <;> rfl),
    q (fun x => Z x && (X x && Y x)) (fun p => (Z p == true) && (X p == true) && (Y p == true)) (fun p => by cases Z p <;> cases X p <;> cases Y p <;> rfl),
    q (fun x => !Z x && (!X x && !Y x)) (fun p => (Z p == false) && (X p == false) && (Y p == false)) (fun p => by cases Z p <;> cases X p <;> cases Y p <;> rfl),
    q (fun x => !Z x && (!X x && Y x)) (fun p => (Z p == false) && (X p == false) && (Y p == true)) (fun p => by cases Z p <;> cases X p <;> cases Y p <;> rfl),
    q (fun x => !Z x && (X x && !Y x)) (fun p => (Z p == false) && (X p == true) && (Y p == false)) (fun p => by cases Z p <;> cases X p <;> cases Y p <;> rfl),
    q (fun x => !Z x && (X x && Y x)) (fun p => (Z p == false) && (X p == true) && (Y p == true)) (fun p => by cases Z p <;> cases X p <;> cases Y p <;> rfl)]
  rw [Int.mul_one, Int.mul_assoc]

/-- per-word positivity of the base form -/
theorem base_word_psd {n w : Nat} (χ : Word → Bool) (hw : ∀ X, χ X = true → cnt n X = w)
    (M : Nat → Nat → Int) (V : List (Nat → Int)) (hM : ∀ x y, x ≤ w → y ≤ w → M x y = lsumf V (fun r => r x * r y))
    (k h : Nat) (Z : Word) (hZ : cnt n Z = w) :
    0 ≤ S1 n χ (fun X => S1 n χ (fun Y => M (hd n Z X) (hd n Z Y) * (Kp n k Z X Y * (Kp n h (fun p => !Z p) X Y * 1)))) :=
  code_psd (w := w) χ (fun X => hd n Z X) (fun X _ => by have := hd_le n Z X; omega) M V hM _ (psd_KK n k h Z _)

/-- type function of the base blocks -/
def gB (n w : Nat) (M : Nat → Nat → Int) (k h : Nat) (τ : T4) : Int :=
  gE M k h τ.t (w - τ.a - τ.t) (w - τ.b - τ.t) (τ.a + τ.b + τ.t - w) (w - τ.c - τ.t) (τ.a + τ.c + τ.t - w)
    (τ.b + τ.c + τ.t - w) (n - τ.a - τ.b - τ.c - τ.t)

theorem gB_typ {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {Z X Y : Word}
    (hZ : χ Z = true) (hX : χ X = true) (hY : χ Y = true) (M : Nat → Nat → Int) (k h : Nat) :
    gB n w M k h (typ n Z X Y) = M (hd n Z X) (hd n Z Y) * (Kp n k Z X Y * (Kp n h (fun p => !Z p) X Y * 1)) := by
  rw [core_id]
  obtain ⟨_, e1, e2, e3, e4, e5, e6, e7, e8⟩ := venn_code hC hZ hX hY
  unfold gB; rw [e1, e2, e3, e4, e5, e6, e7, e8]

theorem base0_ok {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ)
    (M : Nat → Nat → Int) (V : List (Nat → Int)) (hM : ∀ x y, x ≤ w → y ≤ w → M x y = lsumf V (fun r => r x * r y))
    (k h : Nat) : 0 ≤ S3 n χ (fun Z X Y => gB n w M k h (typ n Z X Y)) := by
  unfold S3; apply S1_nonneg; intro Z hZ
  rw [S1_congr (fun X hX => S1_congr (fun Y hY => gB_typ hC hZ hX hY M k h))]
  exact base_word_psd χ hC.weight M V hM k h Z (hC.weight Z hZ)

/-! ## prime base blocks: the sum over all words of weight `w` -/

def gZ (M : Nat → Nat → Int) (k h : Nat) (P z : List Nat) : Int :=
  gE M k h (z.getD 0 0) (z.getD 1 0) (z.getD 2 0) (z.getD 3 0)
    (P.getD 0 0 - z.getD 0 0) (P.getD 1 0 - z.getD 1 0) (P.getD 2 0 - z.getD 2 0) (P.getD 3 0 - z.getD 3 0)

/-- `G(i)`: the sum over all weight-`w` words `Z` for a fixed pair at half distance `i` -/
def Gw (n w : Nat) (M : Nat → Nat → Int) (k h i : Nat) : Int :=
  compSum (cellsZX n w i) w (fun z => gZ M k h (cellsZX n w i) z)

theorem comps_XY (n : Nat) (Z X Y : Word) :
    comps n 4 (clsZX X Y) Z = [ec n Z X Y true true true, ec n Z X Y true true false, ec n Z X Y true false true, ec n Z X Y true false false] := by
  simp only [comps, vecF, ec]
  congr 1
  · apply cnt_congr; intro p _; unfold clsZX; cases Z p <;> cases X p <;> cases Y p <;> rfl
  congr 1
  · apply cnt_congr; intro p _; unfold clsZX; cases Z p <;> cases X p <;> cases Y p <;> rfl
  congr 1
  · apply cnt_congr; intro p _; unfold clsZX; cases Z p <;> cases X p <;> cases Y p <;> rfl
  congr 1
  · apply cnt_congr; intro p _; unfold clsZX; cases Z p <;> cases X p <;> cases Y p <;> rfl

theorem sizes_XY_cells (n : Nat) (X Y : Word) :
    sizes n 4 (clsZX X Y) = [cnt n (fun p => X p && Y p), cnt n (fun p => X p && !Y p), cnt n (fun p => !X p && Y p), cnt n (fun p => !X p && !Y p)] := by
  simp only [sizes, vecF]
  congr 1
  · apply cnt_congr; intro p _; unfold clsZX; cases X p <;> cases Y p <;> rfl
  congr 1
  · apply cnt_congr; intro p _; unfold clsZX; cases X p <;> cases Y p <;> rfl
  congr 1
  · apply cnt_congr; intro p _; unfold clsZX; cases X p <;> cases Y p <;> rfl
  congr 1
  · apply cnt_congr; intro p _; unfold clsZX; cases X p <;> cases Y p <;> rfl

/-- the second four Venn cells are the cell sizes minus the first four -/
theorem ec_compl (n : Nat) (Z X Y : Word) (x y : Bool) :
    ec n Z X Y false x y = cnt n (fun p => (X p == x) && (Y p == y)) - ec n Z X Y true x y := by
  have := cnt_split n (fun p => (X p == x) && (Y p == y)) Z
  unfold ec
  have e1 : cnt n (fun p => (X p == x) && (Y p == y) && Z p) = cnt n (fun p => (Z p == true) && (X p == x) && (Y p == y)) :=
    cnt_congr (fun p _ => by cases Z p <;> cases X p <;> cases Y p <;> cases x <;> cases y <;> rfl)
  have e2 : cnt n (fun p => (X p == x) && (Y p == y) && !Z p) = cnt n (fun p => (Z p == false) && (X p == x) && (Y p == y)) :=
    cnt_congr (fun p _ => by cases Z p <;> cases X p <;> cases Y p <;> cases x <;> cases y <;> rfl)
  omega

theorem base1_sum {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {X Y : Word} (hX : χ X = true) (hY : χ Y = true)
    (M : Nat → Nat → Int) (k h : Nat) :
    ssum n (fun Z => if cnt n Z = w then M (hd n Z X) (hd n Z Y) * (Kp n k Z X Y * (Kp n h (fun p => !Z p) X Y * 1)) else 0)
      = Gw n w M k h (hd n X Y) := by
  have hs : sizes n 4 (clsZX X Y) = cellsZX n w (hd n X Y) := sizes_ZX hC hX hY
  unfold Gw; rw [← hs, ← ssum_wt_comps (fun p _ => clsZX_lt X Y p)]
  apply ssum_congr; intro Z _
  rw [core_id, comps_XY, hs]
  congr 1
  rw [← hs, sizes_XY_cells]
  simp only [gZ, List.getD_cons_zero, List.getD_cons_succ]
  rw [ec_compl n Z X Y true true, ec_compl n Z X Y true false, ec_compl n Z X Y false true, ec_compl n Z X Y false false]
  have q : ∀ (f g : Nat → Bool), (∀ p, f p = g p) → cnt n f = cnt n g := fun f g h => cnt_congr (fun p _ => h p)
  rw [q (fun p => (X p == true) && (Y p == true)) (fun p => X p && Y p) (fun p => by cases X p <;> cases Y p <;> rfl),
    q (fun p => (X p == true) && (Y p == false)) (fun p => X p && !Y p) (fun p => by cases X p <;> cases Y p <;> rfl),
    q (fun p => (X p == false) && (Y p == true)) (fun p => !X p && Y p) (fun p => by cases X p <;> cases Y p <;> rfl),
    q (fun p => (X p == false) && (Y p == false)) (fun p => !X p && !Y p) (fun p => by cases X p <;> cases Y p <;> rfl)]

/-- prime base block: all words of weight `w` minus the code words -/
theorem base1_ok {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ)
    (M : Nat → Nat → Int) (V : List (Nat → Int)) (hM : ∀ x y, x ≤ w → y ≤ w → M x y = lsumf V (fun r => r x * r y))
    (k h : Nat) :
    0 ≤ S3 n χ (fun Z X Y => (if (typ n Z X Y).c = 0 then Gw n w M k h (typ n Z X Y).a else 0) - gB n w M k h (typ n Z X Y)) := by
  rw [S3_sub, S3_pair hC]
  let f : Word → Int := fun Z => S1 n χ (fun X => S1 n χ (fun Y => M (hd n Z X) (hd n Z Y) * (Kp n k Z X Y * (Kp n h (fun p => !Z p) X Y * 1))))
  have h1 : S2 n χ (fun Z X => Gw n w M k h (hd n Z X)) = ssum n (fun Z => if cnt n Z = w then f Z else 0) := by
    unfold S2
    have : ∀ X, χ X = true → S1 n χ (fun Y => Gw n w M k h (hd n X Y))
        = ssum n (fun Z => if cnt n Z = w then S1 n χ (fun Y => M (hd n Z X) (hd n Z Y) * (Kp n k Z X Y * (Kp n h (fun p => !Z p) X Y * 1))) else 0) := by
      intro X hX
      rw [S1_congr (fun Y hY => (base1_sum hC hX hY M k h).symm), S1_ssum_comm]
      apply ssum_congr; intro Z _
      by_cases hZ : cnt n Z = w
      · simp only [hZ, ite_true]
      · simp only [hZ, ite_false]; exact S1_zero n χ
    rw [S1_congr this, S1_ssum_comm]
    apply ssum_congr; intro Z _
    by_cases hZ : cnt n Z = w
    · simp only [hZ, ite_true, f]
    · simp only [hZ, ite_false]; exact S1_zero n χ
  have h2 : S3 n χ (fun Z X Y => gB n w M k h (typ n Z X Y)) = S1 n χ f := by
    unfold S3; apply S1_congr; intro Z hZ
    exact S1_congr (fun X hX => S1_congr (fun Y hY => gB_typ hC hZ hX hY M k h))
  rw [h1, h2]
  have : ssum n (fun Z => if cnt n Z = w then f Z else 0) - S1 n χ f
      = ssum n (fun Z => if cnt n Z = w ∧ χ Z = false then f Z else 0) := by
    unfold S1; rw [← ssum_sub]; apply ssum_congr; intro Z _
    by_cases hZ : χ Z = true
    · have := hC.weight Z hZ; simp [hZ, this]
    · have hZ' : χ Z = false := by cases h : χ Z <;> simp_all
      by_cases hw : cnt n Z = w <;> simp [hZ', hw]
  rw [this]; apply ssum_nonneg; intro Z _
  by_cases hZ : cnt n Z = w ∧ χ Z = false
  · simp only [hZ, and_self, ite_true]; exact base_word_psd χ hC.weight M V hM k h Z hZ.1
  · simp only [hZ, ite_false]; omega

end TripleSum
