import WeightBound.PartsH
/-!
# WeightBound.Cap

Upper bounds for families of words with prescribed weights on a list of regions (cells) and pairwise
Hamming distance at least `d`.  Positions outside all regions are fixed inside the family.

Two rules:
* deletion of one position of a region (double counting),
* the Plotkin bound for `M` words, using `Σ (c - q)(c - q - 1) ≥ 0`.
-/
namespace TripleSum

def rget : List (Nat × Nat) → Nat → Nat × Nat
  | [], _ => (0, 0)
  | a :: _, 0 => a
  | _ :: l, g+1 => rget l g

def rset : List (Nat × Nat) → Nat → Nat × Nat → List (Nat × Nat)
  | [], _, _ => []
  | _ :: l, 0, v => v :: l
  | a :: l, g+1, v => a :: rset l g v

theorem rset_length : ∀ (A : List (Nat × Nat)) (i : Nat) (v : Nat × Nat), (rset A i v).length = A.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: l, i+1, v => by simp only [rset, List.length_cons]; rw [rset_length l i v]

theorem rget_rset : ∀ (A : List (Nat × Nat)) (i g : Nat) (v : Nat × Nat), i < A.length →
    rget (rset A i v) g = if g = i then v else rget A g
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, 0, _, _ => rfl
  | _ :: _, 0, _+1, _, _ => rfl
  | _ :: _, _+1, 0, _, _ => rfl
  | _ :: l, i+1, g+1, v, h => by
    simp only [rset, rget]; rw [rget_rset l i g v (by simp at h; omega)]
    by_cases e : g = i
    · simp [e]
    · have : g + 1 ≠ i + 1 := by omega
      simp [e, this]

theorem psum_eq_zero' {n : Nat} {f : Nat → Int} (h : ∀ p, p < n → f p = 0) : psum n f = 0 := by
  rw [psum_congr h]; exact psum_zero n

/-- size of a family given by an indicator -/
def fcount (n : Nat) (φ : Word → Bool) : Int := ssum n (fun Y => if φ Y = true then 1 else 0)

structure RegFam (d n : Nat) (A : List (Nat × Nat)) (cls : Nat → Nat) (φ : Word → Bool) : Prop where
  sz : ∀ g, g < A.length → cnt n (fun x => cls x == g) = (rget A g).1
  wt : ∀ Y, Canon n Y → φ Y = true → ∀ g, g < A.length → cnt n (fun x => Y x && (cls x == g)) = (rget A g).2
  agree : ∀ Y Y', Canon n Y → Canon n Y' → φ Y = true → φ Y' = true → ∀ x, x < n → A.length ≤ cls x → Y x = Y' x
  dist : ∀ Y Y', Canon n Y → Canon n Y' → φ Y = true → φ Y' = true → Y ≠ Y' → d ≤ dst n Y Y'

/-- every family on the regions `A` has at most `v` members -/
def CapOK (d : Nat) (A : List (Nat × Nat)) (v : Nat) : Prop :=
  ∀ (n : Nat) (cls : Nat → Nat) (φ : Word → Bool), RegFam d n A cls φ → fcount n φ ≤ v

theorem RegFam.sub {d n : Nat} {A : List (Nat × Nat)} {cls : Nat → Nat} {φ φ' : Word → Bool}
    (hF : RegFam d n A cls φ) (h : ∀ Y, φ' Y = true → φ Y = true) : RegFam d n A cls φ' :=
  ⟨hF.sz, fun Y hc hY => hF.wt Y hc (h Y hY), fun Y Y' hc hc' hY hY' => hF.agree Y Y' hc hc' (h Y hY) (h Y' hY'),
   fun Y Y' hc hc' hY hY' => hF.dist Y Y' hc hc' (h Y hY) (h Y' hY')⟩

theorem fcount_nonneg (n : Nat) (φ : Word → Bool) : 0 ≤ fcount n φ :=
  ssum_nonneg (fun _ _ => by split <;> omega)

theorem fam_member {n : Nat} {φ : Word → Bool} (h : 0 < fcount n φ) : ∃ Y, Canon n Y ∧ φ Y = true := by
  apply Classical.byContradiction; intro hne
  have : fcount n φ = 0 := ssum_eq_zero (fun Y hY => by
    have : φ Y = false := by
      cases e : φ Y
      · rfl
      · exact absurd ⟨Y, hY, e⟩ hne
    simp [this])
  omega

theorem fcount_remove {n : Nat} {φ : Word → Bool} {Y0 : Word} (hY0 : Canon n Y0) (h0 : φ Y0 = true) :
    fcount n (fun Y => φ Y && !(dst n Y Y0 == 0)) = fcount n φ - 1 := by
  unfold fcount
  have hs : ssum n (fun Y => if φ Y = true then 1 else 0)
      = ssum n (fun Y => if dst n Y Y0 = 0 then (if φ Y = true then 1 else 0) else 0)
        + ssum n (fun Y => if (φ Y && !(dst n Y Y0 == 0)) = true then 1 else 0) := by
    rw [← ssum_add]; apply ssum_congr; intro Y _
    by_cases e : dst n Y Y0 = 0 <;> cases φ Y <;> simp [e]
  have e := ssum_delta hY0 (fun Y => if φ Y = true then (1:Int) else 0)
  have e2 : (if φ Y0 = true then (1:Int) else 0) = 1 := by simp [h0]
  rw [e2] at e; rw [hs, e]; dsimp only; omega

theorem sub_exact {n M : Nat} : ∀ (k : Nat) (φ : Word → Bool), fcount n φ = ((M + k : Nat) : Int) →
    ∃ φ' : Word → Bool, (∀ Y, φ' Y = true → φ Y = true) ∧ fcount n φ' = M
  | 0, φ, h => ⟨φ, fun _ h => h, by simpa using h⟩
  | k+1, φ, h => by
    obtain ⟨Y0, hc, h0⟩ := fam_member (n := n) (φ := φ) (by omega)
    have e := fcount_remove hc h0
    obtain ⟨φ', h1, h2⟩ := sub_exact (n := n) (M := M) k (fun Y => φ Y && !(dst n Y Y0 == 0)) (by rw [e, h]; omega)
    exact ⟨φ', fun Y hY => by have := h1 Y hY; simp only [Bool.and_eq_true] at this; exact this.1, h2⟩

/-! ## the deletion rule -/

def delDiv (m a b : Nat) : Nat := if b = 1 then a else m - a

theorem cnt_move {n p : Nat} (hp : p < n) (f : Nat → Bool) :
    cnt n (fun x => f x && x != p) = cnt n f - (if f p then 1 else 0) := by
  have := cnt_rm1 hp f; omega

theorem del_fam {d n : Nat} {A : List (Nat × Nat)} {cls : Nat → Nat} {φ : Word → Bool} {i b m a p : Nat}
    (hF : RegFam d n A cls φ) (hi : i < A.length) (hA : rget A i = (m, a)) (hb : b ≤ 1) (hp : p < n) (hcp : cls p = i) :
    RegFam d n (rset A i (m - 1, a - b)) (fun x => if x = p then A.length else cls x) (fun Y => φ Y && (Y p == (b == 1))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg
    rw [rset_length] at hg
    rw [rget_rset A i g _ hi]
    by_cases e : g = i
    · subst e
      have h1 := hF.sz g hg; rw [hA] at h1
      have : cnt n (fun x => (if x = p then A.length else cls x) == g) = cnt n (fun x => (cls x == g) && x != p) := by
        apply cnt_congr; intro x _
        by_cases ex : x = p
        · subst ex; have : A.length ≠ g := by omega
          simp [this]
        · simp [ex]
      rw [this, cnt_move hp, h1]; simp [hcp]
    · simp only [e, ite_false]
      rw [← hF.sz g hg]; apply cnt_congr; intro x _
      by_cases ex : x = p
      · subst ex; have : A.length ≠ g := by omega
        simp only [ite_true, hcp]
        rw [show (A.length == g) = false from by simp [this], show (i == g) = false from by simp [Ne.symm e]]
      · simp [ex]
  · intro Y hc hY g hg
    simp only [Bool.and_eq_true, beq_iff_eq] at hY
    rw [rset_length] at hg
    rw [rget_rset A i g _ hi]
    by_cases e : g = i
    · subst e
      have h1 := hF.wt Y hc hY.1 g hg; rw [hA] at h1
      have : cnt n (fun x => Y x && ((if x = p then A.length else cls x) == g)) = cnt n (fun x => (Y x && (cls x == g)) && x != p) := by
        apply cnt_congr; intro x _
        by_cases ex : x = p
        · subst ex; have : A.length ≠ g := by omega
          simp [this]
        · simp [ex]
      rw [this, cnt_move hp, h1]
      simp only [hcp, beq_self_eq_true, Bool.and_true, ite_true]
      rw [hY.2]
      have : b = 0 ∨ b = 1 := by omega
      rcases this with h | h <;> subst h <;> simp
    · simp only [e, ite_false]
      rw [← hF.wt Y hc hY.1 g hg]; apply cnt_congr; intro x _
      by_cases ex : x = p
      · subst ex; have : A.length ≠ g := by omega
        simp only [ite_true, hcp]
        rw [show (A.length == g) = false from by simp [this], show (i == g) = false from by simp [Ne.symm e]]
      · simp [ex]
  · intro Y Y' hc hc' hY hY' x hx hL
    simp only [Bool.and_eq_true, beq_iff_eq] at hY hY'
    rw [rset_length] at hL
    by_cases ex : x = p
    · subst ex; rw [hY.2, hY'.2]
    · simp only [ex, ite_false] at hL
      exact hF.agree Y Y' hc hc' hY.1 hY'.1 x hx hL
  · intro Y Y' hc hc' hY hY' hne
    simp only [Bool.and_eq_true] at hY hY'
    exact hF.dist Y Y' hc hc' hY.1 hY'.1 hne

theorem cap_del {d : Nat} {A : List (Nat × Nat)} {i b m a r : Nat} (hi : i < A.length) (hA : rget A i = (m, a))
    (hb : b ≤ 1) (hD : 0 < delDiv m a b) (hr : CapOK d (rset A i (m - 1, a - b)) r) :
    CapOK d A (m * r / delDiv m a b) := by
  intro n cls φ hF
  let L := A.length
  let bb : Bool := b == 1
  have sub : ∀ p, p < n → cls p = i → fcount n (fun Y => φ Y && (Y p == bb)) ≤ r :=
    fun p hp hcp => hr n _ _ (del_fam hF hi hA hb hp hcp)
  -- double counting
  have dc : psum n (fun p => if cls p = i then fcount n (fun Y => φ Y && (Y p == bb)) else 0)
      = fcount n φ * (delDiv m a b : Int) := by
    unfold fcount
    have : ∀ p, (if cls p = i then ssum n (fun Y => if (φ Y && (Y p == bb)) = true then (1:Int) else 0) else 0)
        = ssum n (fun Y => if φ Y = true then (if ((cls p == i) && (Y p == bb)) = true then 1 else 0) else 0) := by
      intro p
      by_cases e : cls p = i
      · simp only [e, ite_true, beq_self_eq_true, Bool.true_and]
        apply ssum_congr; intro Y _; cases φ Y <;> simp
      · simp only [e, ite_false]
        have : (cls p == i) = false := by simp [e]
        simp only [this, Bool.false_and]; simp; exact (ssum_zero n).symm
    rw [psum_congr (fun p _ => this p), ← ssum_psum, Int.mul_comm, ← ssum_mul]
    apply ssum_congr; intro Y hc
    by_cases hY : φ Y = true
    · simp only [hY, ite_true, Int.mul_one]
      rw [psum_cnt]
      have hm := hF.sz i hi; rw [hA] at hm
      have ha := hF.wt Y hc hY i hi; rw [hA] at ha
      have hs := cnt_split n (fun x => cls x == i) Y
      unfold delDiv
      have : b = 0 ∨ b = 1 := by omega
      rcases this with h | h <;> subst h
      · simp only [bb, show ((0:Nat) == 1) = false from rfl, show ((0:Nat) = 1) = False from by simp, ite_false]
        have e1 : cnt n (fun x => (cls x == i) && (Y x == false)) = cnt n (fun x => (cls x == i) && !Y x) :=
          cnt_congr (fun x _ => by cases Y x <;> rfl)
        have e2 : cnt n (fun x => (cls x == i) && Y x) = cnt n (fun x => Y x && (cls x == i)) :=
          cnt_congr (fun x _ => by cases Y x <;> cases (cls x == i) <;> rfl)
        simp only at e1 hs hm ha
        rw [e1]; omega
      · simp only [bb, show ((1:Nat) == 1) = true from rfl, ite_true]
        have e1 : cnt n (fun x => (cls x == i) && (Y x == true)) = cnt n (fun x => Y x && (cls x == i)) :=
          cnt_congr (fun x _ => by cases Y x <;> cases (cls x == i) <;> rfl)
        rw [e1, ha]
    · simp [hY]; exact psum_zero n
  have up : psum n (fun p => if cls p = i then fcount n (fun Y => φ Y && (Y p == bb)) else 0) ≤ (m : Int) * r := by
    have hm : cnt n (fun x => cls x == i) = m := by have := hF.sz i hi; rw [hA] at this; exact this
    have : psum n (fun p => if cls p = i then (r : Int) else 0) = (m : Int) * r := by
      rw [← hm, ← psum_cnt, Int.mul_comm, ← psum_mul]; apply psum_congr; intro p _
      by_cases e : cls p = i <;> simp [e]
    rw [← this]; apply psum_le; intro p hp
    by_cases e : cls p = i
    · simp only [e, ite_true]; exact sub p hp e
    · simp [e]
  rw [dc] at up
  have h0 := fcount_nonneg n φ
  obtain ⟨N, hN⟩ : ∃ N : Nat, fcount n φ = N := ⟨(fcount n φ).toNat, by omega⟩
  rw [hN] at up ⊢
  have : N * delDiv m a b ≤ m * r := by
    have : ((N * delDiv m a b : Nat) : Int) ≤ ((m * r : Nat) : Int) := by simpa [Int.natCast_mul] using up
    omega
  have := (Nat.le_div_iff_mul_le hD).mpr this
  omega

/-! ## the Plotkin rule -/

def plotT (M : Nat) (e : Nat × Nat) : Int :=
  let q : Nat := e.2 * M / e.1
  2 * ((M : Int) * M * e.2 - (2 * q + 1) * M * e.2 + (e.1 : Int) * q * (q + 1))

def plotD (M : Nat) (A : List (Nat × Nat)) : Int := psum A.length (fun g => plotT M (rget A g))

def cpos (n : Nat) (φ : Word → Bool) (p : Nat) : Int := ssum n (fun Y => if (φ Y && Y p) = true then 1 else 0)

theorem ssum_prod (n : Nat) (f g : Word → Int) :
    ssum n (fun Y => ssum n (fun Y' => f Y * g Y')) = ssum n f * ssum n g := by
  rw [ssum_congr (fun Y _ => ssum_mul n (f Y) g), Int.mul_comm, ← ssum_mul]
  apply ssum_congr; intro Y _; rw [Int.mul_comm]

theorem cpos_compl (n : Nat) (φ : Word → Bool) (p : Nat) :
    ssum n (fun Y => if (φ Y && !Y p) = true then 1 else 0) = fcount n φ - cpos n φ p := by
  unfold fcount cpos; rw [← ssum_sub]; apply ssum_congr; intro Y _
  cases φ Y <;> cases Y p <;> simp

theorem pair_lower {d n : Nat} {A : List (Nat × Nat)} {cls : Nat → Nat} {φ : Word → Bool} (hF : RegFam d n A cls φ) :
    (d : Int) * (fcount n φ * (fcount n φ - 1))
      ≤ ssum n (fun Y => ssum n (fun Y' => if (φ Y && φ Y') = true then (dst n Y Y' : Int) else 0)) := by
  have e : (d : Int) * (fcount n φ * (fcount n φ - 1))
      = ssum n (fun Y => if φ Y = true then (d : Int) * (fcount n φ - 1) else 0) := by
    have : (d : Int) * (fcount n φ * (fcount n φ - 1)) = ((d : Int) * (fcount n φ - 1)) * fcount n φ := by grind
    rw [this]; unfold fcount; rw [← ssum_mul]; apply ssum_congr; intro Y _
    split <;> simp
  rw [e]; apply ssum_le; intro Y hY
  by_cases hφ : φ Y = true
  · simp only [hφ, ite_true, Bool.true_and]
    rw [← fcount_remove hY hφ]; unfold fcount; rw [← ssum_mul]; apply ssum_le; intro Y' hY'
    by_cases hφ' : φ Y' = true
    · by_cases e0 : dst n Y' Y = 0
      · simp [hφ', e0]
      · have hne : Y ≠ Y' := fun h => by subst h; exact e0 (dst_self n Y)
        have := hF.dist Y Y' hY hY' hφ hφ' hne
        simp [hφ', e0]; omega
    · simp [hφ']
  · simp only [hφ, ite_false, Bool.false_and]; simp; exact Int.le_of_eq (ssum_zero n).symm

theorem pair_expand (n : Nat) (φ : Word → Bool) :
    ssum n (fun Y => ssum n (fun Y' => if (φ Y && φ Y') = true then (dst n Y Y' : Int) else 0))
      = psum n (fun p => 2 * (cpos n φ p * (fcount n φ - cpos n φ p))) := by
  have h1 : ∀ Y Y', (if (φ Y && φ Y') = true then (dst n Y Y' : Int) else 0)
      = psum n (fun p => (if (φ Y && Y p) = true then 1 else 0) * (if (φ Y' && !Y' p) = true then 1 else 0)
          + (if (φ Y && !Y p) = true then 1 else 0) * (if (φ Y' && Y' p) = true then 1 else 0)) := by
    intro Y Y'; unfold dst; rw [← psum_cnt]
    by_cases h : (φ Y && φ Y') = true
    · simp only [h, ite_true]; simp only [Bool.and_eq_true] at h
      apply psum_congr; intro p _; rw [h.1, h.2]; cases Y p <;> cases Y' p <;> simp
    · simp only [h, ite_false]
      have : φ Y = false ∨ φ Y' = false := by cases a : φ Y <;> cases b : φ Y' <;> simp_all
      refine (psum_eq_zero' ?_).symm; intro p _
      rcases this with h0 | h0 <;> rw [h0] <;> simp
  rw [ssum_congr (fun Y _ => ssum_congr (fun Y' _ => h1 Y Y'))]
  rw [ssum_congr (fun Y _ => ssum_psum n n _), ssum_psum]
  apply psum_congr; intro p _
  rw [ssum_congr (fun Y _ => ssum_add n _ _), ssum_add, ssum_prod, ssum_prod, cpos_compl]
  unfold cpos; grind

theorem psum_ind_lt (L c : Nat) (x : Int) : psum L (fun g => if c = g then x else 0) = if c < L then x else 0 := by
  induction L with
  | zero => simp [psum]
  | succ L ih =>
    simp only [psum]; rw [ih]
    by_cases h1 : c < L
    · have : c ≠ L := by omega
      have : c < L + 1 := by omega
      simp [h1, *]
    · by_cases h2 : c = L
      · subst h2; simp
      · have : ¬ c < L + 1 := by omega
        simp [h1, h2, this]

theorem psum_regroup (n L : Nat) (cls : Nat → Nat) (f : Nat → Int) :
    psum n f = psum L (fun g => psum n (fun p => if cls p = g then f p else 0)) + psum n (fun p => if L ≤ cls p then f p else 0) := by
  rw [psum_comm, ← psum_add]; apply psum_congr; intro p _
  rw [psum_ind_lt]
  by_cases h : cls p < L
  · have : ¬ L ≤ cls p := by omega
    simp [h, this]
  · have : L ≤ cls p := by omega
    simp [h, this]

theorem cpos_agree {d n : Nat} {A : List (Nat × Nat)} {cls : Nat → Nat} {φ : Word → Bool} (hF : RegFam d n A cls φ)
    {p : Nat} (hp : p < n) (hL : A.length ≤ cls p) : cpos n φ p * (fcount n φ - cpos n φ p) = 0 := by
  by_cases hex : ∃ Y0, Canon n Y0 ∧ φ Y0 = true ∧ Y0 p = true
  · obtain ⟨Y0, hc0, h0, hp0⟩ := hex
    have : cpos n φ p = fcount n φ := by
      unfold cpos fcount; apply ssum_congr; intro Y hc
      by_cases hY : φ Y = true
      · have := hF.agree Y Y0 hc hc0 hY h0 p hp hL
        simp [hY, this, hp0]
      · simp [hY]
    rw [this]; simp
  · have : cpos n φ p = 0 := by
      unfold cpos; apply ssum_eq_zero; intro Y hc
      by_cases hY : φ Y = true
      · have : Y p = false := by
          cases e : Y p
          · rfl
          · exact absurd ⟨Y, hc, hY, e⟩ hex
        simp [hY, this]
      · simp [hY]
    rw [this]; simp

theorem region_bound {d n : Nat} {A : List (Nat × Nat)} {cls : Nat → Nat} {φ : Word → Bool} (hF : RegFam d n A cls φ)
    (M : Nat) (hM : fcount n φ = M) (g : Nat) (hg : g < A.length) :
    psum n (fun p => if cls p = g then 2 * (cpos n φ p * (fcount n φ - cpos n φ p)) else 0) ≤ plotT M (rget A g) := by
  have hsz : cnt n (fun x => cls x == g) = (rget A g).1 := hF.sz g hg
  have hsum : psum n (fun p => if cls p = g then cpos n φ p else 0) = (M : Int) * (rget A g).2 := by
    unfold cpos
    have : ∀ p, (if cls p = g then ssum n (fun Y => if (φ Y && Y p) = true then (1:Int) else 0) else 0)
        = ssum n (fun Y => if φ Y = true then (if (Y p && (cls p == g)) = true then 1 else 0) else 0) := by
      intro p
      by_cases e : cls p = g
      · simp only [e, ite_true, beq_self_eq_true, Bool.and_true]
        apply ssum_congr; intro Y _; cases φ Y <;> simp
      · simp only [e, ite_false]
        have : (cls p == g) = false := by simp [e]
        simp only [this, Bool.and_false]; simp; exact (ssum_zero n).symm
    rw [psum_congr (fun p _ => this p), ← ssum_psum, ← hM, Int.mul_comm]
    unfold fcount; rw [← ssum_mul]
    apply ssum_congr; intro Y hc
    by_cases hY : φ Y = true
    · simp only [hY, ite_true, Int.mul_one]
      rw [psum_cnt, hF.wt Y hc hY g hg]
    · simp [hY]; exact psum_zero n
  have hone : psum n (fun p => if cls p = g then (1:Int) else 0) = ((rget A g).1 : Int) := by
    rw [← hsz, ← psum_cnt]; apply psum_congr; intro p _
    by_cases e : cls p = g <;> simp [e]
  have sq : ∀ x : Int, 0 ≤ x * (x - 1) := by
    intro x
    rcases Int.lt_or_le x 1 with h | h
    · have : x * (x - 1) = (-x) * (1 - x) := by grind
      rw [this]; exact Int.mul_nonneg (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  let q : Int := (((rget A g).2 * M / (rget A g).1 : Nat) : Int)
  have hpt : ∀ p, (if cls p = g then 2 * (cpos n φ p * (fcount n φ - cpos n φ p)) else 0)
      = (2 * (M : Int) - 2 * (2 * q + 1)) * (if cls p = g then cpos n φ p else 0)
        + (2 * q * (q + 1)) * (if cls p = g then (1:Int) else 0)
        - 2 * (if cls p = g then (cpos n φ p - q) * (cpos n φ p - q - 1) else 0) := by
    intro p
    by_cases e : cls p = g
    · simp only [e, ite_true]; rw [hM]; grind
    · simp only [e, ite_false]; simp
  rw [psum_congr (fun p _ => hpt p), psum_sub, psum_add, psum_mul, psum_mul, psum_mul, hsum, hone]
  have hnn : 0 ≤ psum n (fun p => if cls p = g then (cpos n φ p - q) * (cpos n φ p - q - 1) else 0) :=
    psum_nonneg (fun p _ => by split; exact sq _; exact Int.le_refl 0)
  have key : (2 * (M : Int) - 2 * (2 * q + 1)) * ((M : Int) * (rget A g).2) + 2 * q * (q + 1) * ((rget A g).1 : Int)
      = plotT M (rget A g) := by
    unfold plotT; simp only [q]; push_cast; grind
  rw [← key]; omega

theorem plotkin_exact {d n : Nat} {A : List (Nat × Nat)} {cls : Nat → Nat} {φ : Word → Bool} (hF : RegFam d n A cls φ)
    (M : Nat) (hM : fcount n φ = M) : (d : Int) * (M * (M - 1)) ≤ plotD M A := by
  have h1 := pair_lower hF
  rw [pair_expand, psum_regroup n A.length cls, hM] at h1
  have h2 : psum n (fun p => if A.length ≤ cls p then 2 * (cpos n φ p * (M - cpos n φ p)) else 0) = 0 := by
    apply psum_eq_zero'; intro p hp
    by_cases h : A.length ≤ cls p
    · have := cpos_agree hF hp h; rw [hM] at this; simp [h, this]
    · simp [h]
  rw [h2, Int.add_zero] at h1
  have h3 : psum A.length (fun g => psum n (fun p => if cls p = g then 2 * (cpos n φ p * (M - cpos n φ p)) else 0))
      ≤ plotD M A := by
    unfold plotD; apply psum_le; intro g hg
    have := region_bound hF M hM g hg; rw [hM] at this; exact this
  omega

theorem cap_plot {d : Nat} {A : List (Nat × Nat)} {M : Nat} (hM : 1 ≤ M) (h : plotD M A < (d : Int) * (M * (M - 1))) :
    CapOK d A (M - 1) := by
  intro n cls φ hF
  apply Classical.byContradiction; intro hlt
  have h0 := fcount_nonneg n φ
  obtain ⟨N, hN⟩ : ∃ N : Nat, fcount n φ = N := ⟨(fcount n φ).toNat, by omega⟩
  obtain ⟨φ', hsub, hcnt⟩ := sub_exact (n := n) (M := M) (N - M) φ (by rw [hN]; omega)
  have := plotkin_exact (hF.sub hsub) M hcnt
  omega

theorem cap_mono {d : Nat} {A : List (Nat × Nat)} {v v' : Nat} (h : CapOK d A v) (hv : v ≤ v') : CapOK d A v' :=
  fun n cls φ hF => by have := h n cls φ hF; omega

end TripleSum
