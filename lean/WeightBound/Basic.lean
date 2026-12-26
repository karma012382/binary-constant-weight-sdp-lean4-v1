/-!
# WeightBound.Basic

Counting positions, binomial coefficients and finite index sums.
Written for Lean 4.37.1 without Mathlib.
-/
namespace TripleSum

/-- A word: a set of positions, given by its indicator. Only positions `< n` are used. -/
abbrev Word := Nat → Bool

/-- `cnt n f` = number of positions `p < n` with `f p`. -/
def cnt : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, f => cnt n f + (if f n then 1 else 0)

theorem cnt_zero (f : Nat → Bool) : cnt 0 f = 0 := rfl
theorem cnt_succ (n : Nat) (f : Nat → Bool) : cnt (n+1) f = cnt n f + (if f n then 1 else 0) := rfl

theorem cnt_congr {n : Nat} {f g : Nat → Bool} (h : ∀ p, p < n → f p = g p) : cnt n f = cnt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cnt_succ, cnt_succ, ih (fun p hp => h p (by omega)), h n (by omega)]

theorem cnt_split (n : Nat) (f g : Nat → Bool) :
    cnt n f = cnt n (fun p => f p && g p) + cnt n (fun p => f p && !g p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cnt_succ, cnt_succ, cnt_succ, ih]
    cases f n <;> cases g n <;> simp <;> omega

theorem cnt_le (n : Nat) (f : Nat → Bool) : cnt n f ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [cnt_succ]; split <;> omega

theorem cnt_mono {n : Nat} {f g : Nat → Bool} (h : ∀ p, p < n → f p = true → g p = true) :
    cnt n f ≤ cnt n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [cnt_succ, cnt_succ]
    have := ih (fun p hp => h p (by omega))
    cases hf : f n <;> cases hg : g n <;> simp
    · omega
    · omega
    · have := h n (by omega) hf; rw [hg] at this; cases this
    · omega

theorem cnt_false (n : Nat) : cnt n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cnt_succ, ih]; rfl

theorem cnt_eq_zero {n : Nat} {f : Nat → Bool} (h : cnt n f = 0) : ∀ p, p < n → f p = false := by
  induction n with
  | zero => intro p hp; omega
  | succ n ih =>
    rw [cnt_succ] at h
    intro p hp
    by_cases hpn : p = n
    · subst hpn; cases hfp : f p
      · rfl
      · rw [hfp] at h; simp at h
    · exact ih (by split at h <;> omega) p (by omega)

theorem cnt_pos {n : Nat} {f : Nat → Bool} (h : 0 < cnt n f) : ∃ p, p < n ∧ f p = true := by
  induction n with
  | zero => simp [cnt] at h
  | succ n ih =>
    rw [cnt_succ] at h
    cases hf : f n
    · rw [hf] at h; simp at h
      obtain ⟨p, hp, hfp⟩ := ih h
      exact ⟨p, by omega, hfp⟩
    · exact ⟨n, by omega, hf⟩

theorem cnt_add_disj (n : Nat) (f g : Nat → Bool) (h : ∀ p, p < n → (f p && g p) = false) :
    cnt n (fun p => f p || g p) = cnt n f + cnt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cnt_succ, cnt_succ, cnt_succ, ih (fun p hp => h p (by omega))]
    have := h n (by omega)
    cases hf : f n <;> cases hg : g n <;> simp_all <;> omega

/-- binomial coefficient by Pascal's rule -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n k + binom n (k+1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by cases n <;> rfl
theorem binom_zero_succ (k : Nat) : binom 0 (k+1) = 0 := rfl
theorem binom_succ_succ (n k : Nat) : binom (n+1) (k+1) = binom n k + binom n (k+1) := rfl

theorem binom_eq_zero_of_lt : ∀ {n k : Nat}, n < k → binom n k = 0
  | 0, k+1, _ => rfl
  | n+1, k+1, h => by
    rw [binom_succ_succ, binom_eq_zero_of_lt (by omega), binom_eq_zero_of_lt (by omega)]
  | _, 0, h => absurd h (Nat.not_lt_zero _)

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n+1 => by rw [binom_succ_succ, binom_self n, binom_eq_zero_of_lt (by omega)]

theorem binom_one : ∀ n : Nat, binom n 1 = n
  | 0 => rfl
  | n+1 => by rw [binom_succ_succ, binom_zero_right, binom_one n]; omega

/-- `isum s f = f 0 + ... + f s` -/
def isum : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | s+1, f => isum s f + f (s+1)

theorem isum_congr {s : Nat} {f g : Nat → Int} (h : ∀ z, z ≤ s → f z = g z) : isum s f = isum s g := by
  induction s with
  | zero => exact h 0 (Nat.le_refl _)
  | succ s ih => simp only [isum]; rw [ih (fun z hz => h z (by omega)), h (s+1) (Nat.le_refl _)]

theorem isum_add (s : Nat) (f g : Nat → Int) : isum s (fun z => f z + g z) = isum s f + isum s g := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [isum]; rw [ih]; omega

theorem isum_mul (s : Nat) (c : Int) (f : Nat → Int) : isum s (fun z => c * f z) = c * isum s f := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [isum]; rw [ih, Int.mul_add]

theorem isum_zero (s : Nat) : isum s (fun _ => 0) = 0 := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [isum]; rw [ih]; rfl

theorem isum_nonneg {s : Nat} {f : Nat → Int} (h : ∀ z, z ≤ s → 0 ≤ f z) : 0 ≤ isum s f := by
  induction s with
  | zero => exact h 0 (Nat.le_refl _)
  | succ s ih => simp only [isum]; have := ih (fun z hz => h z (by omega)); have := h (s+1) (Nat.le_refl _); omega

/-- shift: `isum (s+1) f = f 0 + isum s (f ∘ succ)` -/
theorem isum_shift (s : Nat) (f : Nat → Int) : isum (s+1) f = f 0 + isum s (fun z => f (z+1)) := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [isum] at *; rw [ih]; omega

/-- Pascal's rule for weighted sums -/
theorem isum_pascal (s : Nat) (f : Nat → Int) :
    isum (s+1) (fun z => (binom (s+1) z : Int) * f z)
      = isum s (fun z => (binom s z : Int) * f z) + isum s (fun z => (binom s z : Int) * f (z+1)) := by
  rw [isum_shift]
  have h1 : isum s (fun z => (binom (s+1) (z+1) : Int) * f (z+1))
      = isum s (fun z => (binom s z : Int) * f (z+1)) + isum s (fun z => (binom s (z+1) : Int) * f (z+1)) := by
    rw [← isum_add]; apply isum_congr; intro z _
    rw [binom_succ_succ]; push_cast; rw [Int.add_mul]
  rw [h1]
  have h2 : isum s (fun z => (binom s z : Int) * f z)
      = (binom s 0 : Int) * f 0 + isum s (fun z => (binom s (z+1) : Int) * f (z+1)) - (binom s (s+1) : Int) * f (s+1) := by
    have := isum_shift s (fun z => (binom s z : Int) * f z)
    simp only [isum] at this
    omega
  rw [h2, binom_eq_zero_of_lt (by omega : s < s+1), binom_zero_right, binom_zero_right]
  simp; omega

/-- finite list sum of integers -/
def lsum : List Int → Int
  | [] => 0
  | a :: l => a + lsum l

theorem lsum_append (l1 l2 : List Int) : lsum (l1 ++ l2) = lsum l1 + lsum l2 := by
  induction l1 with
  | nil => simp [lsum]
  | cons a l ih => simp only [List.cons_append, lsum, ih]; omega

/-- sum of `f x` over a list -/
def lsumf {α : Type} (l : List α) (f : α → Int) : Int := lsum (l.map f)

theorem lsumf_nil {α : Type} (f : α → Int) : lsumf ([] : List α) f = 0 := rfl
theorem lsumf_cons {α : Type} (a : α) (l : List α) (f : α → Int) : lsumf (a :: l) f = f a + lsumf l f := rfl

theorem lsumf_congr {α : Type} {l : List α} {f g : α → Int} (h : ∀ x, x ∈ l → f x = g x) : lsumf l f = lsumf l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [lsumf_cons, lsumf_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem lsumf_add {α : Type} (l : List α) (f g : α → Int) : lsumf l (fun x => f x + g x) = lsumf l f + lsumf l g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [lsumf_cons, lsumf_cons, lsumf_cons, ih]; omega

theorem lsumf_mul {α : Type} (l : List α) (c : Int) (f : α → Int) : lsumf l (fun x => c * f x) = c * lsumf l f := by
  induction l with
  | nil => simp [lsumf, lsum]
  | cons a l ih => rw [lsumf_cons, lsumf_cons, ih, Int.mul_add]

theorem lsumf_zero {α : Type} (l : List α) : lsumf l (fun _ => (0:Int)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [lsumf_cons, ih]; rfl

theorem lsumf_nonneg {α : Type} {l : List α} {f : α → Int} (h : ∀ x, x ∈ l → 0 ≤ f x) : 0 ≤ lsumf l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a l ih =>
    rw [lsumf_cons]
    have := h a (List.mem_cons_self ..); have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)); omega

theorem lsumf_le {α : Type} {l : List α} {f g : α → Int} (h : ∀ x, x ∈ l → f x ≤ g x) : lsumf l f ≤ lsumf l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a l ih =>
    rw [lsumf_cons, lsumf_cons]
    have := h a (List.mem_cons_self ..); have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)); omega

theorem lsumf_append {α : Type} (l1 l2 : List α) (f : α → Int) : lsumf (l1 ++ l2) f = lsumf l1 f + lsumf l2 f := by
  simp only [lsumf, List.map_append, lsum_append]

theorem lsumf_comm {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    lsumf l1 (fun a => lsumf l2 (fun b => f a b)) = lsumf l2 (fun b => lsumf l1 (fun a => f a b)) := by
  induction l1 with
  | nil => simp only [lsumf_nil]; exact (lsumf_zero l2).symm
  | cons a l ih =>
    rw [lsumf_cons, ih, ← lsumf_add]; apply lsumf_congr; intro b _; rw [lsumf_cons]

theorem lsumf_eq_zero {α : Type} {l : List α} {f : α → Int} (h : ∀ x, x ∈ l → f x = 0) : lsumf l f = 0 :=
  (lsumf_congr (g := fun _ => (0:Int)) h).trans (lsumf_zero l)

/-- a sum over a nodup list of an indicator picks the matching entry -/
theorem lsumf_ind {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup) {x : α} (hx : x ∈ l) (f : α → Int) :
    lsumf l (fun y => if x = y then f y else 0) = f x := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [lsumf_cons]
    have hnd := List.nodup_cons.mp hl
    by_cases hxa : x = a
    · subst hxa
      simp only [ite_true]
      have : lsumf l (fun y => if x = y then f y else 0) = 0 := by
        apply lsumf_eq_zero; intro y hy
        have : x ≠ y := fun e => hnd.1 (e ▸ hy)
        simp [this]
      omega
    · have hxl : x ∈ l := by
        cases hx with
        | head => exact absurd rfl hxa
        | tail _ h => exact h
      simp only [hxa, ite_false]; rw [ih hnd.2 hxl]; omega

theorem lsumf_ind0 {α : Type} [DecidableEq α] {l : List α} {x : α} (hx : x ∉ l) (f : α → Int) :
    lsumf l (fun y => if x = y then f y else 0) = 0 := by
  apply lsumf_eq_zero; intro y hy
  have : x ≠ y := fun e => hx (e ▸ hy)
  simp [this]

/-- sum over `p < n` -/
def psum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => psum n f + f n

theorem psum_congr {n : Nat} {f g : Nat → Int} (h : ∀ p, p < n → f p = g p) : psum n f = psum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [psum]; rw [ih (fun p hp => h p (by omega)), h n (by omega)]

theorem psum_add (n : Nat) (f g : Nat → Int) : psum n (fun p => f p + g p) = psum n f + psum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [psum]; rw [ih]; omega

theorem psum_mul (n : Nat) (c : Int) (f : Nat → Int) : psum n (fun p => c * f p) = c * psum n f := by
  induction n with
  | zero => simp [psum]
  | succ n ih => simp only [psum]; rw [ih, Int.mul_add]

theorem psum_zero (n : Nat) : psum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [psum]; rw [ih]; rfl

theorem psum_nonneg {n : Nat} {f : Nat → Int} (h : ∀ p, p < n → 0 ≤ f p) : 0 ≤ psum n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih => simp only [psum]; have := ih (fun p hp => h p (by omega)); have := h n (by omega); omega

theorem psum_le {n : Nat} {f g : Nat → Int} (h : ∀ p, p < n → f p ≤ g p) : psum n f ≤ psum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih => simp only [psum]; have := ih (fun p hp => h p (by omega)); have := h n (by omega); omega

theorem psum_cnt (n : Nat) (f : Nat → Bool) : psum n (fun p => if f p then 1 else 0) = (cnt n f : Int) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [psum, cnt_succ]; rw [ih]; split <;> simp

theorem psum_comm (n m : Nat) (f : Nat → Nat → Int) :
    psum n (fun p => psum m (fun q => f p q)) = psum m (fun q => psum n (fun p => f p q)) := by
  induction n with
  | zero => simp only [psum]; exact (psum_zero m).symm
  | succ n ih => simp only [psum]; rw [ih, ← psum_add]

end TripleSum
