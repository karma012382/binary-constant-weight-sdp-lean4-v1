import WeightBound.Basic
/-!
# WeightBound.SSum

Sums over all subsets of the first `n` positions, the delta lemma, and the
counting theorem `ssum_comps`: summing a function of the cell counts of `J`
over all `J` gives a box sum with binomial weights.
-/

namespace TripleSum

/-- add position `p` to `J` -/
def upd (J : Word) (p : Nat) : Word := fun x => if x = p then true else J x

/-- sum over all subsets `J` of `{0, …, n-1}` (as indicators that are `false` from `n` on) -/
def ssum : Nat → (Word → Int) → Int
  | 0, F => F (fun _ => false)
  | n+1, F => ssum n F + ssum n (fun J => F (upd J n))

/-- `J` vanishes from position `n` on -/
def Canon (n : Nat) (J : Word) : Prop := ∀ p, n ≤ p → J p = false

theorem canon_false (n : Nat) : Canon n (fun _ => false) := fun _ _ => rfl
theorem canon_succ {n : Nat} {J : Word} (h : Canon n J) : Canon (n+1) J := fun p hp => h p (by omega)
theorem canon_upd {n : Nat} {J : Word} (h : Canon n J) : Canon (n+1) (upd J n) := by
  intro p hp
  have : p ≠ n := by omega
  simp only [upd, this, ite_false]; exact h p (by omega)
theorem canon_at {n : Nat} {J : Word} (h : Canon n J) : J n = false := h n (Nat.le_refl _)

theorem upd_lt {J : Word} {n p : Nat} (h : p < n) : upd J n p = J p := by
  have : p ≠ n := by omega
  simp [upd, this]
theorem upd_at (J : Word) (n : Nat) : upd J n n = true := by simp [upd]

theorem ssum_congr {n : Nat} {F G : Word → Int} (h : ∀ J, Canon n J → F J = G J) : ssum n F = ssum n G := by
  induction n generalizing F G with
  | zero => exact h _ (canon_false 0)
  | succ n ih =>
    simp only [ssum]
    rw [ih (fun J hJ => h J (canon_succ hJ)), ih (G := fun J => G (upd J n)) (fun J hJ => h _ (canon_upd hJ))]

theorem ssum_add (n : Nat) (F G : Word → Int) : ssum n (fun J => F J + G J) = ssum n F + ssum n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih => simp only [ssum]; rw [ih, ih]; omega

theorem ssum_mul (n : Nat) (c : Int) (F : Word → Int) : ssum n (fun J => c * F J) = c * ssum n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih => simp only [ssum]; rw [ih, ih, Int.mul_add]

theorem ssum_zero (n : Nat) : ssum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ssum]; rw [ih]; rfl

theorem ssum_eq_zero {n : Nat} {F : Word → Int} (h : ∀ J, Canon n J → F J = 0) : ssum n F = 0 :=
  (ssum_congr h).trans (ssum_zero n)

theorem ssum_neg (n : Nat) (F : Word → Int) : ssum n (fun J => - F J) = - ssum n F := by
  have := ssum_mul n (-1) F
  simp only [Int.neg_one_mul] at this; exact this

theorem ssum_sub (n : Nat) (F G : Word → Int) : ssum n (fun J => F J - G J) = ssum n F - ssum n G := by
  have h := ssum_add n F (fun J => - G J)
  rw [ssum_neg] at h
  simp only [Int.sub_eq_add_neg]; exact h

theorem ssum_nonneg {n : Nat} {F : Word → Int} (h : ∀ J, Canon n J → 0 ≤ F J) : 0 ≤ ssum n F := by
  induction n generalizing F with
  | zero => exact h _ (canon_false 0)
  | succ n ih =>
    simp only [ssum]
    have := ih (fun J hJ => h J (canon_succ hJ))
    have := ih (F := fun J => F (upd J n)) (fun J hJ => h _ (canon_upd hJ))
    omega

theorem ssum_le {n : Nat} {F G : Word → Int} (h : ∀ J, Canon n J → F J ≤ G J) : ssum n F ≤ ssum n G := by
  have := ssum_nonneg (n := n) (F := fun J => G J - F J) (fun J hJ => by have := h J hJ; omega)
  rw [ssum_sub] at this; omega

theorem ssum_comm (n m : Nat) (F : Word → Word → Int) :
    ssum n (fun A => ssum m (fun B => F A B)) = ssum m (fun B => ssum n (fun A => F A B)) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [ssum]
    rw [ih, ih (F := fun A B => F (upd A n) B), ← ssum_add]

theorem ssum_psum (n m : Nat) (F : Word → Nat → Int) :
    ssum n (fun J => psum m (fun p => F J p)) = psum m (fun p => ssum n (fun J => F J p)) := by
  induction m generalizing F with
  | zero => simp only [psum]; exact ssum_zero n
  | succ m ih => simp only [psum]; rw [ssum_add, ih]

theorem ssum_lsumf {α : Type} (n : Nat) (l : List α) (F : Word → α → Int) :
    ssum n (fun J => lsumf l (fun x => F J x)) = lsumf l (fun x => ssum n (fun J => F J x)) := by
  induction l with
  | nil => simp only [lsumf_nil]; exact ssum_zero n
  | cons a l ih => simp only [lsumf_cons]; rw [ssum_add, ih]

theorem ssum_isum (n s : Nat) (F : Word → Nat → Int) :
    ssum n (fun J => isum s (fun z => F J z)) = isum s (fun z => ssum n (fun J => F J z)) := by
  induction s generalizing F with
  | zero => rfl
  | succ s ih => simp only [isum]; rw [ssum_add, ih]

/-- Hamming distance on the first `n` positions -/
def dst (n : Nat) (A B : Word) : Nat := cnt n (fun p => A p != B p)

theorem dst_self (n : Nat) (A : Word) : dst n A A = 0 := by
  unfold dst; rw [cnt_congr (g := fun _ => false) (fun p _ => by simp)]; exact cnt_false n

theorem dst_comm (n : Nat) (A B : Word) : dst n A B = dst n B A := by
  unfold dst; apply cnt_congr; intro p _; cases A p <;> cases B p <;> rfl

theorem eq_of_dst_zero {n : Nat} {A B : Word} (hA : Canon n A) (hB : Canon n B) (h : dst n A B = 0) : A = B := by
  funext p
  by_cases hp : p < n
  · have := cnt_eq_zero h p hp
    cases ha : A p <;> cases hb : B p <;> simp_all
  · rw [hA p (by omega), hB p (by omega)]

theorem dst_pos_of_ne {n : Nat} {A B : Word} (hA : Canon n A) (hB : Canon n B) (h : A ≠ B) : 0 < dst n A B := by
  rcases Nat.eq_zero_or_pos (dst n A B) with h0 | h0
  · exact absurd (eq_of_dst_zero hA hB h0) h
  · exact h0

/-- the delta lemma: summing an indicator of `J = X` picks `F X` -/
theorem ssum_delta {n : Nat} {X : Word} (hX : Canon n X) (F : Word → Int) :
    ssum n (fun J => if dst n J X = 0 then F J else 0) = F X := by
  induction n generalizing X F with
  | zero =>
    have : X = fun _ => false := funext (fun p => hX p (Nat.zero_le _))
    subst this; simp [ssum, dst, cnt]
  | succ n ih =>
    simp only [ssum]
    cases hXn : X n
    · -- X n = false
      have hX' : Canon n X := by
        intro p hp; by_cases e : p = n
        · subst e; exact hXn
        · exact hX p (by omega)
      have h1 : ssum n (fun J => if dst (n+1) J X = 0 then F J else 0) = ssum n (fun J => if dst n J X = 0 then F J else 0) := by
        apply ssum_congr; intro J hJ
        have : dst (n+1) J X = dst n J X := by
          unfold dst; rw [cnt_succ, canon_at hJ, hXn]; simp
        rw [this]
      have h2 : ssum n (fun J => if dst (n+1) (upd J n) X = 0 then F (upd J n) else 0) = 0 := by
        apply ssum_eq_zero; intro J _
        have : dst (n+1) (upd J n) X ≠ 0 := by
          unfold dst; rw [cnt_succ, upd_at, hXn]; simp
        simp [this]
      rw [h1, h2, ih hX']; omega
    · -- X n = true
      let X' : Word := fun p => if p = n then false else X p
      have hX' : Canon n X' := by
        intro p hp; by_cases e : p = n
        · simp [X', e]
        · simp only [X', e, ite_false]; exact hX p (by omega)
      have h1 : ssum n (fun J => if dst (n+1) J X = 0 then F J else 0) = 0 := by
        apply ssum_eq_zero; intro J hJ
        have : dst (n+1) J X ≠ 0 := by
          unfold dst; rw [cnt_succ, canon_at hJ, hXn]; simp
        simp [this]
      have h2 : ssum n (fun J => if dst (n+1) (upd J n) X = 0 then F (upd J n) else 0)
          = ssum n (fun J => if dst n J X' = 0 then F (upd J n) else 0) := by
        apply ssum_congr; intro J _
        have : dst (n+1) (upd J n) X = dst n J X' := by
          unfold dst; rw [cnt_succ, upd_at, hXn]; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, Nat.add_zero]
          apply cnt_congr; intro p hp
          have : p ≠ n := by omega
          simp [upd, X', this]
        rw [this]
      have hup : upd X' n = X := by
        funext p; by_cases e : p = n
        · subst e; simp [upd, hXn]
        · simp [upd, X', e]
      rw [h1, h2, ih hX' (fun J => F (upd J n)), hup]; omega

/-- vector `[f 0, …, f (m-1)]` -/
def vecF : Nat → (Nat → Nat) → List Nat
  | 0, _ => []
  | m+1, f => f 0 :: vecF m (fun r => f (r+1))

theorem vecF_length (m : Nat) (f : Nat → Nat) : (vecF m f).length = m := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => simp [vecF, ih]

theorem vecF_congr {m : Nat} {f g : Nat → Nat} (h : ∀ r, r < m → f r = g r) : vecF m f = vecF m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih => simp only [vecF]; rw [h 0 (by omega), ih (fun r hr => h (r+1) (by omega))]

/-- increment entry `r` -/
def addAt : Nat → List Nat → List Nat
  | _, [] => []
  | 0, z :: zs => (z+1) :: zs
  | r+1, z :: zs => z :: addAt r zs

theorem vecF_addAt {m k : Nat} (hk : k < m) {f g : Nat → Nat} (h : ∀ r, g r = f r + (if r = k then 1 else 0)) :
    vecF m g = addAt k (vecF m f) := by
  induction m generalizing f g k with
  | zero => omega
  | succ m ih =>
    simp only [vecF]
    cases k with
    | zero =>
      simp only [addAt]
      rw [h 0]; simp only [ite_true]
      congr 1; apply vecF_congr; intro r _; rw [h (r+1)]; simp
    | succ k =>
      simp only [addAt]
      rw [h 0]; simp only [show (0:Nat) ≠ k+1 from by omega, ite_false, Nat.add_zero]
      congr 1; apply ih (by omega); intro r; rw [h (r+1)]; simp

/-- box sum with binomial weights -/
def boxSum : List Nat → (List Nat → Int) → Int
  | [], G => G []
  | s :: ss, G => isum s (fun z => (binom s z : Int) * boxSum ss (fun zs => G (z :: zs)))

theorem boxSum_congr {ss : List Nat} {F G : List Nat → Int} (h : ∀ zs, F zs = G zs) : boxSum ss F = boxSum ss G := by
  have : F = G := funext h
  rw [this]

theorem boxSum_add (ss : List Nat) (F G : List Nat → Int) : boxSum ss (fun zs => F zs + G zs) = boxSum ss F + boxSum ss G := by
  induction ss generalizing F G with
  | nil => rfl
  | cons s ss ih =>
    simp only [boxSum]; rw [← isum_add]; apply isum_congr; intro z _; rw [ih, Int.mul_add]

theorem boxSum_mul (ss : List Nat) (c : Int) (F : List Nat → Int) : boxSum ss (fun zs => c * F zs) = c * boxSum ss F := by
  induction ss generalizing F with
  | nil => rfl
  | cons s ss ih =>
    simp only [boxSum]; rw [← isum_mul]; apply isum_congr; intro z _
    rw [ih]; simp only [← Int.mul_assoc, Int.mul_comm c]

theorem boxSum_zero (ss : List Nat) : boxSum ss (fun _ => 0) = 0 := by
  have := boxSum_mul ss 0 (fun _ => 0); simp at this; exact this

theorem boxSum_addAt : ∀ (ss : List Nat) (r : Nat), r < ss.length → ∀ (G : List Nat → Int),
    boxSum (addAt r ss) G = boxSum ss G + boxSum ss (fun zs => G (addAt r zs))
  | [], r, h, _ => absurd h (Nat.not_lt_zero _)
  | s :: ss, 0, _, G => by
    simp only [addAt, boxSum]
    rw [isum_pascal]
  | s :: ss, r+1, h, G => by
    simp only [addAt, boxSum]
    rw [← isum_add]; apply isum_congr; intro z _
    rw [boxSum_addAt ss r (by simp at h; omega), Int.mul_add]

theorem boxSum_zeros (m : Nat) (G : List Nat → Int) : boxSum (vecF m (fun _ => 0)) G = G (vecF m (fun _ => 0)) := by
  induction m generalizing G with
  | zero => rfl
  | succ m ih => simp only [vecF, boxSum, isum, binom_zero_right]; rw [ih]; simp

/-- cell counts of `J` for the cells `cls p = r`, `r < m` -/
def comps (n m : Nat) (cls : Nat → Nat) (J : Word) : List Nat :=
  vecF m (fun r => cnt n (fun p => J p && (cls p == r)))

/-- cell sizes -/
def sizes (n m : Nat) (cls : Nat → Nat) : List Nat :=
  vecF m (fun r => cnt n (fun p => cls p == r))

/-- **Counting theorem.** -/
theorem ssum_comps {n m : Nat} {cls : Nat → Nat} (hcls : ∀ p, p < n → cls p < m) (G : List Nat → Int) :
    ssum n (fun J => G (comps n m cls J)) = boxSum (sizes n m cls) G := by
  induction n generalizing G with
  | zero =>
    simp only [ssum, comps, sizes, cnt_zero]; rw [boxSum_zeros]
  | succ n ih =>
    simp only [ssum]
    have hc := hcls n (by omega)
    have e1 : ssum n (fun J => G (comps (n+1) m cls J)) = ssum n (fun J => G (comps n m cls J)) := by
      apply ssum_congr; intro J hJ
      congr 1; unfold comps; apply vecF_congr; intro r _; rw [cnt_succ, canon_at hJ]; simp
    have e2 : ssum n (fun J => G (comps (n+1) m cls (upd J n)))
        = ssum n (fun J => G (addAt (cls n) (comps n m cls J))) := by
      apply ssum_congr; intro J _
      congr 1; unfold comps; apply vecF_addAt hc; intro r
      rw [cnt_succ, upd_at]
      congr 1
      · apply cnt_congr; intro p hp; rw [upd_lt hp]
      · by_cases e : r = cls n
        · subst e; simp
        · have : (cls n == r) = false := by simp; omega
          simp [this, e]
    have e3 : sizes (n+1) m cls = addAt (cls n) (sizes n m cls) := by
      unfold sizes; apply vecF_addAt hc; intro r; rw [cnt_succ]
      by_cases e : r = cls n
      · subst e; simp
      · have : (cls n == r) = false := by simp; omega
        simp [this, e]
    rw [e1, e2, ih (fun p hp => hcls p (by omega)), ih (fun p hp => hcls p (by omega)) (fun zs => G (addAt (cls n) zs)),
      e3, boxSum_addAt _ _ (by unfold sizes; rw [vecF_length]; exact hc)]

/-- product of binomials -/
def prodB : List Nat → List Nat → Nat
  | [], [] => 1
  | s :: ss, z :: zs => binom s z * prodB ss zs
  | _, _ => 0

theorem isum_ind (s z0 : Nat) (f : Nat → Int) :
    isum s (fun z => if z = z0 then f z else 0) = if z0 ≤ s then f z0 else 0 := by
  induction s with
  | zero => by_cases h : z0 = 0 <;> simp [isum, h]; omega
  | succ s ih =>
    simp only [isum]; rw [ih]
    by_cases h1 : z0 ≤ s
    · have : s + 1 ≠ z0 := by omega
      simp [h1, this, show z0 ≤ s + 1 from by omega]
    · by_cases h2 : z0 = s + 1
      · subst h2; simp [h1]
      · have : ¬ z0 ≤ s+1 := by omega
        simp [h1, this, Ne.symm h2]

theorem boxSum_ind : ∀ (ss zs : List Nat), zs.length = ss.length → ∀ (c : Int),
    boxSum ss (fun ys => if ys = zs then c else 0) = (prodB ss zs : Int) * c
  | [], [], _, c => by simp [boxSum, prodB]
  | s :: ss, z :: zs, h, c => by
    simp only [boxSum, prodB]
    have h' : zs.length = ss.length := by simp at h; exact h
    have : ∀ y, (binom s y : Int) * boxSum ss (fun ys => if y :: ys = z :: zs then c else 0)
        = if y = z then (binom s y : Int) * ((prodB ss zs : Int) * c) else 0 := by
      intro y
      by_cases e : y = z
      · subst e; simp only [List.cons.injEq, true_and, ite_true]; rw [boxSum_ind ss zs h' c]
      · have : (fun ys => if y :: ys = z :: zs then c else 0) = fun _ => 0 := by
          funext ys; simp [e]
        rw [this, boxSum_zero]; simp [e]
    rw [isum_congr (fun y _ => this y), isum_ind]
    by_cases hz : z ≤ s
    · simp [hz]; push_cast; rw [Int.mul_assoc]
    · simp [hz, binom_eq_zero_of_lt (by omega : s < z)]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

theorem boxSum_append (A B : List Nat) (G : List Nat → Int) :
    boxSum (A ++ B) G = boxSum A (fun a => boxSum B (fun b => G (a ++ b))) := by
  induction A generalizing G with
  | nil => rfl
  | cons s A ih => simp only [List.cons_append, boxSum]; apply isum_congr; intro z _; rw [ih]

/-- sum of a list of naturals -/
def nsum : List Nat → Nat
  | [] => 0
  | a :: l => a + nsum l

/-- box sum restricted to total `j` -/
def compSum : List Nat → Nat → (List Nat → Int) → Int
  | [], j, G => if j = 0 then G [] else 0
  | s :: ss, j, G => isum (min s j) (fun z => (binom s z : Int) * compSum ss (j - z) (fun zs => G (z :: zs)))

theorem isum_trunc {s k : Nat} {f : Nat → Int} (h : ∀ z, k < z → f z = 0) : isum s f = isum (min s k) f := by
  induction s with
  | zero => rw [Nat.zero_min]
  | succ s ih =>
    by_cases hs : s + 1 ≤ k
    · rw [Nat.min_eq_left hs]
    · have e1 : min (s+1) k = k := Nat.min_eq_right (by omega)
      have e2 : min s k = k := Nat.min_eq_right (by omega)
      rw [e1]; rw [e2] at ih
      simp only [isum]; rw [ih, h (s+1) (by omega)]; omega

theorem boxSum_eq_compSum : ∀ (ss : List Nat) (j : Nat) (G : List Nat → Int),
    boxSum ss (fun zs => if nsum zs = j then G zs else 0) = compSum ss j G
  | [], j, G => by simp [boxSum, compSum, nsum]; by_cases h : 0 = j <;> by_cases h' : j = 0 <;> simp_all
  | s :: ss, j, G => by
    simp only [boxSum, compSum]
    rw [isum_trunc (k := j)]
    · apply isum_congr; intro z hz
      congr 1
      rw [← boxSum_eq_compSum ss (j - z)]
      apply boxSum_congr; intro zs
      have : (nsum (z :: zs) = j) ↔ (nsum zs = j - z) := by
        simp only [nsum]; constructor <;> intro h <;> omega
      simp only [this]
    · intro z hz
      have : (fun zs => if nsum (z :: zs) = j then G (z :: zs) else 0) = fun _ => 0 := by
        funext zs; simp only [nsum]; have : z + nsum zs ≠ j := by omega
        simp [this]
      simp only [this, boxSum_zero, Int.mul_zero]

theorem boxSum_isum (ss : List Nat) (L : Nat) (F : List Nat → Nat → Int) :
    boxSum ss (fun zs => isum L (fun l => F zs l)) = isum L (fun l => boxSum ss (fun zs => F zs l)) := by
  induction L generalizing F with
  | zero => rfl
  | succ L ih => simp only [isum]; rw [boxSum_add, ih]

/-- splitting a box sum by the value of a statistic `g` bounded by `L` -/
theorem boxSum_split (ss : List Nat) (L : Nat) (g : List Nat → Nat) (hg : ∀ zs, g zs ≤ L) (G : List Nat → Int) :
    boxSum ss G = isum L (fun l => boxSum ss (fun zs => if g zs = l then G zs else 0)) := by
  have : ∀ zs, G zs = isum L (fun l => if g zs = l then G zs else 0) := by
    intro zs
    rw [isum_congr (g := fun l => if l = g zs then G zs else 0) (fun l _ => by
      by_cases e : g zs = l
      · simp [e]
      · simp [e, Ne.symm e]), isum_ind]
    simp [hg zs]
  rw [boxSum_congr this, boxSum_isum]

end TripleSum
