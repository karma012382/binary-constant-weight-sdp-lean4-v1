import WeightBound.Sound
/-!
# WeightBound.Bound

The public statement.  A word of length `n` is a list of `n` bits; its weight is the number of ones and
the distance of two words is the number of positions where they differ.  A code is a list of distinct
words of length `n` and weight `w`, pairwise at distance at least `d`.

`UpperBound n d w u` : every such code has at most `u` words.  It follows from the absence of a code of
size exactly `T = u + 1` in the predicate form used by the certificate.
-/
namespace WeightBound

def ones : List Bool → Nat
  | [] => 0
  | b :: l => (if b then 1 else 0) + ones l

def dist : List Bool → List Bool → Nat
  | a :: l, b :: m => (if a = b then 0 else 1) + dist l m
  | _, _ => 0

structure IsCode (n d w : Nat) (C : List (List Bool)) : Prop where
  nodup : C.Nodup
  len : ∀ x ∈ C, x.length = n
  wt : ∀ x ∈ C, ones x = w
  dist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ dist x y

/-- `A(n, d, w) ≤ u` -/
def UpperBound (n d w u : Nat) : Prop := ∀ C : List (List Bool), IsCode n d w C → C.length ≤ u

open TripleSum
open Classical

def toW (x : List Bool) : Word := fun p => x.getD p false

theorem cnt_shift (f : Nat → Bool) : ∀ m, cnt (m+1) f = (if f 0 then 1 else 0) + cnt m (fun p => f (p+1))
  | 0 => by simp [cnt]
  | m+1 => by
    rw [cnt_succ, cnt_shift f m, cnt_succ]; omega

theorem toW_canon : ∀ (x : List Bool), Canon x.length (toW x)
  | [], _, _ => rfl
  | b :: l, p, hp => by
    cases p with
    | zero => simp at hp
    | succ p => exact toW_canon l p (by simp at hp; omega)

theorem cnt_cons (b : Bool) (l : List Bool) :
    cnt (l.length + 1) (toW (b :: l)) = (if b then 1 else 0) + cnt l.length (toW l) := by
  rw [cnt_shift]; rfl

theorem cnt_toW : ∀ (x : List Bool), cnt x.length (toW x) = ones x
  | [] => rfl
  | b :: l => by
    show cnt (l.length + 1) (toW (b :: l)) = _
    rw [cnt_cons, cnt_toW l]; rfl

theorem dst_cons (a b : Bool) (l m : List Bool) :
    cnt (l.length + 1) (fun p => toW (a :: l) p != toW (b :: m) p)
      = (if (a != b) = true then 1 else 0) + cnt l.length (fun p => toW l p != toW m p) := by
  rw [cnt_shift]; rfl

theorem dst_toW : ∀ (x y : List Bool), x.length = y.length → dst x.length (toW x) (toW y) = dist x y
  | [], [], _ => rfl
  | a :: l, b :: m, h => by
    have h' : l.length = m.length := by simpa using h
    show cnt (l.length + 1) (fun p => toW (a :: l) p != toW (b :: m) p) = _
    rw [dst_cons]
    have ih := dst_toW l m h'
    unfold dst at ih
    rw [ih]
    simp only [dist]
    cases a <;> cases b <;> rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem toW_inj : ∀ (x y : List Bool), x.length = y.length → toW x = toW y → x = y
  | [], [], _, _ => rfl
  | a :: l, b :: m, h, e => by
    have h' : l.length = m.length := by simpa using h
    have e0 : a = b := congrFun e 0
    have e1 : toW l = toW m := funext (fun p => congrFun e (p + 1))
    rw [e0, toW_inj l m h' e1]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

/-- the predicate of a list code -/
noncomputable def chi (C : List (List Bool)) : Word → Bool := fun X => decide (∃ x ∈ C, X = toW x)

theorem chi_true {C : List (List Bool)} {X : Word} : chi C X = true ↔ ∃ x ∈ C, X = toW x := by
  unfold chi; simp

theorem ssum_one {n : Nat} {X : Word} (hX : Canon n X) :
    ssum n (fun J => if J = X then (1 : Int) else 0) = 1 := by
  rw [ssum_congr (G := fun J => if dst n J X = 0 then (1 : Int) else 0)]
  · exact ssum_delta hX (fun _ => 1)
  · intro J hJ
    by_cases e : J = X
    · subst e; simp [dst_self]
    · have : dst n J X ≠ 0 := fun h0 => e (eq_of_dst_zero hJ hX h0)
      simp [e, this]

theorem card_list {n : Nat} : ∀ (L : List (List Bool)), L.Nodup → (∀ x ∈ L, x.length = n) →
    ssum n (fun X => if chi L X = true then (1 : Int) else 0) = L.length
  | [], _, _ => by
    have h0 : ∀ J, Canon n J → (if chi [] J = true then (1 : Int) else 0) = 0 := by
      intro J _; simp [chi_true]
    rw [ssum_eq_zero h0]; rfl
  | a :: L, hnd, hl => by
    have hnd' := List.nodup_cons.mp hnd
    have hla : a.length = n := hl a (by simp)
    have hL : ∀ x ∈ L, x.length = n := fun x hx => hl x (by simp [hx])
    have split : ∀ X, (if chi (a :: L) X = true then (1 : Int) else 0)
        = (if X = toW a then 1 else 0) + (if chi L X = true then 1 else 0) := by
      intro X
      by_cases h1 : X = toW a
      · have h2 : ¬ chi L X = true := by
          rw [chi_true]; rintro ⟨x, hx, e⟩
          have := toW_inj x a (by rw [hL x hx, hla]) (e.symm.trans h1)
          subst this; exact hnd'.1 hx
        have h3 : chi (a :: L) X = true := chi_true.mpr ⟨a, by simp, h1⟩
        rw [ite_eq_left h3, ite_eq_left h1, ite_eq_right h2]
        all_goals omega
      · by_cases h2 : chi L X = true
        · have h3 : chi (a :: L) X = true := by
            obtain ⟨x, hx, e⟩ := chi_true.mp h2
            exact chi_true.mpr ⟨x, by simp [hx], e⟩
          rw [ite_eq_left h3, ite_eq_right h1, ite_eq_left h2]
          all_goals omega
        · have h3 : ¬ chi (a :: L) X = true := by
            rw [chi_true]; rintro ⟨x, hx, e⟩
            rcases List.mem_cons.mp hx with h | h
            · exact h1 (h ▸ e)
            · exact h2 (chi_true.mpr ⟨x, h, e⟩)
          rw [ite_eq_right h3, ite_eq_right h1, ite_eq_right h2]
          all_goals omega
    rw [ssum_congr (fun X _ => split X), ssum_add, card_list L hnd'.2 hL]
    have hc : Canon n (toW a) := hla ▸ toW_canon a
    rw [ssum_one hc, List.length_cons]; omega

theorem code_of_list {n δ w : Nat} {C : List (List Bool)} (hC : IsCode n (2 * δ) w C) :
    TripleSum.IsCode n w δ (chi C) where
  canon := by
    intro X hX
    obtain ⟨x, hx, rfl⟩ := chi_true.mp hX
    have := toW_canon x; rw [hC.len x hx] at this; exact this
  weight := by
    intro X hX
    obtain ⟨x, hx, rfl⟩ := chi_true.mp hX
    have := cnt_toW x; rw [hC.len x hx] at this; rw [this, hC.wt x hx]
  dist := by
    intro X Y hX hY hne
    obtain ⟨x, hx, rfl⟩ := chi_true.mp hX
    obtain ⟨y, hy, rfl⟩ := chi_true.mp hY
    have hxy : x ≠ y := fun e => hne (by rw [e])
    have hdist := hC.dist x hx y hy hxy
    have e1 := dst_toW x y (by rw [hC.len x hx, hC.len y hy])
    rw [hC.len x hx] at e1
    have wx := cnt_toW x; rw [hC.len x hx] at wx
    have wy := cnt_toW y; rw [hC.len y hy] at wy
    have hw : cnt n (toW x) = cnt n (toW y) := by rw [wx, wy, hC.wt x hx, hC.wt y hy]
    rw [← e1, dst_eq_hd hw, hd_comm hw.symm] at hdist
    omega

theorem sub_code {n d w : Nat} {C C' : List (List Bool)} (hs : C'.Sublist C) (hC : IsCode n d w C) :
    IsCode n d w C' where
  nodup := hC.nodup.sublist hs
  len := fun x hx => hC.len x (hs.subset hx)
  wt := fun x hx => hC.wt x (hs.subset hx)
  dist := fun x hx y hy h => hC.dist x (hs.subset hx) y (hs.subset hy) h

/-- the bridge: no code of size exactly `T` in the predicate form gives `A(n, 2δ, w) ≤ T - 1` -/
theorem upper_of_no_code {n δ w T : Nat}
    (hno : ∀ χ : Word → Bool, TripleSum.IsCode n w δ χ → card n χ = (T : Int) → False) :
    UpperBound n (2 * δ) w (T - 1) := by
  intro C hC
  rcases Nat.lt_or_ge C.length T with h | h
  · omega
  · exfalso
    have hs : (C.take T).Sublist C := List.take_sublist T C
    have hC' := sub_code hs hC
    have hlen : (C.take T).length = T := by rw [List.length_take]; omega
    apply hno (chi (C.take T)) (code_of_list hC')
    show ssum n (fun X => if chi (C.take T) X = true then (1 : Int) else 0) = _
    rw [card_list (C.take T) hC'.nodup hC'.len, hlen]

end WeightBound
