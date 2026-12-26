import WeightBound.Sound
/-!
# WeightBound.Extended.Count

Counting subsets of a word with prescribed cell counts.  For a word `Y` and four cells `cls`, the eight
cells `cY Y cls` split every cell into its part inside `Y` (0–3) and outside `Y` (4–7).  The number of
sets `S` whose eight counts are `t` is the product of binomials `prodB (sizes …) t` (`cnt_sub`).
-/
namespace TripleSum

/-- the eight cells: cell `g` inside `Y` is `g`, outside `Y` it is `g + 4` -/
def cY (Y : Word) (cls : Nat → Nat) (p : Nat) : Nat := if Y p = true then cls p else cls p + 4

theorem cY_lt {n : Nat} {cls : Nat → Nat} (hcls : ∀ p, p < n → cls p < 4) (Y : Word) :
    ∀ p, p < n → cY Y cls p < 8 := by
  intro p hp; have := hcls p hp; unfold cY; split <;> omega

/-- count of `S` in cell `g` inside `Y` -/
def cin (n : Nat) (cls : Nat → Nat) (Y S : Word) (g : Nat) : Nat := cnt n (fun p => S p && (Y p && (cls p == g)))
/-- count of `S` in cell `g` outside `Y` -/
def cout (n : Nat) (cls : Nat → Nat) (Y S : Word) (g : Nat) : Nat := cnt n (fun p => S p && (!Y p && (cls p == g)))
/-- count of `S` in cell `g` -/
def c4 (n : Nat) (cls : Nat → Nat) (S : Word) (g : Nat) : Nat := cnt n (fun p => S p && (cls p == g))

theorem comps4_c4 (n : Nat) (cls : Nat → Nat) (S : Word) :
    comps n 4 cls S = [c4 n cls S 0, c4 n cls S 1, c4 n cls S 2, c4 n cls S 3] := rfl

theorem cY_beq_lo {cls : Nat → Nat} {p : Nat} (hc : cls p < 4) (Y : Word) (g : Nat) (hg : g < 4) :
    (cY Y cls p == g) = (Y p && (cls p == g)) := by
  unfold cY
  cases hY : Y p
  · simp only [Bool.false_eq_true, ite_false, Bool.false_and]
    have : cls p + 4 ≠ g := by omega
    simp [this]
  · simp

theorem cY_beq_hi {cls : Nat → Nat} {p : Nat} (hc : cls p < 4) (Y : Word) (g : Nat) :
    (cY Y cls p == g + 4) = (!Y p && (cls p == g)) := by
  unfold cY
  cases hY : Y p
  · simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and]
    simp
  · simp only [ite_true, Bool.not_true, Bool.false_and]
    have : cls p ≠ g + 4 := by omega
    simp [this]

theorem comps8_eq {n : Nat} {cls : Nat → Nat} (hcls : ∀ p, p < n → cls p < 4) (Y S : Word) :
    comps n 8 (cY Y cls) S = [cin n cls Y S 0, cin n cls Y S 1, cin n cls Y S 2, cin n cls Y S 3,
      cout n cls Y S 0, cout n cls Y S 1, cout n cls Y S 2, cout n cls Y S 3] := by
  have lo : ∀ g, g < 4 → cnt n (fun p => S p && (cY Y cls p == g)) = cin n cls Y S g := by
    intro g hg; unfold cin; apply cnt_congr; intro p hp; rw [cY_beq_lo (hcls p hp) Y g hg]
  have hi : ∀ g, cnt n (fun p => S p && (cY Y cls p == g + 4)) = cout n cls Y S g := by
    intro g; unfold cout; apply cnt_congr; intro p hp; rw [cY_beq_hi (hcls p hp) Y g]
  show [cnt n (fun p => S p && (cY Y cls p == 0)), cnt n (fun p => S p && (cY Y cls p == 1)),
      cnt n (fun p => S p && (cY Y cls p == 2)), cnt n (fun p => S p && (cY Y cls p == 3)),
      cnt n (fun p => S p && (cY Y cls p == 0 + 4)), cnt n (fun p => S p && (cY Y cls p == 1 + 4)),
      cnt n (fun p => S p && (cY Y cls p == 2 + 4)), cnt n (fun p => S p && (cY Y cls p == 3 + 4))] = _
  rw [lo 0 (by omega), lo 1 (by omega), lo 2 (by omega), lo 3 (by omega), hi 0, hi 1, hi 2, hi 3]

theorem sizes8_eq {n : Nat} {cls : Nat → Nat} (hcls : ∀ p, p < n → cls p < 4) (Y : Word) :
    sizes n 8 (cY Y cls) = [cin n cls Y (fun _ => true) 0, cin n cls Y (fun _ => true) 1, cin n cls Y (fun _ => true) 2,
      cin n cls Y (fun _ => true) 3, cout n cls Y (fun _ => true) 0, cout n cls Y (fun _ => true) 1,
      cout n cls Y (fun _ => true) 2, cout n cls Y (fun _ => true) 3] :=
  comps8_eq hcls Y (fun _ => true)

/-- **subset count**: the number of sets with eight counts `t` -/
theorem cnt_sub {n : Nat} {cls : Nat → Nat} (hcls : ∀ p, p < n → cls p < 4) (Y : Word) (t : List Nat)
    (ht : t.length = 8) :
    ssum n (fun S => if comps n 8 (cY Y cls) S = t then 1 else 0) = (prodB (sizes n 8 (cY Y cls)) t : Int) := by
  have e := ssum_comps (cY_lt hcls Y) (fun zs => if zs = t then (1:Int) else 0)
  rw [e, boxSum_ind _ _ (by unfold sizes; rw [vecF_length]; exact ht), Int.mul_one]

theorem cnt_sub4 {n : Nat} {cls : Nat → Nat} (hcls : ∀ p, p < n → cls p < 4) (t : List Nat) (ht : t.length = 4) :
    ssum n (fun S => if comps n 4 cls S = t then 1 else 0) = (prodB (sizes n 4 cls) t : Int) := by
  have e := ssum_comps (m := 4) hcls (fun zs => if zs = t then (1:Int) else 0)
  rw [e, boxSum_ind _ _ (by unfold sizes; rw [vecF_length]; exact ht), Int.mul_one]

/-! ## reading the eight counts -/

theorem c4_split (n : Nat) (cls : Nat → Nat) (Y S : Word) (g : Nat) :
    c4 n cls S g = cin n cls Y S g + cout n cls Y S g := by
  unfold c4 cin cout
  rw [cnt_split n (fun p => S p && (cls p == g)) Y]
  congr 1 <;> apply cnt_congr <;> intro p _ <;> cases S p <;> cases Y p <;> cases (cls p == g) <;> rfl

theorem allIn_of {n : Nat} {cls : Nat → Nat} (hcls : ∀ p, p < n → cls p < 4) {Y S : Word}
    (h0 : cout n cls Y S 0 = 0) (h1 : cout n cls Y S 1 = 0) (h2 : cout n cls Y S 2 = 0) (h3 : cout n cls Y S 3 = 0) :
    ∀ p, p < n → S p = true → Y p = true := by
  intro p hp hS
  cases hY : Y p
  · exfalso
    have hc := hcls p hp
    have key : ∀ g, cout n cls Y S g = 0 → cls p = g → False := by
      intro g hg e
      have := cnt_eq_zero hg p hp
      simp [hS, hY, e] at this
    have : cls p = 0 ∨ cls p = 1 ∨ cls p = 2 ∨ cls p = 3 := by omega
    rcases this with e | e | e | e
    · exact key 0 h0 e
    · exact key 1 h1 e
    · exact key 2 h2 e
    · exact key 3 h3 e
  · rfl

theorem allOut_of {n : Nat} {cls : Nat → Nat} (hcls : ∀ p, p < n → cls p < 4) {Y S : Word}
    (h0 : cin n cls Y S 0 = 0) (h1 : cin n cls Y S 1 = 0) (h2 : cin n cls Y S 2 = 0) (h3 : cin n cls Y S 3 = 0) :
    ∀ p, p < n → S p = true → Y p = false := by
  intro p hp hS
  cases hY : Y p
  · rfl
  · exfalso
    have hc := hcls p hp
    have key : ∀ g, cin n cls Y S g = 0 → cls p = g → False := by
      intro g hg e
      have := cnt_eq_zero hg p hp
      simp [hS, hY, e] at this
    have : cls p = 0 ∨ cls p = 1 ∨ cls p = 2 ∨ cls p = 3 := by omega
    rcases this with e | e | e | e
    · exact key 0 h0 e
    · exact key 1 h1 e
    · exact key 2 h2 e
    · exact key 3 h3 e

theorem cout_zero_of {n : Nat} {cls : Nat → Nat} {Y S : Word} (h : ∀ p, p < n → S p = true → Y p = true) (g : Nat) :
    cout n cls Y S g = 0 := by
  unfold cout
  rw [cnt_congr (g := fun _ => false) (fun p hp => by
    cases hS : S p
    · rfl
    · simp [h p hp hS])]
  exact cnt_false n

theorem cin_zero_of {n : Nat} {cls : Nat → Nat} {Y S : Word} (h : ∀ p, p < n → S p = true → Y p = false) (g : Nat) :
    cin n cls Y S g = 0 := by
  unfold cin
  rw [cnt_congr (g := fun _ => false) (fun p hp => by
    cases hS : S p
    · rfl
    · simp [h p hp hS])]
  exact cnt_false n

/-- `S ⊆ Y` with four counts `σ` -/
theorem sub_iff {n : Nat} {cls : Nat → Nat} (hcls : ∀ p, p < n → cls p < 4) (Y S : Word) (s0 s1 s2 s3 : Nat) :
    comps n 8 (cY Y cls) S = [s0, s1, s2, s3, 0, 0, 0, 0] ↔
      ((∀ p, p < n → S p = true → Y p = true) ∧ comps n 4 cls S = [s0, s1, s2, s3]) := by
  rw [comps8_eq hcls, comps4_c4]
  simp only [List.cons.injEq, and_true]
  constructor
  · rintro ⟨e0, e1, e2, e3, f0, f1, f2, f3⟩
    refine ⟨allIn_of hcls f0 f1 f2 f3, ?_, ?_, ?_, ?_⟩ <;> rw [c4_split n cls Y] <;> omega
  · rintro ⟨h, e0, e1, e2, e3⟩
    have z := cout_zero_of (cls := cls) h
    refine ⟨?_, ?_, ?_, ?_, z 0, z 1, z 2, z 3⟩
    · rw [c4_split n cls Y, z 0] at e0; omega
    · rw [c4_split n cls Y, z 1] at e1; omega
    · rw [c4_split n cls Y, z 2] at e2; omega
    · rw [c4_split n cls Y, z 3] at e3; omega

/-- `O ∩ Y = ∅` with four counts `ρ` -/
theorem dis_iff {n : Nat} {cls : Nat → Nat} (hcls : ∀ p, p < n → cls p < 4) (Y O : Word) (r0 r1 r2 r3 : Nat) :
    comps n 8 (cY Y cls) O = [0, 0, 0, 0, r0, r1, r2, r3] ↔
      ((∀ p, p < n → O p = true → Y p = false) ∧ comps n 4 cls O = [r0, r1, r2, r3]) := by
  rw [comps8_eq hcls, comps4_c4]
  simp only [List.cons.injEq, and_true]
  constructor
  · rintro ⟨f0, f1, f2, f3, e0, e1, e2, e3⟩
    refine ⟨allOut_of hcls f0 f1 f2 f3, ?_, ?_, ?_, ?_⟩ <;> rw [c4_split n cls Y] <;> omega
  · rintro ⟨h, e0, e1, e2, e3⟩
    have z := cin_zero_of (cls := cls) h
    refine ⟨z 0, z 1, z 2, z 3, ?_, ?_, ?_, ?_⟩
    · rw [c4_split n cls Y, z 0] at e0; omega
    · rw [c4_split n cls Y, z 1] at e1; omega
    · rw [c4_split n cls Y, z 2] at e2; omega
    · rw [c4_split n cls Y, z 3] at e3; omega

/-- the total size of `S` from its four counts -/
theorem cnt_of_c4 {cls : Nat → Nat} (S : Word) : ∀ {n : Nat}, (∀ p, p < n → cls p < 4) →
    cnt n S = c4 n cls S 0 + c4 n cls S 1 + c4 n cls S 2 + c4 n cls S 3
  | 0, _ => rfl
  | n+1, hcls => by
    have ih := cnt_of_c4 (cls := cls) S (n := n) (fun p hp => hcls p (by omega))
    unfold c4 at ih ⊢
    simp only [cnt_succ]
    rw [ih]
    have hc := hcls n (by omega)
    cases S n
    · simp
    · have : cls n = 0 ∨ cls n = 1 ∨ cls n = 2 ∨ cls n = 3 := by omega
      rcases this with e | e | e | e <;> simp [e] <;> omega

end TripleSum
