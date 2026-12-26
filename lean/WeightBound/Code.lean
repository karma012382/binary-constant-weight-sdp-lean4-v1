import WeightBound.Kern
/-!
# WeightBound.Code

Codes as predicates on canonical words, code sums, triple types, Venn cell counts,
type symmetry, pair counts and the lift bound.
-/
namespace TripleSum

/-- `|A \ B|` on the first `n` positions -/
def hd (n : Nat) (A B : Word) : Nat := cnt n (fun p => A p && !B p)

structure IsCode (n w δ : Nat) (χ : Word → Bool) : Prop where
  canon : ∀ X, χ X = true → Canon n X
  weight : ∀ X, χ X = true → cnt n X = w
  dist : ∀ X Y, χ X = true → χ Y = true → X ≠ Y → δ ≤ hd n X Y

def S1 (n : Nat) (χ : Word → Bool) (F : Word → Int) : Int := ssum n (fun X => if χ X = true then F X else 0)

theorem S1_congr {n : Nat} {χ : Word → Bool} {F G : Word → Int} (h : ∀ X, χ X = true → F X = G X) :
    S1 n χ F = S1 n χ G := by
  unfold S1; apply ssum_congr; intro X _
  by_cases hX : χ X = true
  · simp [hX, h X hX]
  · simp [hX]

theorem S1_add (n : Nat) (χ : Word → Bool) (F G : Word → Int) : S1 n χ (fun X => F X + G X) = S1 n χ F + S1 n χ G := by
  unfold S1; rw [← ssum_add]; apply ssum_congr; intro X _
  by_cases hX : χ X = true <;> simp [hX]

theorem S1_mul (n : Nat) (χ : Word → Bool) (c : Int) (F : Word → Int) : S1 n χ (fun X => c * F X) = c * S1 n χ F := by
  unfold S1; rw [← ssum_mul]; apply ssum_congr; intro X _
  by_cases hX : χ X = true <;> simp [hX]

theorem S1_zero (n : Nat) (χ : Word → Bool) : S1 n χ (fun _ => 0) = 0 := by
  have := S1_mul n χ 0 (fun _ => 0); simp at this; exact this

theorem S1_eq_zero {n : Nat} {χ : Word → Bool} {F : Word → Int} (h : ∀ X, χ X = true → F X = 0) : S1 n χ F = 0 :=
  (S1_congr h).trans (S1_zero n χ)

theorem S1_sub (n : Nat) (χ : Word → Bool) (F G : Word → Int) : S1 n χ (fun X => F X - G X) = S1 n χ F - S1 n χ G := by
  unfold S1; rw [← ssum_sub]; apply ssum_congr; intro X _
  by_cases hX : χ X = true <;> simp [hX]

theorem S1_nonneg {n : Nat} {χ : Word → Bool} {F : Word → Int} (h : ∀ X, χ X = true → 0 ≤ F X) : 0 ≤ S1 n χ F := by
  unfold S1; apply ssum_nonneg; intro X _
  by_cases hX : χ X = true
  · simp [hX]; exact h X hX
  · simp [hX]

theorem S1_le {n : Nat} {χ : Word → Bool} {F G : Word → Int} (h : ∀ X, χ X = true → F X ≤ G X) : S1 n χ F ≤ S1 n χ G := by
  have := S1_nonneg (n := n) (χ := χ) (F := fun X => G X - F X) (fun X hX => by have := h X hX; omega)
  rw [S1_sub] at this; omega

theorem S1_comm (n : Nat) (χ : Word → Bool) (F : Word → Word → Int) :
    S1 n χ (fun A => S1 n χ (fun B => F A B)) = S1 n χ (fun B => S1 n χ (fun A => F A B)) := by
  unfold S1
  have e1 : ∀ A, (if χ A = true then ssum n (fun B => if χ B = true then F A B else 0) else 0)
      = ssum n (fun B => if χ A = true then (if χ B = true then F A B else 0) else 0) := by
    intro A; by_cases hA : χ A = true
    · simp [hA]
    · simp [hA]; exact (ssum_zero n).symm
  have e2 : ∀ B, (if χ B = true then ssum n (fun A => if χ A = true then F A B else 0) else 0)
      = ssum n (fun A => if χ A = true then (if χ B = true then F A B else 0) else 0) := by
    intro B; by_cases hB : χ B = true
    · simp [hB]
    · simp [hB]; exact (ssum_zero n).symm
  rw [ssum_congr (fun A _ => e1 A), ssum_congr (fun B _ => e2 B), ssum_comm]

theorem S1_lsumf {α : Type} (n : Nat) (χ : Word → Bool) (l : List α) (F : Word → α → Int) :
    S1 n χ (fun X => lsumf l (fun r => F X r)) = lsumf l (fun r => S1 n χ (fun X => F X r)) := by
  induction l with
  | nil => simp only [lsumf_nil]; exact S1_zero n χ
  | cons a l ih => simp only [lsumf_cons]; rw [S1_add, ih]

def S2 (n : Nat) (χ : Word → Bool) (F : Word → Word → Int) : Int := S1 n χ (fun X => S1 n χ (fun Y => F X Y))
def S3 (n : Nat) (χ : Word → Bool) (F : Word → Word → Word → Int) : Int :=
  S1 n χ (fun Z => S1 n χ (fun X => S1 n χ (fun Y => F Z X Y)))

theorem S3_add (n : Nat) (χ : Word → Bool) (F G : Word → Word → Word → Int) :
    S3 n χ (fun Z X Y => F Z X Y + G Z X Y) = S3 n χ F + S3 n χ G := by
  unfold S3; rw [← S1_add]; apply S1_congr; intro Z _; rw [← S1_add]; apply S1_congr; intro X _; rw [← S1_add]

theorem S3_mul (n : Nat) (χ : Word → Bool) (c : Int) (F : Word → Word → Word → Int) :
    S3 n χ (fun Z X Y => c * F Z X Y) = c * S3 n χ F := by
  unfold S3; rw [← S1_mul]; apply S1_congr; intro Z _; rw [← S1_mul]; apply S1_congr; intro X _; rw [← S1_mul]

theorem S3_sub (n : Nat) (χ : Word → Bool) (F G : Word → Word → Word → Int) :
    S3 n χ (fun Z X Y => F Z X Y - G Z X Y) = S3 n χ F - S3 n χ G := by
  unfold S3; rw [← S1_sub]; apply S1_congr; intro Z _; rw [← S1_sub]; apply S1_congr; intro X _; rw [← S1_sub]

theorem S3_congr {n : Nat} {χ : Word → Bool} {F G : Word → Word → Word → Int}
    (h : ∀ Z X Y, χ Z = true → χ X = true → χ Y = true → F Z X Y = G Z X Y) : S3 n χ F = S3 n χ G := by
  unfold S3; apply S1_congr; intro Z hZ; apply S1_congr; intro X hX; apply S1_congr; intro Y hY; exact h Z X Y hZ hX hY

theorem S3_nonneg {n : Nat} {χ : Word → Bool} {F : Word → Word → Word → Int}
    (h : ∀ Z X Y, χ Z = true → χ X = true → χ Y = true → 0 ≤ F Z X Y) : 0 ≤ S3 n χ F := by
  unfold S3; apply S1_nonneg; intro Z hZ; apply S1_nonneg; intro X hX; apply S1_nonneg; intro Y hY; exact h Z X Y hZ hX hY

theorem S3_le {n : Nat} {χ : Word → Bool} {F G : Word → Word → Word → Int}
    (h : ∀ Z X Y, χ Z = true → χ X = true → χ Y = true → F Z X Y ≤ G Z X Y) : S3 n χ F ≤ S3 n χ G := by
  unfold S3; apply S1_le; intro Z hZ; apply S1_le; intro X hX; apply S1_le; intro Y hY; exact h Z X Y hZ hX hY

theorem S3_lsumf {α : Type} (n : Nat) (χ : Word → Bool) (l : List α) (F : Word → Word → Word → α → Int) :
    S3 n χ (fun Z X Y => lsumf l (fun r => F Z X Y r)) = lsumf l (fun r => S3 n χ (fun Z X Y => F Z X Y r)) := by
  unfold S3
  rw [S1_congr (fun Z _ => S1_congr (fun X _ => S1_lsumf n χ l (fun Y r => F Z X Y r)))]
  rw [S1_congr (fun Z _ => S1_lsumf n χ l (fun X r => S1 n χ (fun Y => F Z X Y r)))]
  rw [S1_lsumf]

/-! ## weights and half distances -/

theorem cnt_true (n : Nat) : cnt n (fun _ => true) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cnt_succ, ih]; rfl

theorem hd_le (n : Nat) (A B : Word) : hd n A B ≤ cnt n A := cnt_mono (fun p _ h => by
  cases hA : A p <;> simp_all)

theorem hd_comm {n : Nat} {A B : Word} (h : cnt n A = cnt n B) : hd n A B = hd n B A := by
  unfold hd
  have h1 := cnt_split n A B
  have h2 := cnt_split n B A
  have e : cnt n (fun p => A p && B p) = cnt n (fun p => B p && A p) := cnt_congr (fun p _ => by
    cases A p <;> cases B p <;> rfl)
  omega

theorem hd_self (n : Nat) (A : Word) : hd n A A = 0 := by
  unfold hd; rw [cnt_congr (g := fun _ => false) (fun p _ => by cases A p <;> rfl)]; exact cnt_false n

theorem dst_eq_hd {n : Nat} {A B : Word} (h : cnt n A = cnt n B) : dst n A B = hd n A B + hd n B A := by
  unfold dst hd
  have := cnt_add_disj n (fun p => A p && !B p) (fun p => B p && !A p) (fun p _ => by
    cases A p <;> cases B p <;> rfl)
  rw [← this]; apply cnt_congr; intro p _; cases A p <;> cases B p <;> rfl

theorem eq_of_hd_zero {n : Nat} {A B : Word} (hA : Canon n A) (hB : Canon n B) (hw : cnt n A = cnt n B)
    (h : hd n A B = 0) : A = B := by
  apply eq_of_dst_zero hA hB
  rw [dst_eq_hd hw, ← hd_comm hw, h]

/-! ## types -/

structure T4 where
  a : Nat
  b : Nat
  c : Nat
  t : Nat
deriving DecidableEq, Repr

def typ (n : Nat) (Z X Y : Word) : T4 := ⟨hd n Z X, hd n Z Y, hd n X Y, cnt n (fun p => Z p && X p && Y p)⟩

def bv (b : Bool) : Nat := if b then 1 else 0

def nsumL : List Nat → Nat
  | [] => 0
  | a :: l => a + nsumL l

theorem cnt_lin (n : Nat) (f : Nat → Bool) (fs : List (Nat → Bool))
    (h : ∀ p, bv (f p) = nsumL (fs.map (fun g => bv (g p)))) :
    cnt n f = nsumL (fs.map (fun g => cnt n g)) := by
  induction n with
  | zero =>
    simp only [cnt_zero]
    clear h; induction fs with
    | nil => rfl
    | cons g fs ih => simp only [List.map, nsumL, cnt_zero]; rw [← ih]
  | succ n ih =>
    rw [cnt_succ, ih]
    have e : ∀ (fs : List (Nat → Bool)), nsumL (fs.map (fun g => cnt (n+1) g))
        = nsumL (fs.map (fun g => cnt n g)) + nsumL (fs.map (fun g => bv (g n))) := by
      intro fs; induction fs with
      | nil => rfl
      | cons g fs ih2 => simp only [List.map, nsumL]; rw [ih2, cnt_succ]; simp only [bv]; omega
    rw [e, ← h n]; rfl

def ec (n : Nat) (Z X Y : Word) (z x y : Bool) : Nat := cnt n (fun p => (Z p == z) && (X p == x) && (Y p == y))

theorem venn_rel (n : Nat) (Z X Y : Word) :
    ec n Z X Y true true true + ec n Z X Y true true false + ec n Z X Y true false true + ec n Z X Y true false false = cnt n Z ∧
    ec n Z X Y true true true + ec n Z X Y true true false + ec n Z X Y false true true + ec n Z X Y false true false = cnt n X ∧
    ec n Z X Y true true true + ec n Z X Y true false true + ec n Z X Y false true true + ec n Z X Y false false true = cnt n Y ∧
    ec n Z X Y true true true + ec n Z X Y true true false + ec n Z X Y true false true + ec n Z X Y true false false +
    ec n Z X Y false true true + ec n Z X Y false true false + ec n Z X Y false false true + ec n Z X Y false false false = n ∧
    ec n Z X Y true false true + ec n Z X Y true false false = hd n Z X ∧
    ec n Z X Y true true false + ec n Z X Y true false false = hd n Z Y ∧
    ec n Z X Y true true false + ec n Z X Y false true false = hd n X Y ∧
    ec n Z X Y true true true = cnt n (fun p => Z p && X p && Y p) := by
  unfold ec hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cnt_lin n Z [fun p => (Z p == true) && (X p == true) && (Y p == true), fun p => (Z p == true) && (X p == true) && (Y p == false),
      fun p => (Z p == true) && (X p == false) && (Y p == true), fun p => (Z p == true) && (X p == false) && (Y p == false)]
      (fun p => by simp only [List.map, nsumL]; cases Z p <;> cases X p <;> cases Y p <;> rfl)]
    simp only [List.map, nsumL]; omega
  · rw [cnt_lin n X [fun p => (Z p == true) && (X p == true) && (Y p == true), fun p => (Z p == true) && (X p == true) && (Y p == false),
      fun p => (Z p == false) && (X p == true) && (Y p == true), fun p => (Z p == false) && (X p == true) && (Y p == false)]
      (fun p => by simp only [List.map, nsumL]; cases Z p <;> cases X p <;> cases Y p <;> rfl)]
    simp only [List.map, nsumL]; omega
  · rw [cnt_lin n Y [fun p => (Z p == true) && (X p == true) && (Y p == true), fun p => (Z p == true) && (X p == false) && (Y p == true),
      fun p => (Z p == false) && (X p == true) && (Y p == true), fun p => (Z p == false) && (X p == false) && (Y p == true)]
      (fun p => by simp only [List.map, nsumL]; cases Z p <;> cases X p <;> cases Y p <;> rfl)]
    simp only [List.map, nsumL]; omega
  · have := cnt_lin n (fun _ => true) [fun p => (Z p == true) && (X p == true) && (Y p == true), fun p => (Z p == true) && (X p == true) && (Y p == false),
      fun p => (Z p == true) && (X p == false) && (Y p == true), fun p => (Z p == true) && (X p == false) && (Y p == false),
      fun p => (Z p == false) && (X p == true) && (Y p == true), fun p => (Z p == false) && (X p == true) && (Y p == false),
      fun p => (Z p == false) && (X p == false) && (Y p == true), fun p => (Z p == false) && (X p == false) && (Y p == false)]
      (fun p => by simp only [List.map, nsumL]; cases Z p <;> cases X p <;> cases Y p <;> rfl)
    rw [cnt_true] at this; simp only [List.map, nsumL] at this; omega
  · rw [cnt_lin n (fun p => Z p && !X p) [fun p => (Z p == true) && (X p == false) && (Y p == true), fun p => (Z p == true) && (X p == false) && (Y p == false)]
      (fun p => by simp only [List.map, nsumL]; cases Z p <;> cases X p <;> cases Y p <;> rfl)]
    simp only [List.map, nsumL]; omega
  · rw [cnt_lin n (fun p => Z p && !Y p) [fun p => (Z p == true) && (X p == true) && (Y p == false), fun p => (Z p == true) && (X p == false) && (Y p == false)]
      (fun p => by simp only [List.map, nsumL]; cases Z p <;> cases X p <;> cases Y p <;> rfl)]
    simp only [List.map, nsumL]; omega
  · rw [cnt_lin n (fun p => X p && !Y p) [fun p => (Z p == true) && (X p == true) && (Y p == false), fun p => (Z p == false) && (X p == true) && (Y p == false)]
      (fun p => by simp only [List.map, nsumL]; cases Z p <;> cases X p <;> cases Y p <;> rfl)]
    simp only [List.map, nsumL]; omega
  · apply cnt_congr; intro p _; cases Z p <;> cases X p <;> cases Y p <;> rfl

/-! ## admissible types -/

/-- all eight Venn formulas are natural numbers -/
def vok (n w : Nat) (τ : T4) : Bool :=
  Nat.ble (τ.a + τ.t) w && Nat.ble (τ.b + τ.t) w && Nat.ble w (τ.a + τ.b + τ.t) && Nat.ble (τ.c + τ.t) w &&
  Nat.ble w (τ.a + τ.c + τ.t) && Nat.ble w (τ.b + τ.c + τ.t) && Nat.ble (τ.a + τ.b + τ.c + τ.t) n

def isShell (δ w a : Nat) : Bool := Nat.beq a 0 || (Nat.ble δ a && Nat.ble a w)

/-- types that can occur for code triples -/
def admT (n w δ : Nat) (τ : T4) : Bool := isShell δ w τ.a && isShell δ w τ.b && isShell δ w τ.c && Nat.ble τ.t w && vok n w τ

theorem hd_shell {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {X Y : Word} (hX : χ X = true) (hY : χ Y = true) :
    isShell δ w (hd n X Y) = true := by
  have hle : hd n X Y ≤ w := by have := hd_le n X Y; rw [hC.weight X hX] at this; exact this
  by_cases e : X = Y
  · subst e; rw [hd_self]; rfl
  · have := hC.dist X Y hX hY e
    simp only [isShell, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]; omega

/-- Venn counts of a code triple in terms of its type -/
theorem venn_code {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {Z X Y : Word}
    (hZ : χ Z = true) (hX : χ X = true) (hY : χ Y = true) :
    let τ := typ n Z X Y
    admT n w δ τ = true ∧
    ec n Z X Y true true true = τ.t ∧ ec n Z X Y true true false = w - τ.a - τ.t ∧
    ec n Z X Y true false true = w - τ.b - τ.t ∧ ec n Z X Y true false false = τ.a + τ.b + τ.t - w ∧
    ec n Z X Y false true true = w - τ.c - τ.t ∧ ec n Z X Y false true false = τ.a + τ.c + τ.t - w ∧
    ec n Z X Y false false true = τ.b + τ.c + τ.t - w ∧ ec n Z X Y false false false = n - τ.a - τ.b - τ.c - τ.t := by
  intro τ
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := venn_rel n Z X Y
  have wZ := hC.weight Z hZ; have wX := hC.weight X hX; have wY := hC.weight Y hY
  have sa := hd_shell hC hZ hX; have sb := hd_shell hC hZ hY; have sc := hd_shell hC hX hY
  simp only [τ, typ]
  refine ⟨?_, ?_⟩
  · simp only [admT, sa, sb, sc, vok, Bool.true_and, Bool.and_eq_true, Nat.ble_eq]; omega
  · omega

/-! ## orbits -/

def perm6 (u : T4) : List T4 :=
  [u, ⟨u.b, u.a, u.c, u.t⟩, ⟨u.a, u.c, u.b, u.t⟩, ⟨u.c, u.a, u.b, u.t⟩, ⟨u.b, u.c, u.a, u.t⟩, ⟨u.c, u.b, u.a, u.t⟩]

def key (τ : T4) : T4 :=
  ⟨min τ.a (min τ.b τ.c), τ.a + τ.b + τ.c - min τ.a (min τ.b τ.c) - max τ.a (max τ.b τ.c), max τ.a (max τ.b τ.c), τ.t⟩

theorem mem_perm6_key (τ : T4) : τ ∈ perm6 (key τ) := by
  cases τ with
  | mk a b c t =>
    simp only [perm6, key, List.mem_cons, T4.mk.injEq, List.not_mem_nil, or_false, and_true]
    omega

theorem key_perm6 {u σ : T4} (h : σ ∈ perm6 u) : key σ = key u := by
  cases u with
  | mk a b c t =>
    simp only [perm6, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h <;> subst h <;> simp only [key, T4.mk.injEq, and_true] <;> omega

/-- a checked orbit table: canonical representatives with their classes -/
def orbOK (e : T4 × List T4) : Bool :=
  decide (e.2.Nodup) && decide (∀ σ ∈ e.2, σ ∈ perm6 e.1) && decide (∀ σ ∈ perm6 e.1, σ ∈ e.2) && decide (key e.1 = e.1)

/-! ## counts by type -/

def Ncnt (n : Nat) (χ : Word → Bool) (τ : T4) : Int := S3 n χ (fun Z X Y => if typ n Z X Y = τ then 1 else 0)

theorem typ_swapXY {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {Z X Y : Word}
    (hX : χ X = true) (hY : χ Y = true) :
    typ n Z Y X = ⟨(typ n Z X Y).b, (typ n Z X Y).a, (typ n Z X Y).c, (typ n Z X Y).t⟩ := by
  simp only [typ]
  congr 1
  · exact hd_comm (by rw [hC.weight X hX, hC.weight Y hY])
  · apply cnt_congr; intro p _; cases Z p <;> cases X p <;> cases Y p <;> rfl

theorem typ_swapZX {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {Z X Y : Word}
    (hZ : χ Z = true) (hX : χ X = true) :
    typ n X Z Y = ⟨(typ n Z X Y).a, (typ n Z X Y).c, (typ n Z X Y).b, (typ n Z X Y).t⟩ := by
  simp only [typ]
  congr 1
  · exact hd_comm (by rw [hC.weight X hX, hC.weight Z hZ])
  · apply cnt_congr; intro p _; cases Z p <;> cases X p <;> cases Y p <;> rfl

theorem ite_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then (1:Int) else 0) = (if q then 1 else 0) := by
  by_cases hp : p
  · have hq : q := h.mp hp
    simp only [hp, hq, ite_true]
  · have hq : ¬ q := fun hq => hp (h.mpr hq)
    simp only [hp, hq, ite_false]

theorem N_swapXY {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (a b c t : Nat) :
    Ncnt n χ ⟨b, a, c, t⟩ = Ncnt n χ ⟨a, b, c, t⟩ := by
  unfold Ncnt S3
  apply S1_congr; intro Z _
  conv => rhs; rw [S1_comm]
  apply S1_congr; intro X hX; apply S1_congr; intro Y hY
  dsimp only
  rw [typ_swapXY hC hX hY]
  apply ite_iff
  cases typ n Z X Y with
  | mk a' b' c' t' => simp only [T4.mk.injEq]; constructor <;> intro h <;> omega

theorem N_swapZX {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (a b c t : Nat) :
    Ncnt n χ ⟨a, c, b, t⟩ = Ncnt n χ ⟨a, b, c, t⟩ := by
  unfold Ncnt S3
  conv => rhs; rw [S1_comm]
  apply S1_congr; intro Z hZ; apply S1_congr; intro X hX; apply S1_congr; intro Y _
  dsimp only
  rw [typ_swapZX hC hZ hX]
  apply ite_iff
  cases typ n Z X Y with
  | mk a' b' c' t' => simp only [T4.mk.injEq]; constructor <;> intro h <;> omega

theorem N_perm6 {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {u σ : T4} (h : σ ∈ perm6 u) :
    Ncnt n χ σ = Ncnt n χ u := by
  cases u with
  | mk a b c t =>
    simp only [perm6, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h <;> subst h
    · rfl
    · exact N_swapXY hC a b c t
    · exact N_swapZX hC a b c t
    · rw [N_swapXY hC a c b t, N_swapZX hC a b c t]
    · rw [N_swapZX hC b a c t, N_swapXY hC a b c t]
    · rw [N_swapXY hC b c a t, N_swapZX hC b a c t, N_swapXY hC a b c t]

/-! ## delta, pairs and sizes -/

theorem S1_delta {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {X : Word} (hX : χ X = true) (F : Word → Int) :
    S1 n χ (fun Y => if hd n X Y = 0 then F Y else 0) = F X := by
  unfold S1
  rw [ssum_congr (G := fun Y => if dst n Y X = 0 then F Y else 0) ?_]
  · exact ssum_delta (hC.canon X hX) F
  · intro Y hY
    by_cases hYc : χ Y = true
    · by_cases h0 : hd n X Y = 0
      · have : X = Y := eq_of_hd_zero (hC.canon X hX) (hC.canon Y hYc) (by rw [hC.weight X hX, hC.weight Y hYc]) h0
        subst this; simp [hYc, h0, dst_self]
      · have : dst n Y X ≠ 0 := by
          intro hd0; have := eq_of_dst_zero hY (hC.canon X hX) hd0; subst this; exact h0 (hd_self n Y)
        simp [hYc, h0, this]
    · have : dst n Y X ≠ 0 := by
        intro hd0; have := eq_of_dst_zero hY (hC.canon X hX) hd0; subst this; exact hYc hX
      simp [hYc, this]

def card (n : Nat) (χ : Word → Bool) : Int := S1 n χ (fun _ => 1)

def Pc (n : Nat) (χ : Word → Bool) (i : Nat) : Int := S2 n χ (fun X Y => if hd n X Y = i then 1 else 0)

theorem Pc_nonneg (n : Nat) (χ : Word → Bool) (i : Nat) : 0 ≤ Pc n χ i := by
  unfold Pc S2; apply S1_nonneg; intro X _; apply S1_nonneg; intro Y _; dsimp only; split <;> omega

theorem Pc_zero {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) : Pc n χ 0 = card n χ := by
  unfold Pc S2 card; apply S1_congr; intro X hX
  exact S1_delta hC hX (fun _ => 1)

theorem lsumf_unique {α : Type} (f : α → T4) (k : T4) (g : α → Int) (v : Int) :
    ∀ (O : List α), (O.map f).Nodup → k ∈ O.map f → (∀ e ∈ O, f e = k → g e = v) → (∀ e ∈ O, f e ≠ k → g e = 0) →
    lsumf O g = v
  | [], _, hk, _, _ => by simp at hk
  | e :: O, hnd, hk, h1, h2 => by
    rw [lsumf_cons]
    have hnd' := List.nodup_cons.mp (show (f e :: O.map f).Nodup from hnd)
    by_cases he : f e = k
    · have : lsumf O g = 0 := by
        apply lsumf_eq_zero; intro e' he'
        apply h2 e' (List.mem_cons_of_mem _ he'); intro hk'
        exact hnd'.1 (by rw [he]; rw [← hk']; exact List.mem_map_of_mem he')
      rw [this, h1 e (List.mem_cons_self) he]; omega
    · have hk' : k ∈ O.map f := by
        simp only [List.map_cons, List.mem_cons] at hk
        rcases hk with hk | hk
        · exact absurd hk.symm he
        · exact hk
      rw [h2 e (List.mem_cons_self) he, lsumf_unique f k g v O hnd'.2 hk'
        (fun e' he' => h1 e' (List.mem_cons_of_mem _ he')) (fun e' he' => h2 e' (List.mem_cons_of_mem _ he'))]
      omega

theorem Pc_sum {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (sh : List Nat) (hnd : sh.Nodup)
    (hsh : ∀ a, isShell δ w a = true → a ∈ sh) :
    lsumf sh (fun i => Pc n χ i) = card n χ * card n χ := by
  unfold Pc S2
  rw [← S1_lsumf]
  have : ∀ X, χ X = true → lsumf sh (fun i => S1 n χ (fun Y => if hd n X Y = i then 1 else 0)) = card n χ := by
    intro X hX
    rw [← S1_lsumf]; unfold card; apply S1_congr; intro Y hY
    exact lsumf_ind hnd (hsh _ (hd_shell hC hX hY)) (fun _ => 1)
  rw [S1_congr this]; unfold card; rw [← S1_mul]; simp

/-- pair orbit -/
def pairU (w i : Nat) : T4 := ⟨0, i, i, w - i⟩

theorem N_pair {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (i : Nat) :
    Ncnt n χ (pairU w i) = Pc n χ i := by
  unfold Ncnt S3 Pc S2
  apply S1_congr; intro Z hZ
  have e : ∀ X, χ X = true → S1 n χ (fun Y => if typ n Z X Y = pairU w i then 1 else 0)
      = if hd n Z X = 0 then S1 n χ (fun Y => if hd n Z Y = i then 1 else 0) else 0 := by
    intro X hX
    by_cases h0 : hd n Z X = 0
    · have hZX : Z = X := eq_of_hd_zero (hC.canon Z hZ) (hC.canon X hX) (by rw [hC.weight Z hZ, hC.weight X hX]) h0
      subst hZX
      simp only [h0, ite_true]
      apply S1_congr; intro Y hY
      apply ite_iff
      have hs := cnt_split n Z Y
      have e2 : cnt n (fun p => Z p && Z p && Y p) = cnt n (fun p => Z p && Y p) := cnt_congr (fun p _ => by
        cases Z p <;> rfl)
      simp only [typ, pairU, T4.mk.injEq, hd_self, true_and]
      unfold hd at *
      rw [e2, hC.weight Z hZ] at *
      constructor
      · intro h; exact h.1
      · intro h; refine ⟨h, h, ?_⟩; omega
    · simp only [h0, ite_false]
      apply S1_eq_zero; intro Y _
      have : typ n Z X Y ≠ pairU w i := by
        intro h; apply h0; have := congrArg T4.a h; simpa [typ, pairU] using this
      simp [this]
  rw [S1_congr e]
  exact S1_delta hC hZ (fun _ => S1 n χ (fun Y => if hd n Z Y = i then 1 else 0))

/-! ## lift bound -/

def clsZX (Z X : Word) (p : Nat) : Nat := if Z p = true then (if X p = true then 0 else 1) else (if X p = true then 2 else 3)
def patL (w : Nat) (τ : T4) : List Nat := [τ.t, w - τ.b - τ.t, w - τ.c - τ.t, τ.b + τ.c + τ.t - w]
def cellsZX (n w a : Nat) : List Nat := [w - a, a, a, n - w - a]

theorem clsZX_lt (Z X : Word) (p : Nat) : clsZX Z X p < 4 := by
  unfold clsZX; split <;> split <;> omega

theorem comps_ZX (n : Nat) (Z X Y : Word) :
    comps n 4 (clsZX Z X) Y = [ec n Z X Y true true true, ec n Z X Y true false true, ec n Z X Y false true true, ec n Z X Y false false true] := by
  simp only [comps, vecF, ec]
  congr 1
  · apply cnt_congr; intro p _; unfold clsZX; cases Z p <;> cases X p <;> cases Y p <;> rfl
  congr 1
  · apply cnt_congr; intro p _; unfold clsZX; cases Z p <;> cases X p <;> cases Y p <;> rfl
  congr 1
  · apply cnt_congr; intro p _; unfold clsZX; cases Z p <;> cases X p <;> cases Y p <;> rfl
  congr 1
  · apply cnt_congr; intro p _; unfold clsZX; cases Z p <;> cases X p <;> cases Y p <;> rfl

theorem sizes_ZX {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {Z X : Word} (hZ : χ Z = true) (hX : χ X = true) :
    sizes n 4 (clsZX Z X) = cellsZX n w (hd n Z X) := by
  have wZ := hC.weight Z hZ; have wX := hC.weight X hX
  have hc := hd_comm (n := n) (A := Z) (B := X) (by rw [wZ, wX])
  have t := cnt_lin n (fun _ => true) [fun p => Z p && X p, fun p => Z p && !X p, fun p => !Z p && X p, fun p => !Z p && !X p]
    (fun p => by simp only [List.map, nsumL]; cases Z p <;> cases X p <;> rfl)
  rw [cnt_true] at t; simp only [List.map, nsumL] at t
  have s1 := cnt_split n Z X
  have s2 := cnt_split n X Z
  have e1 : cnt n (fun p => X p && Z p) = cnt n (fun p => Z p && X p) := cnt_congr (fun p _ => by cases Z p <;> cases X p <;> rfl)
  have e2 : cnt n (fun p => X p && !Z p) = cnt n (fun p => !Z p && X p) := cnt_congr (fun p _ => by cases Z p <;> cases X p <;> rfl)
  unfold hd at hc
  simp only [sizes, vecF, cellsZX, hd]
  have c0 : cnt n (fun p => clsZX Z X p == 0) = cnt n (fun p => Z p && X p) := cnt_congr (fun p _ => by
    unfold clsZX; cases Z p <;> cases X p <;> rfl)
  have c1 : cnt n (fun p => clsZX Z X (p) == 0 + 1) = cnt n (fun p => Z p && !X p) := cnt_congr (fun p _ => by
    unfold clsZX; cases Z p <;> cases X p <;> rfl)
  have c2 : cnt n (fun p => clsZX Z X p == 0 + 1 + 1) = cnt n (fun p => !Z p && X p) := cnt_congr (fun p _ => by
    unfold clsZX; cases Z p <;> cases X p <;> rfl)
  have c3 : cnt n (fun p => clsZX Z X p == 0 + 1 + 1 + 1) = cnt n (fun p => !Z p && !X p) := cnt_congr (fun p _ => by
    unfold clsZX; cases Z p <;> cases X p <;> rfl)
  rw [c0, c1, c2, c3]
  congr 1; · omega
  congr 1; congr 1; · omega
  congr 1; · omega

theorem Ncnt_nonneg (n : Nat) (χ : Word → Bool) (τ : T4) : 0 ≤ Ncnt n χ τ := by
  unfold Ncnt; apply S3_nonneg; intro Z X Y _ _ _; split <;> omega

theorem lift_bound {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (τ : T4) :
    Ncnt n χ τ ≤ (prodB (cellsZX n w τ.a) (patL w τ) : Int) * Pc n χ τ.a := by
  unfold Ncnt S3 Pc S2
  rw [← S1_mul]
  apply S1_le; intro Z hZ
  rw [← S1_mul]
  apply S1_le; intro X hX
  by_cases ha : hd n Z X = τ.a
  · simp only [ha, ite_true, Int.mul_one]
    have step : S1 n χ (fun Y => if typ n Z X Y = τ then 1 else 0)
        ≤ ssum n (fun Y => if comps n 4 (clsZX Z X) Y = patL w τ then 1 else 0) := by
      unfold S1; apply ssum_le; intro Y _
      by_cases hY : χ Y = true
      · simp only [hY, ite_true]
        by_cases ht : typ n Z X Y = τ
        · have v := venn_code hC hZ hX hY
          simp only [ht] at v
          have : comps n 4 (clsZX Z X) Y = patL w τ := by
            rw [comps_ZX]; simp only [patL]; rw [v.2.1, v.2.2.2.1, v.2.2.2.2.2.1, v.2.2.2.2.2.2.2.1]
          simp [ht, this]
        · simp only [ht, ite_false]; split <;> omega
      · rw [if_neg hY]; split <;> omega
    have e1 := ssum_comps (n := n) (cls := clsZX Z X) (m := 4) (fun p _ => clsZX_lt Z X p)
      (fun ys => if ys = patL w τ then (1:Int) else 0)
    rw [boxSum_ind _ _ (by rw [sizes_ZX hC hZ hX]; rfl), sizes_ZX hC hZ hX, ha, Int.mul_one] at e1
    exact Int.le_trans step (Int.le_of_eq e1)
  · simp only [ha, ite_false, Int.mul_zero]
    apply Int.le_of_eq
    apply S1_eq_zero; intro Y _
    have : typ n Z X Y ≠ τ := fun h => ha (by rw [← h]; rfl)
    simp [this]

end TripleSum
