import WeightBound.PartsM
/-!
# WeightBound.Fast

Direct-call forms of the finite sums that the kernel evaluates, with their equality to the
definitions used in the proofs: binomials from a checked table, compositions of four cells with
the last part forced, the pruned eight-cell sum of the hole block, list sums, symmetric lookup
tables and vectors given on a support.
-/
namespace TripleSum

/-! ## rfl rewrites for direct calls -/

theorem i_add (a b : Int) : Int.add a b = a + b := rfl
theorem i_mul (a b : Int) : Int.mul a b = a * b := rfl
theorem i_sub (a b : Int) : Int.sub a b = a - b := rfl
theorem i_ofn (n : Nat) : Int.ofNat n = (n : Int) := rfl

/-! ## list lookups -/

def lgetI : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, k+1 => lgetI l k

def lgetN : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, k+1 => lgetN l k

def lgetL : List (List Int) → Nat → List Int
  | [], _ => []
  | a :: _, 0 => a
  | _ :: l, k+1 => lgetL l k

def lgetNL : List (List Nat) → Nat → List Nat
  | [], _ => []
  | a :: _, 0 => a
  | _ :: l, k+1 => lgetNL l k

/-! ## sums -/

def isumF : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | s+1, f => Int.add (isumF s f) (f (s+1))

theorem isumF_eq : ∀ (s : Nat) (f : Nat → Int), isumF s f = isum s f
  | 0, _ => rfl
  | s+1, f => by
    show Int.add (isumF s f) (f (s+1)) = isum s f + f (s+1)
    rw [isumF_eq s f]; rfl

/-! ## binomials -/

def BT : List (List Nat) := [
  [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,3,3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,4,6,4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,5,10,10,5,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,6,15,20,15,6,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,7,21,35,35,21,7,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,8,28,56,70,56,28,8,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,9,36,84,126,126,84,36,9,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,10,45,120,210,252,210,120,45,10,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,11,55,165,330,462,462,330,165,55,11,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,12,66,220,495,792,924,792,495,220,66,12,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,13,78,286,715,1287,1716,1716,1287,715,286,78,13,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,14,91,364,1001,2002,3003,3432,3003,2002,1001,364,91,14,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,15,105,455,1365,3003,5005,6435,6435,5005,3003,1365,455,105,15,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,16,120,560,1820,4368,8008,11440,12870,11440,8008,4368,1820,560,120,16,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,17,136,680,2380,6188,12376,19448,24310,24310,19448,12376,6188,2380,680,136,17,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,18,153,816,3060,8568,18564,31824,43758,48620,43758,31824,18564,8568,3060,816,153,18,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,19,171,969,3876,11628,27132,50388,75582,92378,92378,75582,50388,27132,11628,3876,969,171,19,1,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,20,190,1140,4845,15504,38760,77520,125970,167960,184756,167960,125970,77520,38760,15504,4845,1140,190,20,1,0,0,0,0,0,0,0,0,0,0,0],
  [1,21,210,1330,5985,20349,54264,116280,203490,293930,352716,352716,293930,203490,116280,54264,20349,5985,1330,210,21,1,0,0,0,0,0,0,0,0,0,0],
  [1,22,231,1540,7315,26334,74613,170544,319770,497420,646646,705432,646646,497420,319770,170544,74613,26334,7315,1540,231,22,1,0,0,0,0,0,0,0,0,0],
  [1,23,253,1771,8855,33649,100947,245157,490314,817190,1144066,1352078,1352078,1144066,817190,490314,245157,100947,33649,8855,1771,253,23,1,0,0,0,0,0,0,0,0],
  [1,24,276,2024,10626,42504,134596,346104,735471,1307504,1961256,2496144,2704156,2496144,1961256,1307504,735471,346104,134596,42504,10626,2024,276,24,1,0,0,0,0,0,0,0],
  [1,25,300,2300,12650,53130,177100,480700,1081575,2042975,3268760,4457400,5200300,5200300,4457400,3268760,2042975,1081575,480700,177100,53130,12650,2300,300,25,1,0,0,0,0,0,0],
  [1,26,325,2600,14950,65780,230230,657800,1562275,3124550,5311735,7726160,9657700,10400600,9657700,7726160,5311735,3124550,1562275,657800,230230,65780,14950,2600,325,26,1,0,0,0,0,0],
  [1,27,351,2925,17550,80730,296010,888030,2220075,4686825,8436285,13037895,17383860,20058300,20058300,17383860,13037895,8436285,4686825,2220075,888030,296010,80730,17550,2925,351,27,1,0,0,0,0],
  [1,28,378,3276,20475,98280,376740,1184040,3108105,6906900,13123110,21474180,30421755,37442160,40116600,37442160,30421755,21474180,13123110,6906900,3108105,1184040,376740,98280,20475,3276,378,28,1,0,0,0],
  [1,29,406,3654,23751,118755,475020,1560780,4292145,10015005,20030010,34597290,51895935,67863915,77558760,77558760,67863915,51895935,34597290,20030010,10015005,4292145,1560780,475020,118755,23751,3654,406,29,1,0,0],
  [1,30,435,4060,27405,142506,593775,2035800,5852925,14307150,30045015,54627300,86493225,119759850,145422675,155117520,145422675,119759850,86493225,54627300,30045015,14307150,5852925,2035800,593775,142506,27405,4060,435,30,1,0],
  [1,31,465,4495,31465,169911,736281,2629575,7888725,20160075,44352165,84672315,141120525,206253075,265182525,300540195,300540195,265182525,206253075,141120525,84672315,44352165,20160075,7888725,2629575,736281,169911,31465,4495,465,31,1]]

def binT (n k : Nat) : Nat :=
  match Nat.blt n 32, Nat.blt k 32 with
  | true, true => lgetN (lgetNL BT n) k
  | _, _ => binom n k

theorem BT_ok : allLt 32 (fun n => allLt 32 (fun k => lgetN (lgetNL BT n) k == binom n k)) = true := by
  decide +kernel

theorem binT_eq (n k : Nat) : binT n k = binom n k := by
  unfold binT
  cases hn : Nat.blt n 32 <;> cases hk : Nat.blt k 32
  · rfl
  · rfl
  · rfl
  · have h1 : n < 32 := Nat.le_of_ble_eq_true hn
    have h2 : k < 32 := Nat.le_of_ble_eq_true hk
    exact Nat.eq_of_beq_eq_true (allLt_true (allLt_true BT_ok n h1) k h2)

/-! ## compositions -/

theorem compSum_cons (s : Nat) (ss : List Nat) (j : Nat) (G : List Nat → Int) :
    compSum (s :: ss) j G = isum (min s j) (fun z => (binom s z : Int) * compSum ss (j - z) (fun zs => G (z :: zs))) := rfl

theorem compSum_congr : ∀ (ss : List Nat) (j : Nat) {F G : List Nat → Int}, (∀ zs, F zs = G zs) → compSum ss j F = compSum ss j G := by
  intro ss j F G h
  have : F = G := funext h
  rw [this]

theorem compSum_mul : ∀ (ss : List Nat) (j : Nat) (c : Int) (F : List Nat → Int),
    compSum ss j (fun zs => c * F zs) = c * compSum ss j F
  | [], j, c, F => by
    simp only [compSum]; split <;> simp
  | s :: ss, j, c, F => by
    rw [compSum_cons, compSum_cons, ← isum_mul]
    apply isum_congr; intro z _
    rw [compSum_mul ss (j - z) c (fun zs => F (z :: zs))]
    rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm c]

theorem compSum_add : ∀ (ss : List Nat) (j : Nat) (F G : List Nat → Int),
    compSum ss j (fun zs => F zs + G zs) = compSum ss j F + compSum ss j G
  | [], j, F, G => by
    simp only [compSum]; split <;> simp
  | s :: ss, j, F, G => by
    rw [compSum_cons, compSum_cons, compSum_cons, ← isum_add]
    apply isum_congr; intro z _
    rw [compSum_add ss (j - z) (fun zs => F (z :: zs)) (fun zs => G (z :: zs)), Int.mul_add]

theorem compSum_zero (ss : List Nat) (j : Nat) : compSum ss j (fun _ => 0) = 0 := by
  have := compSum_mul ss j 0 (fun _ => 0)
  simp only [Int.zero_mul] at this
  exact this

theorem compSum_lsumf {α : Type} (ss : List Nat) (j : Nat) (l : List α) (F : α → List Nat → Int) :
    compSum ss j (fun zs => lsumf l (fun e => F e zs)) = lsumf l (fun e => compSum ss j (F e)) := by
  induction l with
  | nil => simp only [lsumf_nil]; exact compSum_zero ss j
  | cons a l ih =>
    simp only [lsumf_cons]
    rw [compSum_add, ih]

/-- the last part of a composition is forced -/
def cs1F (s j : Nat) (G : Nat → Int) : Int :=
  match Nat.ble j s with
  | true => Int.mul (Int.ofNat (binT s j)) (G j)
  | false => 0

theorem compSum_one (s j : Nat) (G : List Nat → Int) : compSum [s] j G = cs1F s j (fun z => G [z]) := by
  rw [compSum_cons]
  unfold cs1F
  by_cases hjs : j ≤ s
  · have hb : Nat.ble j s = true := Nat.ble_eq_true_of_le hjs
    rw [hb]
    show _ = Int.mul (Int.ofNat (binT s j)) (G [j])
    rw [i_mul, i_ofn, binT_eq, Nat.min_eq_right hjs]
    rw [isum_congr (g := fun z => if z = j then (binom s z : Int) * G [z] else 0)]
    · rw [isum_ind]; simp
    · intro z hz
      by_cases e : z = j
      · subst e; simp [compSum]
      · have : j - z ≠ 0 := by omega
        simp [compSum, this, e]
  · have hb : Nat.ble j s = false := by
      cases h : Nat.ble j s
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true h) hjs
    rw [hb]
    show _ = (0 : Int)
    rw [isum_congr (g := fun _ => 0), isum_zero]
    intro z hz
    have : z ≤ s := Nat.le_trans hz (Nat.min_le_left _ _)
    have : j - z ≠ 0 := by omega
    simp [compSum, this]

theorem cs_level (s : Nat) (ss : List Nat) (j : Nat) (G : List Nat → Int) (F : Nat → Int)
    (h : ∀ z, z ≤ min s j → compSum ss (j - z) (fun zs => G (z :: zs)) = F z) :
    compSum (s :: ss) j G = isumF (min s j) (fun z => Int.mul (Int.ofNat (binT s z)) (F z)) := by
  rw [compSum_cons, isumF_eq]
  apply isum_congr; intro z hz
  rw [h z hz, i_mul, i_ofn, binT_eq]

def cs4F (s0 s1 s2 s3 j : Nat) (G : Nat → Nat → Nat → Nat → Int) : Int :=
  isumF (min s0 j) (fun z0 => Int.mul (Int.ofNat (binT s0 z0)) (
   isumF (min s1 (j - z0)) (fun z1 => Int.mul (Int.ofNat (binT s1 z1)) (
    isumF (min s2 (j - z0 - z1)) (fun z2 => Int.mul (Int.ofNat (binT s2 z2))
      (cs1F s3 (j - z0 - z1 - z2) (fun z3 => G z0 z1 z2 z3)))))))

theorem cs4F_eq (s0 s1 s2 s3 j : Nat) (G : List Nat → Int) :
    compSum [s0, s1, s2, s3] j G = cs4F s0 s1 s2 s3 j (fun a b c d => G [a, b, c, d]) := by
  unfold cs4F
  apply cs_level; intro z0 _
  apply cs_level; intro z1 _
  apply cs_level; intro z2 _
  exact compSum_one _ _ _

/-! ## the pruned eight-cell sum -/

def omF (r q l : Nat) : Int :=
  match Nat.blt l r with
  | true => 0
  | false => match Nat.beq l r with
    | true => 1
    | false => Int.ofNat q

theorem omF_eq (r q l : Nat) : omF r q l = om r q l := by
  unfold omF om
  by_cases h1 : l < r
  · have : Nat.blt l r = true := Nat.ble_eq_true_of_le h1
    rw [this]; simp [h1]
  · have : Nat.blt l r = false := by
      cases h : Nat.blt l r
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true h) h1
    rw [this]
    by_cases h2 : l = r
    · subst h2; simp
    · have : Nat.beq l r = false := by
        cases h : Nat.beq l r
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) h2
      rw [this]; simp [h1, h2]

/-- the hole weight is zero below `r`: the inner sum is skipped -/
def pruneF (r q l : Nat) (X : Int) : Int :=
  match Nat.blt l r with
  | true => 0
  | false => Int.mul (omF r q l) X

theorem pruneF_eq (r q l : Nat) (X : Int) : pruneF r q l X = om r q l * X := by
  unfold pruneF
  rw [← omF_eq]
  cases h : Nat.blt l r
  · rfl
  · show (0 : Int) = omF r q l * X
    unfold omF; rw [h]; simp

def ps8F (s0 s1 s2 s3 s4 s5 s6 s7 j r q : Nat) (L : Nat → Nat → Nat → Nat → Int) : Int :=
  isumF (min s0 j) (fun z0 => Int.mul (Int.ofNat (binT s0 z0)) (
   isumF (min s1 (j - z0)) (fun z1 => Int.mul (Int.ofNat (binT s1 z1)) (
    isumF (min s2 (j - z0 - z1)) (fun z2 => Int.mul (Int.ofNat (binT s2 z2)) (
     isumF (min s3 (j - z0 - z1 - z2)) (fun z3 => Int.mul (Int.ofNat (binT s3 z3))
      (pruneF r q (z0 + z1 + z2 + z3) (cs4F s4 s5 s6 s7 (j - z0 - z1 - z2 - z3)
        (fun b0 b1 b2 b3 => L (z0 + b0) (z1 + b1) (z2 + b2) (z3 + b3)))))))))))

theorem ps8F_eq (s0 s1 s2 s3 s4 s5 s6 s7 j r q : Nat) (L : List Nat → Int) :
    compSum [s0, s1, s2, s3, s4, s5, s6, s7] j (fun y => om r q (zsum4 y) * L (fold8 y))
      = ps8F s0 s1 s2 s3 s4 s5 s6 s7 j r q (fun a b c d => L [a, b, c, d]) := by
  unfold ps8F
  apply cs_level; intro z0 _
  apply cs_level; intro z1 _
  apply cs_level; intro z2 _
  apply cs_level; intro z3 _
  rw [pruneF_eq]
  show compSum [s4, s5, s6, s7] (j - z0 - z1 - z2 - z3)
      (fun zs => om r q (z0 + z1 + z2 + z3) * L (fold8 (z0 :: z1 :: z2 :: z3 :: zs))) = _
  rw [compSum_mul, cs4F_eq]
  rfl

/-! ## the kernel recursion -/

def HzF : Nat → Nat → Nat → Nat → Nat → Int
  | 0, _, _, _, _ => 1
  | k+1, a, b, c, z => Int.mul 2 (Int.sub (Int.mul (Int.mul (Int.ofNat a) (Int.ofNat z)) (HzF k (a-1) b c (z-1)))
      (Int.mul (Int.mul (Int.ofNat b) (Int.ofNat c)) (HzF k a (b-1) (c-1) z)))

theorem HzF_eq : ∀ (k a b c z : Nat), HzF k a b c z = Hz k a b c z
  | 0, _, _, _, _ => rfl
  | k+1, a, b, c, z => by
    show Int.mul 2 (Int.sub (Int.mul (Int.mul (Int.ofNat a) (Int.ofNat z)) (HzF k (a-1) b c (z-1)))
      (Int.mul (Int.mul (Int.ofNat b) (Int.ofNat c)) (HzF k a (b-1) (c-1) z))) = Hz (k+1) a b c z
    rw [HzF_eq k, HzF_eq k]; rfl

/-! ## list sums -/

def lsumF {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | a :: l, f => Int.add (f a) (lsumF l f)

theorem lsumF_eq {α : Type} : ∀ (l : List α) (f : α → Int), lsumF l f = lsumf l f
  | [], _ => rfl
  | a :: l, f => by
    show Int.add (f a) (lsumF l f) = lsumf (a :: l) f
    rw [lsumF_eq l f, lsumf_cons]; rfl

theorem lsumf_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    lsumf l f * c = lsumf l (fun x => f x * c) := by
  rw [Int.mul_comm, ← lsumf_mul]; apply lsumf_congr; intro x _; exact Int.mul_comm _ _

/-! ## symmetric tables -/

/-- row `x` of `t` holds the entries `(x, x), (x, x+1), …, (x, lim)`; zero outside `[0, lim]²` -/
def tabG (t : List (List Int)) (lim x y : Nat) : Int :=
  match Nat.ble x lim, Nat.ble y lim with
  | true, true => match Nat.ble x y with
    | true => lgetI (lgetL t x) (y - x)
    | false => lgetI (lgetL t y) (x - y)
  | _, _ => 0

theorem ble_false {a b : Nat} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases e : Nat.ble a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true e) h

theorem tabG_out {t : List (List Int)} {lim x y : Nat} (h : ¬ (x ≤ lim ∧ y ≤ lim)) : tabG t lim x y = 0 := by
  unfold tabG
  by_cases hx : x ≤ lim
  · have hy : ¬ y ≤ lim := fun hy => h ⟨hx, hy⟩
    rw [Nat.ble_eq_true_of_le hx, ble_false hy]
  · rw [ble_false hx]

theorem tabG_le {t : List (List Int)} {lim x y : Nat} (hy : y ≤ lim) (hxy : x ≤ y) :
    tabG t lim x y = lgetI (lgetL t x) (y - x) := by
  unfold tabG
  rw [Nat.ble_eq_true_of_le (Nat.le_trans hxy hy), Nat.ble_eq_true_of_le hy, Nat.ble_eq_true_of_le hxy]

theorem tabG_symm (t : List (List Int)) (lim x y : Nat) : tabG t lim x y = tabG t lim y x := by
  by_cases h : x ≤ lim ∧ y ≤ lim
  · rcases Nat.le_total x y with hxy | hxy
    · by_cases e : x = y
      · subst e; rfl
      · rw [tabG_le h.2 hxy]
        unfold tabG
        rw [Nat.ble_eq_true_of_le h.2, Nat.ble_eq_true_of_le h.1, ble_false (by omega : ¬ y ≤ x)]
    · by_cases e : x = y
      · subst e; rfl
      · rw [tabG_le h.1 hxy]
        unfold tabG
        rw [Nat.ble_eq_true_of_le h.1, Nat.ble_eq_true_of_le h.2, ble_false (by omega : ¬ x ≤ y)]
  · rw [tabG_out h, tabG_out (fun h' => h ⟨h'.2, h'.1⟩)]

/-- a check over the triangle `x ≤ y ≤ lim` -/
def triChk (lim : Nat) (P : Nat → Nat → Bool) : Bool :=
  allLt (lim + 1) (fun x => allLt (lim + 1 - x) (fun d => P x (x + d)))

theorem triChk_sound {lim : Nat} {P : Nat → Nat → Bool} (h : triChk lim P = true) :
    ∀ x y, x ≤ y → y ≤ lim → P x y = true := by
  intro x y hxy hy
  have := allLt_true (allLt_true h x (by omega)) (y - x) (by omega)
  have e : x + (y - x) = y := by omega
  rw [e] at this; exact this

/-! ## Gram sums of vectors given on a support -/

def memN (x : Nat) : List Nat → Bool
  | [] => false
  | r :: rs => Nat.beq x r || memN x rs

def vatF : List Nat → List Int → Nat → Int
  | r :: rs, a :: as, x => match Nat.beq x r with
    | true => a
    | false => vatF rs as x
  | _, _, _ => 0

theorem vatF_out : ∀ (rows : List Nat) (v : List Int) (x : Nat), memN x rows = false → vatF rows v x = 0
  | [], _, _, _ => by cases ‹List Int› <;> rfl
  | r :: rs, [], _, _ => rfl
  | r :: rs, a :: as, x, h => by
    simp only [memN, Bool.or_eq_false_iff] at h
    show (match Nat.beq x r with | true => a | false => vatF rs as x) = 0
    rw [h.1]; exact vatF_out rs as x h.2

theorem memN_out {x : Nat} : ∀ {rows : List Nat} {lim : Nat}, rows.all (fun r => Nat.ble r lim) = true → lim < x →
    memN x rows = false
  | [], _, _, _ => rfl
  | r :: rs, lim, h, hx => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hr := Nat.le_of_ble_eq_true h.1
    have : Nat.beq x r = false := by
      cases e : Nat.beq x r
      · rfl
      · have := Nat.eq_of_beq_eq_true e; omega
    simp only [memN, this, Bool.false_or]
    exact memN_out h.2 hx

end TripleSum
