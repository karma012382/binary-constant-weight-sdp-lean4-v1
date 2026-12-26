import WeightBound.SSum
/-!
# WeightBound.Kern

The pair kernel `Kp n k S X Y`: the sum over ordered `k`-tuples of disjoint ordered
position pairs in `S` of the products of bit differences of `X` and of `Y`.
It is positive semidefinite (`psd_KK`) and equals `Hz k` of the four cell counts (`Kp_eq`).
-/
namespace TripleSum

theorem sq_nonneg' (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := Int.neg_nonneg_of_nonpos h
    have := Int.mul_nonneg h' h'
    rwa [Int.neg_mul_neg] at this

def bI (b : Bool) : Int := if b then 1 else 0
def dif (X : Word) (p q : Nat) : Int := bI (X p) - bI (X q)
def rm (S : Nat → Bool) (p q : Nat) : Nat → Bool := fun x => S x && x != p && x != q

def Kp (n : Nat) : Nat → (Nat → Bool) → Word → Word → Int
  | 0, _, _, _ => 1
  | k+1, S, X, Y => psum n (fun p => psum n (fun q =>
      if (S p && S q && p != q) = true then dif X p q * dif Y p q * Kp n k (rm S p q) X Y else 0))

/-- closed recursion: arguments (neither, Y only, X only, both) -/
def Hz : Nat → Nat → Nat → Nat → Nat → Int
  | 0, _, _, _, _ => 1
  | k+1, a, b, c, z => 2 * ((a:Int) * z * Hz k (a-1) b c (z-1) - (b:Int) * c * Hz k a (b-1) (c-1) z)

theorem psum_mul_right (n : Nat) (f : Nat → Int) (c : Int) : psum n f * c = psum n (fun p => f p * c) := by
  rw [Int.mul_comm, ← psum_mul]; apply psum_congr; intro p _; rw [Int.mul_comm]

theorem psum_sub (n : Nat) (f g : Nat → Int) : psum n (fun p => f p - g p) = psum n f - psum n g := by
  have h := psum_add n f (fun p => - g p)
  have h2 := psum_mul n (-1) g
  simp only [Int.neg_one_mul] at h2
  rw [h2] at h
  simp only [Int.sub_eq_add_neg]; exact h

/-! ## positive semidefinite kernels -/

def QF (n : Nat) (a : Word → Int) (K : Word → Word → Int) : Int :=
  ssum n (fun X => ssum n (fun Y => a X * a Y * K X Y))

def PSDk (n : Nat) (K : Word → Word → Int) : Prop := ∀ a, 0 ≤ QF n a K

theorem psd_one (n : Nat) : PSDk n (fun _ _ => 1) := by
  intro a
  unfold QF
  have : ∀ X, ssum n (fun Y => a X * a Y * 1) = a X * ssum n a := by
    intro X; rw [← ssum_mul]; apply ssum_congr; intro Y _; rw [Int.mul_one]
  rw [ssum_congr (fun X _ => this X)]
  have h2 : ssum n (fun X => a X * ssum n a) = ssum n a * ssum n a := by
    rw [← ssum_mul]; apply ssum_congr; intro X _; rw [Int.mul_comm]
  rw [h2]; exact sq_nonneg' _

theorem psd_psum (n m : Nat) (f : Nat → Word → Int) (K' : Nat → Word → Word → Int)
    (h : ∀ p, p < m → PSDk n (K' p)) :
    PSDk n (fun X Y => psum m (fun p => f p X * f p Y * K' p X Y)) := by
  intro a
  unfold QF
  have e : ∀ X, ssum n (fun Y => a X * a Y * psum m (fun p => f p X * f p Y * K' p X Y))
      = psum m (fun p => ssum n (fun Y => (a X * f p X) * (a Y * f p Y) * K' p X Y)) := by
    intro X
    rw [← ssum_psum]; apply ssum_congr; intro Y _
    rw [← psum_mul]; apply psum_congr; intro p _
    simp only [Int.mul_assoc, Int.mul_left_comm]
  rw [ssum_congr (fun X _ => e X), ssum_psum]
  apply psum_nonneg; intro p hp
  exact h p hp (fun X => a X * f p X)

theorem psd_lsum {α : Type} (n : Nat) (l : List α) (f : α → Word → Int) (K : Word → Word → Int)
    (h : PSDk n K) : 0 ≤ ssum n (fun X => ssum n (fun Y => lsumf l (fun r => f r X * f r Y) * K X Y)) := by
  have e : ∀ X, ssum n (fun Y => lsumf l (fun r => f r X * f r Y) * K X Y)
      = lsumf l (fun r => ssum n (fun Y => f r X * f r Y * K X Y)) := by
    intro X
    rw [← ssum_lsumf]; apply ssum_congr; intro Y _
    rw [Int.mul_comm, ← lsumf_mul]; apply lsumf_congr; intro r _
    rw [Int.mul_comm]
  rw [ssum_congr (fun X _ => e X), ssum_lsumf]
  apply lsumf_nonneg; intro r _
  exact h (f r)

/-- the pair kernel times a positive semidefinite kernel is positive semidefinite -/
theorem psd_Kp (n : Nat) : ∀ (k : Nat) (S : Nat → Bool) (K0 : Word → Word → Int), PSDk n K0 →
    PSDk n (fun X Y => Kp n k S X Y * K0 X Y)
  | 0, S, K0, h => by
    intro a; have := h a; unfold QF at *
    simpa [Kp] using this
  | k+1, S, K0, h => by
    have ih : ∀ p q, PSDk n (fun X Y => Kp n k (rm S p q) X Y * K0 X Y) :=
      fun p q => psd_Kp n k (rm S p q) K0 h
    let g : Nat → Nat → Word → Int := fun p q X => if (S p && S q && p != q) = true then dif X p q else 0
    have e : (fun X Y => Kp n (k+1) S X Y * K0 X Y) = fun X Y => psum n (fun p =>
        (fun _ => (1:Int)) X * (fun _ => (1:Int)) Y * psum n (fun q => g p q X * g p q Y * (Kp n k (rm S p q) X Y * K0 X Y))) := by
      funext X Y
      simp only [Kp, Int.one_mul]
      rw [psum_mul_right]; apply psum_congr; intro p _
      rw [psum_mul_right]; apply psum_congr; intro q _
      simp only [g]
      by_cases c : (S p && S q && p != q) = true
      · simp only [c, ite_true, Int.mul_assoc]
      · simp only [c]; simp
    rw [e]
    apply psd_psum n n (fun _ _ => 1) _ (fun p _ => ?_)
    exact psd_psum n n (g p) _ (fun q _ => ih p q)

theorem psd_KK (n k h : Nat) (S S' : Nat → Bool) : PSDk n (fun X Y => Kp n k S X Y * (Kp n h S' X Y * 1)) :=
  psd_Kp n k S _ (psd_Kp n h S' _ (psd_one n))

/-! ## closed form -/

theorem cnt_rm1 {n : Nat} {p : Nat} (hp : p < n) (f : Nat → Bool) :
    cnt n (fun x => f x && x != p) + (if f p then 1 else 0) = cnt n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [cnt_succ, cnt_succ]
    by_cases e : p = n
    · subst e
      have : cnt p (fun x => f x && x != p) = cnt p f := cnt_congr (fun x hx => by
        have : x ≠ p := by omega
        simp [this])
      rw [this]; simp
    · have := ih (by omega)
      have e2 : (f n && n != p) = f n := by
        have : n ≠ p := fun h => e h.symm
        simp [this]
      rw [e2]; omega

/-- count of a cell after removing two distinct points -/
theorem cnt_rm2 {n p q : Nat} (hp : p < n) (hq : q < n) (hpq : p ≠ q) (S g : Nat → Bool) :
    cnt n (fun x => rm S p q x && g x) + (if (S p && g p) = true then 1 else 0) + (if (S q && g q) = true then 1 else 0)
      = cnt n (fun x => S x && g x) := by
  have h1 := cnt_rm1 hp (fun x => S x && g x)
  have h2 := cnt_rm1 hq (fun x => (S x && g x) && x != p)
  have e1 : (fun x => rm S p q x && g x) = (fun x => (S x && g x && x != p) && x != q) := by
    funext x; simp only [rm]; cases S x <;> cases g x <;> simp
  have e2 : ((S q && g q) && q != p) = (S q && g q) := by
    have : q ≠ p := fun h => hpq h.symm
    simp [this]
  rw [e1]; rw [e2] at h2
  simp only [Bool.and_assoc] at *
  omega

theorem cnt_rm2' {n p q : Nat} (hp : p < n) (hq : q < n) (hpq : p ≠ q) (S g : Nat → Bool) :
    cnt n (fun x => rm S p q x && g x)
      = cnt n (fun x => S x && g x) - (if (S p && g p) = true then 1 else 0) - (if (S q && g q) = true then 1 else 0) := by
  have := cnt_rm2 hp hq hpq S g; omega

def cA (n : Nat) (S : Nat → Bool) (X Y : Word) : Nat := cnt n (fun x => S x && (!X x && !Y x))
def cB (n : Nat) (S : Nat → Bool) (X Y : Word) : Nat := cnt n (fun x => S x && (!X x && Y x))
def cC (n : Nat) (S : Nat → Bool) (X Y : Word) : Nat := cnt n (fun x => S x && (X x && !Y x))
def cZ (n : Nat) (S : Nat → Bool) (X Y : Word) : Nat := cnt n (fun x => S x && (X x && Y x))

theorem psum_cell2 (n : Nat) (f g : Nat → Bool) (c : Int) :
    psum n (fun p => psum n (fun q => if (f p && g q) = true then c else 0)) = (cnt n f : Int) * cnt n g * c := by
  have : ∀ p, psum n (fun q => if (f p && g q) = true then c else 0) = (if f p then 1 else 0) * ((cnt n g : Int) * c) := by
    intro p
    cases hf : f p
    · simp only [Bool.false_and]; simp; exact psum_zero n
    · simp only [Bool.true_and, ite_true, Int.one_mul]
      rw [← psum_cnt, Int.mul_comm, ← psum_mul]; apply psum_congr; intro q _
      cases g q <;> simp
  rw [psum_congr (fun p _ => this p)]
  rw [show (fun p => (if f p = true then (1:Int) else 0) * ((cnt n g : Int) * c)) = fun p => ((cnt n g : Int) * c) * (if f p = true then 1 else 0) from by
    funext p; rw [Int.mul_comm]]
  rw [psum_mul, psum_cnt]; simp only [Int.mul_comm, Int.mul_left_comm]

theorem Kp_eq (n : Nat) (X Y : Word) : ∀ (k : Nat) (S : Nat → Bool),
    Kp n k S X Y = Hz k (cA n S X Y) (cB n S X Y) (cC n S X Y) (cZ n S X Y)
  | 0, _ => rfl
  | k+1, S => by
    simp only [Kp]
    let h1 := Hz k (cA n S X Y - 1) (cB n S X Y) (cC n S X Y) (cZ n S X Y - 1)
    let h2 := Hz k (cA n S X Y) (cB n S X Y - 1) (cC n S X Y - 1) (cZ n S X Y)
    have pt : ∀ p q, p < n → q < n →
        (if (S p && S q && p != q) = true then dif X p q * dif Y p q * Kp n k (rm S p q) X Y else 0)
        = (if (S p && (X p && Y p) && (S q && (!X q && !Y q))) = true then h1 else 0)
        + (if (S p && (!X p && !Y p) && (S q && (X q && Y q))) = true then h1 else 0)
        - (if (S p && (X p && !Y p) && (S q && (!X q && Y q))) = true then h2 else 0)
        - (if (S p && (!X p && Y p) && (S q && (X q && !Y q))) = true then h2 else 0) := by
      intro p q hp hq
      rw [Kp_eq n X Y k (rm S p q)]
      by_cases hpq : p = q
      · subst hpq
        cases X p <;> cases Y p <;> cases S p <;> simp <;> omega
      · have hne : (p != q) = true := by simp [hpq]
        simp only [cA, cB, cC, cZ]
        rw [cnt_rm2' hp hq hpq S (fun x => !X x && !Y x), cnt_rm2' hp hq hpq S (fun x => !X x && Y x),
          cnt_rm2' hp hq hpq S (fun x => X x && !Y x), cnt_rm2' hp hq hpq S (fun x => X x && Y x)]
        simp only [h1, h2, cA, cB, cC, cZ, dif, bI]
        cases hSp : S p <;> cases hSq : S q <;> cases hXp : X p <;> cases hYp : Y p <;> cases hXq : X q <;> cases hYq : Y q <;>
          simp [hne]
    rw [psum_congr (fun p hp => psum_congr (fun q hq => pt p q hp hq))]
    have sp : ∀ p, psum n (fun q =>
        (if (S p && (X p && Y p) && (S q && (!X q && !Y q))) = true then h1 else 0)
        + (if (S p && (!X p && !Y p) && (S q && (X q && Y q))) = true then h1 else 0)
        - (if (S p && (X p && !Y p) && (S q && (!X q && Y q))) = true then h2 else 0)
        - (if (S p && (!X p && Y p) && (S q && (X q && !Y q))) = true then h2 else 0))
        = psum n (fun q => (if (S p && (X p && Y p) && (S q && (!X q && !Y q))) = true then h1 else 0))
        + psum n (fun q => (if (S p && (!X p && !Y p) && (S q && (X q && Y q))) = true then h1 else 0))
        - psum n (fun q => (if (S p && (X p && !Y p) && (S q && (!X q && Y q))) = true then h2 else 0))
        - psum n (fun q => (if (S p && (!X p && Y p) && (S q && (X q && !Y q))) = true then h2 else 0)) := by
      intro p; rw [psum_sub, psum_sub, psum_add]
    rw [psum_congr (fun p _ => sp p), psum_sub, psum_sub, psum_add]
    rw [psum_cell2 n (fun p => S p && (X p && Y p)) (fun q => S q && (!X q && !Y q)),
        psum_cell2 n (fun p => S p && (!X p && !Y p)) (fun q => S q && (X q && Y q)),
        psum_cell2 n (fun p => S p && (X p && !Y p)) (fun q => S q && (!X q && Y q)),
        psum_cell2 n (fun p => S p && (!X p && Y p)) (fun q => S q && (X q && !Y q))]
    simp only [Hz, h1, h2, cA, cB, cC, cZ]
    grind

end TripleSum
