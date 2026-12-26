import WeightBound.Code
/-!
# WeightBound.Finish

Orbit compression of a code-triple sum and the final inequality.
-/
namespace TripleSum

theorem orbit_sum {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (O : List (T4 × List T4))
    (hO : ∀ e ∈ O, orbOK e = true) (hnd : (O.map Prod.fst).Nodup)
    (hcl : ∀ τ, admT n w δ τ = true → key τ ∈ O.map Prod.fst) (c : T4 → Int) :
    S3 n χ (fun Z X Y => c (typ n Z X Y)) = lsumf O (fun e => lsumf e.2 c * Ncnt n χ e.1) := by
  have hO' : ∀ e ∈ O, e.2.Nodup ∧ (∀ σ ∈ e.2, σ ∈ perm6 e.1) ∧ (∀ σ ∈ perm6 e.1, σ ∈ e.2) ∧ key e.1 = e.1 := by
    intro e he
    have := hO e he
    simp only [orbOK, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  have pt : ∀ Z X Y, χ Z = true → χ X = true → χ Y = true →
      c (typ n Z X Y) = lsumf O (fun e => lsumf e.2 (fun σ => if typ n Z X Y = σ then c σ else 0)) := by
    intro Z X Y hZ hX hY
    have hadm := (venn_code hC hZ hX hY).1
    let τ := typ n Z X Y
    symm
    apply lsumf_unique Prod.fst (key τ) _ (c τ) O hnd (hcl τ hadm)
    · intro e he hk
      obtain ⟨h1, _, h3, _⟩ := hO' e he
      have hm : τ ∈ e.2 := h3 τ (by rw [hk]; exact mem_perm6_key τ)
      exact lsumf_ind h1 hm c
    · intro e he hk
      obtain ⟨_, h2, _, h4⟩ := hO' e he
      apply lsumf_eq_zero; intro σ hσ
      have : τ ≠ σ := by
        intro e'; apply hk
        rw [← e'] at hσ
        have := key_perm6 (h2 τ hσ); rw [h4] at this; exact this.symm
      simp [τ] at this ⊢; intro h; exact absurd h this
  rw [S3_congr pt, S3_lsumf]
  apply lsumf_congr; intro e he
  rw [S3_lsumf]
  have : ∀ σ ∈ e.2, S3 n χ (fun Z X Y => if typ n Z X Y = σ then c σ else 0) = c σ * Ncnt n χ e.1 := by
    intro σ hσ
    obtain ⟨_, h2, _, _⟩ := hO' e he
    rw [← N_perm6 hC (h2 σ hσ)]
    unfold Ncnt; rw [← S3_mul]
    apply S3_congr; intro Z X Y _ _ _
    split <;> simp_all
  rw [lsumf_congr this]
  rw [show (fun σ => c σ * Ncnt n χ e.1) = fun σ => Ncnt n χ e.1 * c σ from funext (fun σ => Int.mul_comm _ _)]
  rw [lsumf_mul, Int.mul_comm]

/-! ## final inequality -/

structure FE where
  u : T4
  cl : List T4
  A : Int
  i : Nat
  f : Nat
  σ : T4

def feOK (n w : Nat) (e : FE) : Bool :=
  (decide (e.u = pairU w e.i) && e.f == 1) || (decide (e.A ≤ 0) && e.f == 0) ||
  (decide (0 ≤ e.A) && decide (e.σ ∈ perm6 e.u) && e.σ.a == e.i && e.f == prodB (cellsZX n w e.i) (patL w e.σ))

theorem fe_bound {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (e : FE) (h : feOK n w e = true) :
    e.A * Ncnt n χ e.u ≤ e.A * e.f * Pc n χ e.i := by
  simp only [feOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · rw [h1, N_pair hC, h2]; simp
  · rw [h2]
    have h3 := Int.mul_nonpos_of_nonpos_of_nonneg h1 (Ncnt_nonneg n χ e.u)
    simpa using h3
  · have hl := lift_bound hC e.σ
    rw [N_perm6 hC h2, h3, ← h4] at hl
    rw [Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_left hl h1

theorem lsum_regroup {α : Type} (E : List α) (sh : List Nat) (hnd : sh.Nodup) (ix : α → Nat) (hix : ∀ e ∈ E, ix e ∈ sh)
    (g : α → Int) (P : Nat → Int) :
    lsumf E (fun e => g e * P (ix e)) = lsumf sh (fun i => lsumf E (fun e => if ix e = i then g e else 0) * P i) := by
  have : ∀ i, lsumf E (fun e => if ix e = i then g e else 0) * P i = lsumf E (fun e => if ix e = i then g e * P i else 0) := by
    intro i; rw [Int.mul_comm, ← lsumf_mul]; apply lsumf_congr; intro e _; split <;> simp [Int.mul_comm]
  rw [lsumf_congr (fun i _ => this i), lsumf_comm]
  apply lsumf_congr; intro e he
  rw [lsumf_congr (g := fun i => if ix e = i then g e * P (ix e) else 0) (fun i _ => by split <;> simp_all)]
  rw [show (fun i => if ix e = i then g e * P (ix e) else 0) = (fun i => if ix e = i then (fun _ => g e * P (ix e)) i else 0) from rfl]
  rw [lsumf_ind hnd (hix e he)]

theorem lsum_neg_of_pos (l : List Nat) (P r : Nat → Int) (hP : ∀ i ∈ l, 0 ≤ P i) (hr : ∀ i ∈ l, r i < 0)
    (hs : 0 < lsumf l P) : lsumf l (fun i => P i * r i) < 0 := by
  induction l with
  | nil => simp [lsumf_nil] at hs
  | cons a l ih =>
    rw [lsumf_cons] at hs ⊢
    have hPa := hP a List.mem_cons_self
    have hra := hr a List.mem_cons_self
    have hrest : lsumf l (fun i => P i * r i) ≤ 0 := by
      have : 0 ≤ lsumf l (fun i => P i * -r i) := lsumf_nonneg (fun i hi =>
        Int.mul_nonneg (hP i (List.mem_cons_of_mem _ hi)) (by have := hr i (List.mem_cons_of_mem _ hi); omega))
      have e : lsumf l (fun i => P i * -r i) = - lsumf l (fun i => P i * r i) := by
        rw [← Int.neg_one_mul, ← lsumf_mul]; apply lsumf_congr; intro i _; rw [Int.mul_neg, Int.neg_one_mul]
      omega
    by_cases h0 : P a = 0
    · rw [h0, Int.zero_mul, Int.zero_add]
      exact ih (fun i hi => hP i (List.mem_cons_of_mem _ hi)) (fun i hi => hr i (List.mem_cons_of_mem _ hi)) (by omega)
    · have : P a * r a < 0 := Int.mul_neg_of_pos_of_neg (by omega) hra
      omega

/-- the final contradiction from the shell inequalities -/
theorem finish_neg {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (E : List FE) (rest : List Nat) (T : Int)
    (hnd : (0 :: rest).Nodup) (hsh : ∀ a, isShell δ w a = true → a ∈ 0 :: rest)
    (hcard : card n χ = T) (hT : 2 ≤ T)
    (hfe : ∀ e ∈ E, feOK n w e = true) (hix : ∀ e ∈ E, e.i ∈ 0 :: rest)
    (hrow : ∀ i ∈ rest, lsumf E (fun e => if e.i = 0 then e.A * e.f else 0)
        + (T - 1) * lsumf E (fun e => if e.i = i then e.A * e.f else 0) < 0) :
    lsumf E (fun e => e.A * Ncnt n χ e.u) < 0 := by
  have h1 : lsumf E (fun e => e.A * Ncnt n χ e.u) ≤ lsumf E (fun e => (e.A * e.f) * Pc n χ e.i) :=
    lsumf_le (fun e he => fe_bound hC e (hfe e he))
  rw [lsum_regroup E (0 :: rest) hnd FE.i hix (fun e => e.A * e.f) (Pc n χ)] at h1
  let B : Nat → Int := fun i => lsumf E (fun e => if e.i = i then e.A * e.f else 0)
  have hsum := Pc_sum hC (0 :: rest) hnd hsh
  rw [lsumf_cons, Pc_zero hC, hcard] at hsum
  rw [lsumf_cons, Pc_zero hC, hcard] at h1
  have hrestP : lsumf rest (fun i => Pc n χ i) = T * (T - 1) := by
    have : T * T = T * (T - 1) + T := by rw [Int.mul_sub, Int.mul_one]; omega
    omega
  -- (T-1) * total = Σ_{rest} P_i (B 0 + (T-1) B i)
  have key : (T - 1) * (B 0 * T + lsumf rest (fun i => B i * Pc n χ i))
      = lsumf rest (fun i => Pc n χ i * (B 0 + (T - 1) * B i)) := by
    have e1 : lsumf rest (fun i => Pc n χ i * (B 0 + (T - 1) * B i))
        = B 0 * lsumf rest (fun i => Pc n χ i) + (T - 1) * lsumf rest (fun i => B i * Pc n χ i) := by
      rw [← lsumf_mul, ← lsumf_mul, ← lsumf_add]; apply lsumf_congr; intro i _
      simp only [Int.mul_add, Int.mul_comm, Int.mul_left_comm]
    rw [e1, hrestP, Int.mul_add]
    simp only [Int.mul_comm, Int.mul_left_comm]
    rw [Int.mul_assoc]
  have hneg : lsumf rest (fun i => Pc n χ i * (B 0 + (T - 1) * B i)) < 0 := by
    apply lsum_neg_of_pos rest (Pc n χ) _ (fun i _ => Pc_nonneg n χ i) (fun i hi => hrow i hi)
    rw [hrestP]; exact Int.mul_pos (by omega) (by omega)
  rw [← key] at hneg
  have hpos : 0 < T - 1 := by omega
  have : B 0 * T + lsumf rest (fun i => B i * Pc n χ i) < 0 := by
    rcases Int.lt_or_le (B 0 * T + lsumf rest (fun i => B i * Pc n χ i)) 0 with h | h
    · exact h
    · have := Int.mul_nonneg (Int.le_of_lt hpos) h; omega
  exact Int.lt_of_le_of_lt h1 this

end TripleSum
