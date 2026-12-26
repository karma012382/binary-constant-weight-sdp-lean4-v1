import WeightBound.Cap
/-!
# WeightBound.PartsR

Local rows: grouped pattern counts (`merge`/`local`), point-weighted grouped counts, and the shell
rows of the KKT type.  Every bound comes from a region family and a checked cap certificate.
-/
namespace TripleSum

/-! ## cap certificates -/

inductive CapCert where
  | plot (M : Nat)
  | del (i b : Nat) (c : CapCert)

def capChk (d : Nat) : List (Nat × Nat) → CapCert → Bool
  | A, .plot M => decide (1 ≤ M) && decide (plotD M A < (d : Int) * (M * (M - 1)))
  | A, .del i b c => decide (i < A.length) && decide (b ≤ 1) && decide (0 < delDiv (rget A i).1 (rget A i).2 b) &&
      capChk d (rset A i ((rget A i).1 - 1, (rget A i).2 - b)) c

def capVal : List (Nat × Nat) → CapCert → Nat
  | _, .plot M => M - 1
  | A, .del i b c => (rget A i).1 * capVal (rset A i ((rget A i).1 - 1, (rget A i).2 - b)) c / delDiv (rget A i).1 (rget A i).2 b

theorem cap_sound (d : Nat) : ∀ (c : CapCert) (A : List (Nat × Nat)), capChk d A c = true → CapOK d A (capVal A c)
  | .plot M, A, h => by
    simp only [capChk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact cap_plot h.1 h.2
  | .del i b c, A, h => by
    simp only [capChk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact cap_del h1 rfl h2 h3 (cap_sound d c _ h4)

/-! ## grouping of the four cells -/

def allLt : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k+1, f => allLt k f && f k

theorem allLt_true : ∀ {k : Nat} {f : Nat → Bool}, allLt k f = true → ∀ g, g < k → f g = true
  | 0, _, _, g, hg => absurd hg (Nat.not_lt_zero _)
  | k+1, f, h, g, hg => by
    simp only [allLt, Bool.and_eq_true] at h
    by_cases e : g = k
    · subst e; exact h.2
    · exact allLt_true h.1 g (by omega)

def gsum : List Nat → List Nat → Nat → Nat
  | t :: ms, z :: zs, g => (if t = g then z else 0) + gsum ms zs g
  | _, _, _ => 0

def grpEq (m x pat : List Nat) : Bool := allLt x.length (fun g => gsum m pat g == x.getD g 0)

def regOK (m P x : List Nat) (A : List (Nat × Nat)) : Bool :=
  (A.length == x.length) && allLt A.length (fun g => ((rget A g).1 == gsum m P g) && ((rget A g).2 == x.getD g 0))
    && allLt m.length (fun t => decide (m.getD t 0 < A.length))

theorem comps4_eq (n : Nat) (cls : Nat → Nat) (Y : Word) :
    comps n 4 cls Y = [cnt n (fun p => Y p && (cls p == 0)), cnt n (fun p => Y p && (cls p == 1)),
      cnt n (fun p => Y p && (cls p == 2)), cnt n (fun p => Y p && (cls p == 3))] := rfl

theorem comps4_getD (n : Nat) (cls : Nat → Nat) (Y : Word) {h : Nat} (hh : h < 4) :
    (comps n 4 cls Y).getD h 0 = cnt n (fun p => Y p && (cls p == h)) := by
  rw [comps4_eq]; rcases h with _ | _ | _ | _ | h
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

theorem cnt_and_beq (n : Nat) (f : Nat → Bool) (t g : Nat) :
    cnt n (fun p => f p && (t == g)) = if t = g then cnt n f else 0 := by
  by_cases h : t = g
  · subst h; simp
  · have : (t == g) = false := by simp [h]
    simp only [this, Bool.and_false, h, ite_false]; exact cnt_false n

theorem cnt_grp (n : Nat) (cls : Nat → Nat) (hcls : ∀ p, cls p < 4) (Y : Word) (m0 m1 m2 m3 g : Nat) :
    cnt n (fun p => Y p && ([m0, m1, m2, m3].getD (cls p) 0 == g)) = gsum [m0, m1, m2, m3] (comps n 4 cls Y) g := by
  rw [comps4_eq]
  simp only [gsum]
  rw [cnt_lin n _ [fun p => Y p && (cls p == 0) && (m0 == g), fun p => Y p && (cls p == 1) && (m1 == g),
    fun p => Y p && (cls p == 2) && (m2 == g), fun p => Y p && (cls p == 3) && (m3 == g)] (fun p => by
      simp only [List.map, nsumL]
      have h := hcls p
      generalize cls p = c at *
      cases Y p <;> rcases c with _ | _ | _ | _ | c <;> simp [bv] <;> omega)]
  simp only [List.map, nsumL]
  rw [cnt_and_beq n (fun p => Y p && (cls p == 0)), cnt_and_beq n (fun p => Y p && (cls p == 1)),
    cnt_and_beq n (fun p => Y p && (cls p == 2)), cnt_and_beq n (fun p => Y p && (cls p == 3))]

theorem patL_comps {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {Z X Y : Word}
    (hZ : χ Z = true) (hX : χ X = true) (hY : χ Y = true) : patL w (typ n Z X Y) = comps n 4 (clsZX Z X) Y := by
  obtain ⟨_, e1, _, e3, _, e5, _, e7, _⟩ := venn_code hC hZ hX hY
  rw [comps_ZX]; simp only [patL]; rw [e1, e3, e5, e7]

theorem code_dst {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {Y Y' : Word}
    (hY : χ Y = true) (hY' : χ Y' = true) (hne : Y ≠ Y') : 2 * δ ≤ dst n Y Y' := by
  have hw : cnt n Y = cnt n Y' := by rw [hC.weight Y hY, hC.weight Y' hY']
  rw [dst_eq_hd hw]
  have h1 := hC.dist Y Y' hY hY' hne
  have h2 := hd_comm hw
  omega

theorem local_fam {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {Z X : Word} (hZ : χ Z = true) (hX : χ X = true)
    (m0 m1 m2 m3 : Nat) (x : List Nat) (A : List (Nat × Nat))
    (hreg : regOK [m0, m1, m2, m3] (cellsZX n w (hd n Z X)) x A = true) :
    RegFam (2 * δ) n A (fun p => [m0, m1, m2, m3].getD (clsZX Z X p) 0)
      (fun Y => χ Y && grpEq [m0, m1, m2, m3] x (comps n 4 (clsZX Z X) Y)) := by
  simp only [regOK, Bool.and_eq_true, beq_iff_eq] at hreg
  obtain ⟨⟨hlen, hent⟩, hm⟩ := hreg
  have hent' := allLt_true hent
  have hm' := allLt_true hm
  have hlt : ∀ p, [m0, m1, m2, m3].getD (clsZX Z X p) 0 < A.length := by
    intro p
    have := hm' (clsZX Z X p) (by have := clsZX_lt Z X p; simp; omega)
    simpa using this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg
    have := cnt_grp n (clsZX Z X) (clsZX_lt Z X) (fun _ => true) m0 m1 m2 m3 g
    have hs : comps n 4 (clsZX Z X) (fun _ => true) = sizes n 4 (clsZX Z X) := rfl
    rw [hs, sizes_ZX hC hZ hX] at this
    have e := hent' g hg; simp only [Bool.and_eq_true, beq_iff_eq] at e
    rw [e.1]; exact this
  · intro Y _ hY g hg
    simp only [Bool.and_eq_true] at hY
    have := cnt_grp n (clsZX Z X) (clsZX_lt Z X) Y m0 m1 m2 m3 g
    have hg' := allLt_true hY.2 g (by omega)
    simp only [beq_iff_eq] at hg'
    have e := hent' g hg; simp only [Bool.and_eq_true, beq_iff_eq] at e
    rw [e.2, ← hg', ← this]
  · intro Y Y' _ _ _ _ x' _ hL; exact absurd hL (by have := hlt x'; omega)
  · intro Y Y' _ _ hY hY' hne; simp only [Bool.and_eq_true] at hY hY'; exact code_dst hC hY.1 hY'.1 hne

theorem local_count {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {Z X : Word} (hZ : χ Z = true) (hX : χ X = true)
    (m0 m1 m2 m3 : Nat) (x : List Nat) (A : List (Nat × Nat)) (v : Nat)
    (hreg : regOK [m0, m1, m2, m3] (cellsZX n w (hd n Z X)) x A = true) (hcap : CapOK (2 * δ) A v) :
    S1 n χ (fun Y => if grpEq [m0, m1, m2, m3] x (patL w (typ n Z X Y)) = true then 1 else 0) ≤ v := by
  have e : S1 n χ (fun Y => if grpEq [m0, m1, m2, m3] x (patL w (typ n Z X Y)) = true then (1:Int) else 0)
      = fcount n (fun Y => χ Y && grpEq [m0, m1, m2, m3] x (comps n 4 (clsZX Z X) Y)) := by
    unfold S1 fcount; apply ssum_congr; intro Y _; dsimp only
    by_cases hY : χ Y = true
    · rw [patL_comps hC hZ hX hY]; simp [hY]
    · simp [hY]
  rw [e]; exact hcap n _ _ (local_fam hC hZ hX m0 m1 m2 m3 x A hreg)

theorem S1_ite_const (n : Nat) (χ : Word → Bool) (P : Word → Bool) (c : Int) :
    S1 n χ (fun Y => if P Y = true then c else 0) = c * S1 n χ (fun Y => if P Y = true then 1 else 0) := by
  rw [← S1_mul]; apply S1_congr; intro Y _; split <;> simp

/-! ## grouped pattern rows -/

def rowMerge (w i : Nat) (m x : List Nat) (Mu Q : Int) (τ : T4) : Int :=
  (if τ.c = 0 then (if τ.a = i then Q else 0) else 0)
    - (if τ.a = i then (if grpEq m x (patL w τ) = true then Mu else 0) else 0)

theorem merge_ok {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (i m0 m1 m2 m3 : Nat) (x : List Nat)
    (A : List (Nat × Nat)) (v : Nat) (hreg : regOK [m0, m1, m2, m3] (cellsZX n w i) x A = true)
    (hcap : CapOK (2 * δ) A v) (Mu Q : Int) (hMu : 0 ≤ Mu) (hQ : Mu * v ≤ Q) :
    0 ≤ S3 n χ (fun Z X Y => rowMerge w i [m0, m1, m2, m3] x Mu Q (typ n Z X Y)) := by
  unfold rowMerge
  rw [S3_sub, S3_pair hC (fun a => if a = i then Q else 0)]
  unfold S3 S2; rw [← S1_sub]; apply S1_nonneg; intro Z hZ; try dsimp only
  rw [← S1_sub]; apply S1_nonneg; intro X hX; try dsimp only
  show 0 ≤ (if hd n Z X = i then Q else 0)
    - S1 n χ (fun Y => if hd n Z X = i then (if grpEq [m0, m1, m2, m3] x (patL w (typ n Z X Y)) = true then Mu else 0) else 0)
  by_cases h : hd n Z X = i
  · simp only [h, ite_true]
    have hc := local_count hC hZ hX m0 m1 m2 m3 x A v (by rw [h]; exact hreg) hcap
    rw [S1_ite_const]
    have := Int.mul_le_mul_of_nonneg_left hc hMu
    omega
  · simp only [h, ite_false]; rw [S1_zero]; omega

/-! ## point-weighted grouped rows -/

def rowWMerge (w i : Nat) (m x : List Nat) (h : Nat) (Mu Q : Int) (τ : T4) : Int :=
  (if τ.c = 0 then (if τ.a = i then Q else 0) else 0)
    - (if τ.a = i then (if grpEq m x (patL w τ) = true then Mu * ((patL w τ).getD h 0 : Int) else 0) else 0)

theorem fcount_congr {n : Nat} {φ ψ : Word → Bool} (h : ∀ Y, φ Y = ψ Y) : fcount n φ = fcount n ψ := by
  unfold fcount; apply ssum_congr; intro Y _; rw [h Y]

theorem wmerge_ok {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (i m0 m1 m2 m3 : Nat) (x : List Nat)
    (A : List (Nat × Nat)) (hreg : regOK [m0, m1, m2, m3] (cellsZX n w i) x A = true) (h : Nat) (hh : h < 4) (v' : Nat)
    (hcap : CapOK (2 * δ) (rset A ([m0, m1, m2, m3].getD h 0)
      ((rget A ([m0, m1, m2, m3].getD h 0)).1 - 1, (rget A ([m0, m1, m2, m3].getD h 0)).2 - 1)) v')
    (Mu Q : Int) (hMu : 0 ≤ Mu) (hQ : Mu * (((cellsZX n w i).getD h 0 * v' : Nat) : Int) ≤ Q) :
    0 ≤ S3 n χ (fun Z X Y => rowWMerge w i [m0, m1, m2, m3] x h Mu Q (typ n Z X Y)) := by
  unfold rowWMerge
  rw [S3_sub, S3_pair hC (fun a => if a = i then Q else 0)]
  unfold S3 S2; rw [← S1_sub]; apply S1_nonneg; intro Z hZ; try dsimp only
  rw [← S1_sub]; apply S1_nonneg; intro X hX; try dsimp only
  show 0 ≤ (if hd n Z X = i then Q else 0)
    - S1 n χ (fun Y => if hd n Z X = i then (if grpEq [m0, m1, m2, m3] x (patL w (typ n Z X Y)) = true
        then Mu * ((patL w (typ n Z X Y)).getD h 0 : Int) else 0) else 0)
  by_cases hi : hd n Z X = i
  · simp only [hi, ite_true]
    have hreg' : regOK [m0, m1, m2, m3] (cellsZX n w (hd n Z X)) x A = true := by rw [hi]; exact hreg
    have hF := local_fam hC hZ hX m0 m1 m2 m3 x A hreg'
    let g := [m0, m1, m2, m3].getD h 0
    have hg : g < A.length := by
      simp only [regOK, Bool.and_eq_true] at hreg
      have := allLt_true hreg.2 h (by simp; omega)
      exact of_decide_eq_true this
    let φ : Word → Bool := fun Y => χ Y && grpEq [m0, m1, m2, m3] x (comps n 4 (clsZX Z X) Y)
    -- the weighted count as a sum over the positions of cell `h`
    have e1 : S1 n χ (fun Y => if grpEq [m0, m1, m2, m3] x (patL w (typ n Z X Y)) = true
          then Mu * ((patL w (typ n Z X Y)).getD h 0 : Int) else 0)
        = Mu * psum n (fun p => if clsZX Z X p = h then fcount n (fun Y => φ Y && (Y p == (1 == 1))) else 0) := by
      have : S1 n χ (fun Y => if grpEq [m0, m1, m2, m3] x (patL w (typ n Z X Y)) = true
            then Mu * ((patL w (typ n Z X Y)).getD h 0 : Int) else 0)
          = Mu * ssum n (fun Y => if φ Y = true then (cnt n (fun p => Y p && (clsZX Z X p == h)) : Int) else 0) := by
        unfold S1; rw [← ssum_mul]; apply ssum_congr; intro Y _; dsimp only
        by_cases hY : χ Y = true
        · rw [patL_comps hC hZ hX hY, comps4_getD n _ Y hh]
          by_cases hg2 : grpEq [m0, m1, m2, m3] x (comps n 4 (clsZX Z X) Y) = true
          · simp [hY, hg2, φ]
          · simp [hY, hg2, φ]
        · simp [hY, φ]
      rw [this]; congr 1
      unfold fcount
      rw [ssum_congr (fun Y _ => show (if φ Y = true then (cnt n (fun p => Y p && (clsZX Z X p == h)) : Int) else 0)
          = psum n (fun p => if (φ Y && (Y p && (clsZX Z X p == h))) = true then 1 else 0) from by
            by_cases hY : φ Y = true
            · simp only [hY, ite_true, Bool.true_and]; rw [psum_cnt]
            · simp only [hY, ite_false, Bool.false_and]; simp; exact (psum_zero n).symm)]
      rw [ssum_psum]; apply psum_congr; intro p _
      by_cases e : clsZX Z X p = h
      · simp only [e, ite_true, beq_self_eq_true, Bool.and_true]
        apply ssum_congr; intro Y _
        cases φ Y <;> cases Y p <;> rfl
      · have : (clsZX Z X p == h) = false := by simp [e]
        simp only [this, Bool.and_false, e, ite_false]; exact ssum_zero n
    rw [e1]
    have e2 : psum n (fun p => if clsZX Z X p = h then fcount n (fun Y => φ Y && (Y p == (1 == 1))) else 0) ≤ (v' : Int) * ((cellsZX n w i).getD h 0 : Nat) := by
      have hP : cnt n (fun p => clsZX Z X p == h) = (cellsZX n w i).getD h 0 := by
        rw [← hi, ← sizes_ZX hC hZ hX]
        have : sizes n 4 (clsZX Z X) = comps n 4 (clsZX Z X) (fun _ => true) := rfl
        rw [this, comps4_getD n _ _ hh]; rfl
      have : psum n (fun p => if clsZX Z X p = h then (v' : Int) else 0) = (v' : Int) * ((cellsZX n w i).getD h 0 : Nat) := by
        rw [← hP, ← psum_cnt, ← psum_mul]; apply psum_congr; intro p _
        by_cases e : clsZX Z X p = h <;> simp [e]
      rw [← this]; apply psum_le; intro p hp
      by_cases e : clsZX Z X p = h
      · simp only [e, ite_true]
        have hcp : [m0, m1, m2, m3].getD (clsZX Z X p) 0 = g := by rw [e]
        have := hcap n _ _ (del_fam (b := 1) hF hg rfl (by omega) hp hcp)
        exact this
      · simp [e]
    have := Int.mul_le_mul_of_nonneg_left e2 hMu
    have e3 : Mu * ((v' : Int) * ((cellsZX n w i).getD h 0 : Nat)) = Mu * (((cellsZX n w i).getD h 0 * v' : Nat) : Int) := by
      push_cast; rw [Int.mul_comm (v' : Int)]
    omega
  · simp only [hi, ite_false]; rw [S1_zero]; omega

/-! ## shell rows -/

theorem pair_fam {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {Z : Word} (hZ : χ Z = true) (i : Nat) :
    RegFam (2 * δ) n [(w, w - i), (n - w, i)] (fun p => if Z p = true then 0 else 1) (fun X => χ X && (hd n Z X == i)) := by
  have wZ := hC.weight Z hZ
  have hn := cnt_split n (fun _ => true) Z
  rw [cnt_true] at hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg
    have : g = 0 ∨ g = 1 := by simp at hg; omega
    rcases this with e | e <;> subst e
    · show cnt n (fun x => (if Z x = true then 0 else 1) == 0) = w
      rw [← wZ]; apply cnt_congr; intro x _; cases Z x <;> rfl
    · show cnt n (fun x => (if Z x = true then 0 else 1) == 1) = n - w
      have : cnt n (fun x => (if Z x = true then 0 else 1) == 1) = cnt n (fun p => true && !Z p) :=
        cnt_congr (fun x _ => by cases Z x <;> rfl)
      have e2 : cnt n (fun p => true && Z p) = cnt n Z := cnt_congr (fun x _ => by cases Z x <;> rfl)
      omega
  · intro X _ hX g hg
    simp only [Bool.and_eq_true, beq_iff_eq] at hX
    have wX := hC.weight X hX.1
    have hs := cnt_split n Z X
    have hs2 := cnt_split n X Z
    have hc := hd_comm (n := n) (A := Z) (B := X) (by rw [wZ, wX])
    unfold hd at hX hc
    have : g = 0 ∨ g = 1 := by simp at hg; omega
    rcases this with e | e <;> subst e
    · show cnt n (fun x => X x && ((if Z x = true then 0 else 1) == 0)) = w - i
      have : cnt n (fun x => X x && ((if Z x = true then 0 else 1) == 0)) = cnt n (fun p => Z p && X p) :=
        cnt_congr (fun x _ => by cases Z x <;> cases X x <;> rfl)
      omega
    · show cnt n (fun x => X x && ((if Z x = true then 0 else 1) == 1)) = i
      have : cnt n (fun x => X x && ((if Z x = true then 0 else 1) == 1)) = cnt n (fun p => X p && !Z p) :=
        cnt_congr (fun x _ => by cases Z x <;> cases X x <;> rfl)
      omega
  · intro _ _ _ _ _ _ x _ hL
    exfalso; simp at hL; split at hL <;> omega
  · intro Y Y' _ _ hY hY' hne; simp only [Bool.and_eq_true] at hY hY'; exact code_dst hC hY.1 hY'.1 hne

theorem shell_count {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {Z : Word} (hZ : χ Z = true) (i v : Nat)
    (hcap : CapOK (2 * δ) [(w, w - i), (n - w, i)] v) :
    S1 n χ (fun X => if hd n Z X = i then 1 else 0) ≤ v := by
  have e : S1 n χ (fun X => if hd n Z X = i then (1:Int) else 0) = fcount n (fun X => χ X && (hd n Z X == i)) := by
    unfold S1 fcount; apply ssum_congr; intro X _
    by_cases hX : χ X = true
    · by_cases h : hd n Z X = i <;> simp [hX, h]
    · simp [hX]
  rw [e]; exact hcap n _ _ (pair_fam hC hZ i)

theorem S1_ite_nat (n : Nat) (χ : Word → Bool) (f : Word → Nat) (i : Nat) (c : Int) :
    S1 n χ (fun X => if f X = i then c else 0) = c * S1 n χ (fun X => if f X = i then 1 else 0) := by
  rw [← S1_mul]; apply S1_congr; intro X _; split <;> simp

def rowK1 (i : Nat) (Mu Q : Int) (τ : T4) : Int :=
  if τ.c = 0 then (if τ.a = 0 then Q else 0) - (if τ.a = i then Mu else 0) else 0

theorem kkt1_ok {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (i v : Nat)
    (hcap : CapOK (2 * δ) [(w, w - i), (n - w, i)] v) (Mu Q : Int) (hMu : 0 ≤ Mu) (hQ : Mu * v ≤ Q) :
    0 ≤ S3 n χ (fun Z X Y => rowK1 i Mu Q (typ n Z X Y)) := by
  unfold rowK1
  rw [S3_pair hC (fun a => (if a = 0 then Q else 0) - (if a = i then Mu else 0))]
  unfold S2; apply S1_nonneg; intro Z hZ; try dsimp only
  rw [S1_sub]
  have h0 := S1_delta hC hZ (fun _ => Q); try dsimp only at h0
  rw [h0, S1_ite_nat n χ (fun X => hd n Z X) i Mu]
  have := Int.mul_le_mul_of_nonneg_left (shell_count hC hZ i v hcap) hMu
  omega

/-! ## the joint shell row -/

theorem lsumf_ge_mem {α : Type} : ∀ {l : List α} {x : α} {f : α → Int}, x ∈ l → (∀ y, y ∈ l → 0 ≤ f y) → f x ≤ lsumf l f
  | [], _, _, hx, _ => absurd hx (by simp)
  | a :: l, x, f, hx, h => by
    rw [lsumf_cons]
    have h1 := h a (by simp)
    have h2 : 0 ≤ lsumf l f := lsumf_nonneg (fun y hy => h y (by simp [hy]))
    rcases List.mem_cons.mp hx with e | e
    · subst e; omega
    · have := lsumf_ge_mem e (fun y hy => h y (by simp [hy])); omega

def covOK (n w δ i1 i2 : Nat) (L : List (List Nat)) : Bool :=
  let P := cellsZX n w i2
  allLt (P.getD 0 0 + 1) (fun y0 => allLt (P.getD 1 0 + 1) (fun y1 => allLt (P.getD 2 0 + 1) (fun y2 =>
    allLt (P.getD 3 0 + 1) (fun y3 =>
      !(decide (y0 + y1 + y2 + y3 = w) && decide (y0 + y1 = w - i1) && isShell δ w (w - (y0 + y2)))
        || L.contains [y0, y1, y2, y3]))))

def patsOK (n w δ i2 : Nat) (L : List (List Nat × List (Nat × Nat) × CapCert)) : Bool :=
  L.all (fun e => regOK [0, 1, 2, 3] (cellsZX n w i2) e.1 e.2.1 && capChk (2 * δ) e.2.1 e.2.2)

def patsVal (L : List (List Nat × List (Nat × Nat) × CapCert)) : Nat :=
  L.foldr (fun e s => capVal e.2.1 e.2.2 + s) 0

theorem grpEq_self4 (a b c d : Nat) : grpEq [0, 1, 2, 3] [a, b, c, d] [a, b, c, d] = true := by
  simp [grpEq, allLt, gsum]

theorem pats_cover {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) {Z X0 : Word} (hZ : χ Z = true) (hX0 : χ X0 = true)
    (i1 i2 : Nat) (h2 : hd n Z X0 = i2) (L : List (List Nat × List (Nat × Nat) × CapCert))
    (hcov : covOK n w δ i1 i2 (L.map Prod.fst) = true) (hpat : patsOK n w δ i2 L = true) :
    S1 n χ (fun Y => if hd n Z Y = i1 then 1 else 0) ≤ patsVal L := by
  have hsz : sizes n 4 (clsZX Z X0) = cellsZX n w i2 := by rw [← h2]; exact sizes_ZX hC hZ hX0
  -- every code word at half distance `i1` has its pattern in the list
  have mem : ∀ Y, χ Y = true → hd n Z Y = i1 → comps n 4 (clsZX Z X0) Y ∈ L.map Prod.fst := by
    intro Y hY hdY
    rw [comps4_eq]
    let y0 := cnt n (fun p => Y p && (clsZX Z X0 p == 0))
    let y1 := cnt n (fun p => Y p && (clsZX Z X0 p == 1))
    let y2 := cnt n (fun p => Y p && (clsZX Z X0 p == 2))
    let y3 := cnt n (fun p => Y p && (clsZX Z X0 p == 3))
    have bnd : ∀ t, t < 4 → cnt n (fun p => Y p && (clsZX Z X0 p == t)) ≤ (cellsZX n w i2).getD t 0 := by
      intro t ht
      rw [← hsz]
      have : sizes n 4 (clsZX Z X0) = comps n 4 (clsZX Z X0) (fun _ => true) := rfl
      rw [this, comps4_getD n _ _ ht]
      exact cnt_mono (fun p _ hp => by simp only [Bool.and_eq_true] at hp; simp [hp.2])
    have hsum : y0 + y1 + y2 + y3 = w := by
      rw [← hC.weight Y hY]
      have := cnt_lin n Y [fun p => Y p && (clsZX Z X0 p == 0), fun p => Y p && (clsZX Z X0 p == 1),
        fun p => Y p && (clsZX Z X0 p == 2), fun p => Y p && (clsZX Z X0 p == 3)] (fun p => by
          simp only [List.map, nsumL]; unfold clsZX; cases Y p <;> cases Z p <;> cases X0 p <;> rfl)
      simp only [List.map, nsumL] at this; simp only [y0, y1, y2, y3]; omega
    have hz : y0 + y1 = w - i1 := by
      have := cnt_lin n (fun p => Y p && Z p) [fun p => Y p && (clsZX Z X0 p == 0), fun p => Y p && (clsZX Z X0 p == 1)]
        (fun p => by simp only [List.map, nsumL]; unfold clsZX; cases Y p <;> cases Z p <;> cases X0 p <;> rfl)
      simp only [List.map, nsumL] at this
      have hs := cnt_split n Z Y
      have e : cnt n (fun p => Y p && Z p) = cnt n (fun p => Z p && Y p) := cnt_congr (fun p _ => by cases Y p <;> cases Z p <;> rfl)
      have wZ := hC.weight Z hZ
      unfold hd at hdY
      simp only [y0, y1]; omega
    have hx : isShell δ w (w - (y0 + y2)) = true := by
      have := hd_shell hC hX0 hY
      have e1 := cnt_lin n (fun p => X0 p && Y p) [fun p => Y p && (clsZX Z X0 p == 0), fun p => Y p && (clsZX Z X0 p == 2)]
        (fun p => by simp only [List.map, nsumL]; unfold clsZX; cases Y p <;> cases Z p <;> cases X0 p <;> rfl)
      simp only [List.map, nsumL] at e1
      have hs := cnt_split n X0 Y
      have wX := hC.weight X0 hX0
      unfold hd at this
      have : cnt n (fun p => X0 p && !Y p) = w - (y0 + y2) := by simp only [y0, y2]; omega
      rw [← this]; assumption
    simp only [covOK] at hcov
    have b0 := bnd 0 (by omega); have b1 := bnd 1 (by omega); have b2 := bnd 2 (by omega); have b3 := bnd 3 (by omega)
    have := allLt_true (allLt_true (allLt_true (allLt_true hcov y0 (by omega)) y1 (by omega)) y2 (by omega)) y3 (by omega)
    have hc : (decide (y0 + y1 + y2 + y3 = w) && decide (y0 + y1 = w - i1) && isShell δ w (w - (y0 + y2))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hsum, hz⟩, hx⟩
    rw [hc] at this; simp only [Bool.not_true, Bool.false_or] at this
    simpa using this
  -- the count is at most the sum of the pattern counts
  have step : S1 n χ (fun Y => if hd n Z Y = i1 then (1:Int) else 0)
      ≤ S1 n χ (fun Y => lsumf L (fun e => if grpEq [0, 1, 2, 3] e.1 (patL w (typ n Z X0 Y)) = true then 1 else 0)) := by
    apply S1_le; intro Y hY
    by_cases hdY : hd n Z Y = i1
    · simp only [hdY, ite_true]
      have hm := mem Y hY hdY
      rw [List.mem_map] at hm
      obtain ⟨e, he, hpe⟩ := hm
      have : (1:Int) ≤ (fun e => if grpEq [0, 1, 2, 3] e.1 (patL w (typ n Z X0 Y)) = true then (1:Int) else 0) e := by
        dsimp only; rw [patL_comps hC hZ hX0 hY, hpe, comps4_eq, grpEq_self4]; simp
      exact Int.le_trans this (lsumf_ge_mem he (fun e _ => by split <;> omega))
    · simp only [hdY, ite_false]; exact lsumf_nonneg (fun e _ => by split <;> omega)
  rw [S1_lsumf] at step
  apply Int.le_trans step
  unfold patsOK at hpat
  rw [List.all_eq_true] at hpat
  have : ∀ (L' : List (List Nat × List (Nat × Nat) × CapCert)), (∀ e ∈ L', e ∈ L) →
      lsumf L' (fun e => S1 n χ (fun Y => if grpEq [0, 1, 2, 3] e.1 (patL w (typ n Z X0 Y)) = true then 1 else 0))
        ≤ (patsVal L' : Int) := by
    intro L' hL'
    induction L' with
    | nil => simp [lsumf_nil, patsVal]
    | cons e L' ih =>
      rw [lsumf_cons]
      have h1 := hpat e (hL' e (by simp))
      simp only [Bool.and_eq_true] at h1
      have h2 := local_count hC hZ hX0 0 1 2 3 e.1 e.2.1 (capVal e.2.1 e.2.2) (by rw [h2]; exact h1.1)
        (cap_sound _ e.2.2 e.2.1 h1.2)
      have h3 := ih (fun e' he' => hL' e' (by simp [he']))
      simp only [patsVal, List.foldr_cons]; push_cast; simp only [patsVal] at h3; omega
  exact this L (fun e he => he)

def rowK2 (i1 i2 c2 : Nat) (Mu Q : Int) (τ : T4) : Int :=
  if τ.c = 0 then (if τ.a = 0 then Q else 0) - (if τ.a = i1 then Mu else 0) - (if τ.a = i2 then (c2 : Int) * Mu else 0) else 0

theorem kkt2_ok {n w δ : Nat} {χ : Word → Bool} (hC : IsCode n w δ χ) (i1 i2 c2 q v1 v2 : Nat)
    (hc1 : CapOK (2 * δ) [(w, w - i1), (n - w, i1)] v1) (hv1 : v1 ≤ q)
    (hc2 : CapOK (2 * δ) [(w, w - i2), (n - w, i2)] v2) (hv2 : v2 ≤ 1)
    (L : List (List Nat × List (Nat × Nat) × CapCert)) (hcov : covOK n w δ i1 i2 (L.map Prod.fst) = true)
    (hpat : patsOK n w δ i2 L = true) (hlim : patsVal L + c2 ≤ q)
    (Mu Q : Int) (hMu : 0 ≤ Mu) (hQ : Mu * q ≤ Q) :
    0 ≤ S3 n χ (fun Z X Y => rowK2 i1 i2 c2 Mu Q (typ n Z X Y)) := by
  unfold rowK2
  rw [S3_pair hC (fun a => (if a = 0 then Q else 0) - (if a = i1 then Mu else 0) - (if a = i2 then (c2 : Int) * Mu else 0))]
  unfold S2; apply S1_nonneg; intro Z hZ; try dsimp only
  rw [S1_sub, S1_sub]
  have h0 := S1_delta hC hZ (fun _ => Q); try dsimp only at h0
  rw [h0, S1_ite_nat n χ (fun X => hd n Z X) i1 Mu, S1_ite_nat n χ (fun X => hd n Z X) i2 ((c2 : Int) * Mu)]
  try dsimp only
  have n1 := shell_count hC hZ i1 v1 hc1
  have n2 := shell_count hC hZ i2 v2 hc2
  have hN : S1 n χ (fun X => if hd n Z X = i1 then (1:Int) else 0)
      + c2 * S1 n χ (fun X => if hd n Z X = i2 then (1:Int) else 0) ≤ q := by
    have hnn : 0 ≤ S1 n χ (fun X => if hd n Z X = i2 then (1:Int) else 0) := S1_nonneg (fun _ _ => by split <;> omega)
    by_cases e : S1 n χ (fun X => if hd n Z X = i2 then (1:Int) else 0) = 0
    · rw [e]; omega
    · have e1 : S1 n χ (fun X => if hd n Z X = i2 then (1:Int) else 0) = 1 := by omega
      have : 0 < fcount n (fun X => χ X && (hd n Z X == i2)) := by
        have : S1 n χ (fun X => if hd n Z X = i2 then (1:Int) else 0) = fcount n (fun X => χ X && (hd n Z X == i2)) := by
          unfold S1 fcount; apply ssum_congr; intro X _
          by_cases hX : χ X = true
          · by_cases h : hd n Z X = i2 <;> simp [hX, h]
          · simp [hX]
        omega
      obtain ⟨X0, _, hX0⟩ := fam_member this
      simp only [Bool.and_eq_true, beq_iff_eq] at hX0
      have := pats_cover hC hZ hX0.1 i1 i2 hX0.2 L hcov hpat
      rw [e1]; omega
  have := Int.mul_le_mul_of_nonneg_left hN hMu
  have e2 : Mu * (S1 n χ (fun X => if hd n Z X = i1 then (1:Int) else 0) + c2 * S1 n χ (fun X => if hd n Z X = i2 then (1:Int) else 0))
      = Mu * S1 n χ (fun X => if hd n Z X = i1 then (1:Int) else 0) + (c2 * Mu) * S1 n χ (fun X => if hd n Z X = i2 then (1:Int) else 0) := by
    grind
  omega

end TripleSum
