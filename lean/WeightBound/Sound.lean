import WeightBound.Eval
/-!
# WeightBound.Sound

From a checked certificate: no code of size exactly `T` exists.  The orbit values `A` are checked
against the fast total `EF`, the orbit list covers every admissible type, and the shell rows of the
final inequality are negative.
-/
namespace TripleSum

def feChk (C : Cert) (e : FE) : Bool := feOK C.n C.w e && (lsumF e.cl (EF C) == e.A)

def orbsOK (E : List FE) : Bool := E.all (fun e => orbOK (e.u, e.cl)) && decide ((E.map FE.u).Nodup)

def clChk (n w δ : Nat) (keys : List T4) : Bool :=
  allLt (w + 1) (fun a => allLt (w + 1) (fun b => allLt (w + 1) (fun c => allLt (w + 1) (fun t =>
    !admT n w δ ⟨a, b, c, t⟩ || keys.contains (key ⟨a, b, c, t⟩)))))

def shB (E : List FE) (i : Nat) : Int := lsumf E (fun e => if e.i = i then e.A * e.f else 0)

def finChk (C : Cert) (E : List FE) (rest : List Nat) : Bool :=
  decide ((0 :: rest).Nodup) && allLt (C.w + 1) (fun a => !isShell C.δ C.w a || (0 :: rest).contains a)
    && E.all (fun e => (0 :: rest).contains e.i) && decide (2 ≤ C.T)
    && rest.all (fun i => decide (shB E 0 + ((C.T : Int) - 1) * shB E i < 0))

theorem isShell_le {δ w a : Nat} (h : isShell δ w a = true) : a ≤ w := by
  simp only [isShell, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨_, h⟩
  · have := Nat.eq_of_beq_eq_true h; omega
  · exact Nat.le_of_ble_eq_true h

theorem clChk_sound {n w δ : Nat} {keys : List T4} (h : clChk n w δ keys = true) :
    ∀ τ, admT n w δ τ = true → key τ ∈ keys := by
  intro τ hτ
  have hτ' := hτ
  simp only [admT, Bool.and_eq_true] at hτ'
  obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, ht⟩, _⟩ := hτ'
  have := allLt_true (allLt_true (allLt_true (allLt_true h τ.a (by have := isShell_le ha; omega))
    τ.b (by have := isShell_le hb; omega)) τ.c (by have := isShell_le hc; omega))
    τ.t (by have := Nat.le_of_ble_eq_true ht; omega)
  have e : (⟨τ.a, τ.b, τ.c, τ.t⟩ : T4) = τ := rfl
  rw [e, hτ] at this
  simpa using this

theorem lsumf_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) : lsumf (l.map g) f = lsumf l (fun x => f (g x)) := by
  unfold lsumf; rw [List.map_map]; rfl

theorem cert_contra (C : Cert) (E : List FE) (rest : List Nat) (hS : staticOK C = true)
    (hE : E.all (feChk C) = true) (hO : orbsOK E = true) (hcl : clChk C.n C.w C.δ (E.map FE.u) = true)
    (hfin : finChk C E rest = true) {χ : Word → Bool} (hC : IsCode C.n C.w C.δ χ) (hT : card C.n χ = C.T) : False := by
  simp only [orbsOK, Bool.and_eq_true, decide_eq_true_eq] at hO
  simp only [finChk, Bool.and_eq_true, decide_eq_true_eq] at hfin
  obtain ⟨⟨⟨⟨hnd0, hsh⟩, hix⟩, hT2⟩, hrow⟩ := hfin
  let O : List (T4 × List T4) := E.map (fun e => (e.u, e.cl))
  have hO1 : ∀ e ∈ O, orbOK e = true := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact all_mem hO.1 e' he'
  have hkeys : O.map Prod.fst = E.map FE.u := by simp [O]
  have h0 := Etot_nonneg C hS hC hT
  rw [orbit_sum hC O hO1 (by rw [hkeys]; exact hO.2) (by rw [hkeys]; exact clChk_sound hcl) (Etot C)] at h0
  rw [lsumf_map] at h0
  have hA : ∀ e ∈ E, lsumf e.cl (Etot C) = e.A := by
    intro e he
    have := all_mem hE e he
    simp only [feChk, Bool.and_eq_true] at this
    rw [lsumf_congr (fun τ _ => Etot_eq_EF C hS τ), ← lsumF_eq]
    exact eq_of_beq this.2
  rw [lsumf_congr (fun e he => by rw [hA e he])] at h0
  have hneg := finish_neg hC E rest (C.T : Int) hnd0
    (fun a ha => by
      have := allLt_true hsh a (by have := isShell_le ha; omega)
      rw [ha] at this
      simpa using this)
    hT (by omega)
    (fun e he => by have := all_mem hE e he; simp only [feChk, Bool.and_eq_true] at this; exact this.1)
    (fun e he => by have := all_mem hix e he; simpa using this)
    (fun i hi => by have := all_mem hrow i hi; unfold shB at this; exact of_decide_eq_true this)
  exact absurd h0 (Int.not_le.mpr hneg)

end TripleSum
