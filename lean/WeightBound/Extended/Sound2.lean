import WeightBound.Extended.Eval2
/-!
# WeightBound.Extended.Sound2

From a checked extended certificate: no code of size exactly `T` exists.  Same final step as
`WeightBound.Sound.cert_contra`, with `Etot2` and its fast form `EF2`.
-/
namespace TripleSum

def feChk2 (D : Cert2) (e : FE) : Bool := feOK D.C.n D.C.w e && (lsumF e.cl (EF2 D) == e.A)

theorem cert2_contra (D : Cert2) (E : List FE) (rest : List Nat) (hS : staticOK2 D = true)
    (hE : E.all (feChk2 D) = true) (hO : orbsOK E = true) (hcl : clChk D.C.n D.C.w D.C.δ (E.map FE.u) = true)
    (hfin : finChk D.C E rest = true) {χ : Word → Bool} (hC : IsCode D.C.n D.C.w D.C.δ χ)
    (hT : card D.C.n χ = D.C.T) : False := by
  simp only [orbsOK, Bool.and_eq_true, decide_eq_true_eq] at hO
  simp only [finChk, Bool.and_eq_true, decide_eq_true_eq] at hfin
  obtain ⟨⟨⟨⟨hnd0, hsh⟩, hix⟩, hT2⟩, hrow⟩ := hfin
  let O : List (T4 × List T4) := E.map (fun e => (e.u, e.cl))
  have hO1 : ∀ e ∈ O, orbOK e = true := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact all_mem hO.1 e' he'
  have hkeys : O.map Prod.fst = E.map FE.u := by simp [O]
  have h0 := Etot2_nonneg D hS hC hT
  rw [orbit_sum hC O hO1 (by rw [hkeys]; exact hO.2) (by rw [hkeys]; exact clChk_sound hcl) (Etot2 D)] at h0
  rw [lsumf_map] at h0
  have hA : ∀ e ∈ E, lsumf e.cl (Etot2 D) = e.A := by
    intro e he
    have := all_mem hE e he
    simp only [feChk2, Bool.and_eq_true] at this
    rw [lsumf_congr (fun τ _ => Etot2_eq_EF2 D hS τ), ← lsumF_eq]
    exact eq_of_beq this.2
  rw [lsumf_congr (fun e he => by rw [hA e he])] at h0
  have hneg := finish_neg hC E rest (D.C.T : Int) hnd0
    (fun a ha => by
      have := allLt_true hsh a (by have := isShell_le ha; omega)
      rw [ha] at this
      simpa using this)
    hT (by omega)
    (fun e he => by have := all_mem hE e he; simp only [feChk2, Bool.and_eq_true] at this; exact this.1)
    (fun e he => by have := all_mem hix e he; simpa using this)
    (fun i hi => by have := all_mem hrow i hi; unfold shB at this; exact of_decide_eq_true this)
  exact absurd h0 (Int.not_le.mpr hneg)

end TripleSum
