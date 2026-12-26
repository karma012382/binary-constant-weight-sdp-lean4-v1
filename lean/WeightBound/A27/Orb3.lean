import WeightBound.A27.Rows
/-! Orbit values, chunk 3 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o24 : FE := { u := ⟨4, 4, 8, 4⟩, cl := [⟨4, 4, 8, 4⟩, ⟨4, 8, 4, 4⟩, ⟨8, 4, 4, 4⟩], A := (-11991238567688670714861570494787118694400), i := 0, f := 0, σ := ⟨4, 4, 8, 4⟩ }
theorem ok_o24 : feChk cert o24 = true := by decide +kernel

noncomputable def o25 : FE := { u := ⟨4, 5, 5, 3⟩, cl := [⟨4, 5, 5, 3⟩, ⟨5, 4, 5, 3⟩, ⟨5, 5, 4, 3⟩], A := (-143829332200859771583800597264829480123236352000), i := 0, f := 0, σ := ⟨4, 5, 5, 3⟩ }
theorem ok_o25 : feChk cert o25 = true := by decide +kernel

noncomputable def o26 : FE := { u := ⟨4, 5, 5, 4⟩, cl := [⟨4, 5, 5, 4⟩, ⟨5, 4, 5, 4⟩, ⟨5, 5, 4, 4⟩], A := (-28661067421184315231379355030063467724800), i := 0, f := 0, σ := ⟨4, 5, 5, 4⟩ }
theorem ok_o26 : feChk cert o26 = true := by decide +kernel

noncomputable def o27 : FE := { u := ⟨4, 5, 5, 5⟩, cl := [⟨4, 5, 5, 5⟩, ⟨5, 4, 5, 5⟩, ⟨5, 5, 4, 5⟩], A := (-5842145945646133097292377050185518284800), i := 0, f := 0, σ := ⟨4, 5, 5, 5⟩ }
theorem ok_o27 : feChk cert o27 = true := by decide +kernel

noncomputable def o28 : FE := { u := ⟨4, 5, 5, 6⟩, cl := [⟨4, 5, 5, 6⟩, ⟨5, 4, 5, 6⟩, ⟨5, 5, 4, 6⟩], A := (-3987707306550773910906700682872278220800), i := 0, f := 0, σ := ⟨4, 5, 5, 6⟩ }
theorem ok_o28 : feChk cert o28 = true := by decide +kernel

noncomputable def o29 : FE := { u := ⟨4, 5, 5, 7⟩, cl := [⟨4, 5, 5, 7⟩, ⟨5, 4, 5, 7⟩, ⟨5, 5, 4, 7⟩], A := 128903187003361386868564235092506968064000, i := 5, f := 1050, σ := ⟨5, 4, 5, 7⟩ }
theorem ok_o29 : feChk cert o29 = true := by decide +kernel

noncomputable def o30 : FE := { u := ⟨4, 5, 6, 3⟩, cl := [⟨4, 5, 6, 3⟩, ⟨4, 6, 5, 3⟩, ⟨5, 4, 6, 3⟩, ⟨5, 6, 4, 3⟩, ⟨6, 4, 5, 3⟩, ⟨6, 5, 4, 3⟩], A := (-34075705390692557761365490734363102412800), i := 0, f := 0, σ := ⟨4, 5, 6, 3⟩ }
theorem ok_o30 : feChk cert o30 = true := by decide +kernel

noncomputable def o31 : FE := { u := ⟨4, 5, 6, 4⟩, cl := [⟨4, 5, 6, 4⟩, ⟨4, 6, 5, 4⟩, ⟨5, 4, 6, 4⟩, ⟨5, 6, 4, 4⟩, ⟨6, 4, 5, 4⟩, ⟨6, 5, 4, 4⟩], A := (-968066890703042329476034155597036257280), i := 0, f := 0, σ := ⟨4, 5, 6, 4⟩ }
theorem ok_o31 : feChk cert o31 = true := by decide +kernel

noncomputable def E3 : List FE := [o24, o25, o26, o27, o28, o29, o30, o31]

theorem ok_E3 : E3.all (feChk cert) = true := by
  simp only [E3, List.all_cons, List.all_nil, ok_o24, ok_o25, ok_o26, ok_o27, ok_o28, ok_o29, ok_o30, ok_o31, Bool.and_true]

end TripleSum.A27
