import WeightBound.A27.Rows
/-! Orbit values, chunk 31 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o248 : FE := { u := ⟨6, 8, 8, 0⟩, cl := [⟨6, 8, 8, 0⟩, ⟨8, 6, 8, 0⟩, ⟨8, 8, 6, 0⟩], A := (-4341036817045362271404460451643260928000), i := 0, f := 0, σ := ⟨6, 8, 8, 0⟩ }
theorem ok_o248 : feChk cert o248 = true := by decide +kernel

noncomputable def o249 : FE := { u := ⟨6, 8, 8, 1⟩, cl := [⟨6, 8, 8, 1⟩, ⟨8, 6, 8, 1⟩, ⟨8, 8, 6, 1⟩], A := (-21968613534618880824096122553866649600), i := 0, f := 0, σ := ⟨6, 8, 8, 1⟩ }
theorem ok_o249 : feChk cert o249 = true := by decide +kernel

noncomputable def o250 : FE := { u := ⟨6, 8, 8, 2⟩, cl := [⟨6, 8, 8, 2⟩, ⟨8, 6, 8, 2⟩, ⟨8, 8, 6, 2⟩], A := (-109611850787532213954403127458686566400), i := 0, f := 0, σ := ⟨6, 8, 8, 2⟩ }
theorem ok_o250 : feChk cert o250 = true := by decide +kernel

noncomputable def o251 : FE := { u := ⟨6, 8, 8, 3⟩, cl := [⟨6, 8, 8, 3⟩, ⟨8, 6, 8, 3⟩, ⟨8, 8, 6, 3⟩], A := (-6172346603402067409959355942189400064000), i := 0, f := 0, σ := ⟨6, 8, 8, 3⟩ }
theorem ok_o251 : feChk cert o251 = true := by decide +kernel

noncomputable def o252 : FE := { u := ⟨6, 8, 8, 4⟩, cl := [⟨6, 8, 8, 4⟩, ⟨8, 6, 8, 4⟩, ⟨8, 8, 6, 4⟩], A := (-919195465857231427476277173830000050176000), i := 0, f := 0, σ := ⟨6, 8, 8, 4⟩ }
theorem ok_o252 : feChk cert o252 = true := by decide +kernel

noncomputable def o253 : FE := { u := ⟨6, 8, 9, 0⟩, cl := [⟨6, 8, 9, 0⟩, ⟨6, 9, 8, 0⟩, ⟨8, 6, 9, 0⟩, ⟨8, 9, 6, 0⟩, ⟨9, 6, 8, 0⟩, ⟨9, 8, 6, 0⟩], A := (-906389275703314496039341488446688460800), i := 0, f := 0, σ := ⟨6, 8, 9, 0⟩ }
theorem ok_o253 : feChk cert o253 = true := by decide +kernel

noncomputable def o254 : FE := { u := ⟨6, 8, 9, 1⟩, cl := [⟨6, 8, 9, 1⟩, ⟨6, 9, 8, 1⟩, ⟨8, 6, 9, 1⟩, ⟨8, 9, 6, 1⟩, ⟨9, 6, 8, 1⟩, ⟨9, 8, 6, 1⟩], A := (-430114001862867466643007325219690905600), i := 0, f := 0, σ := ⟨6, 8, 9, 1⟩ }
theorem ok_o254 : feChk cert o254 = true := by decide +kernel

noncomputable def o255 : FE := { u := ⟨6, 8, 9, 2⟩, cl := [⟨6, 8, 9, 2⟩, ⟨6, 9, 8, 2⟩, ⟨8, 6, 9, 2⟩, ⟨8, 9, 6, 2⟩, ⟨9, 6, 8, 2⟩, ⟨9, 8, 6, 2⟩], A := (-162389771865021838118638829446574899200), i := 0, f := 0, σ := ⟨6, 8, 9, 2⟩ }
theorem ok_o255 : feChk cert o255 = true := by decide +kernel

noncomputable def E31 : List FE := [o248, o249, o250, o251, o252, o253, o254, o255]

theorem ok_E31 : E31.all (feChk cert) = true := by
  simp only [E31, List.all_cons, List.all_nil, ok_o248, ok_o249, ok_o250, ok_o251, ok_o252, ok_o253, ok_o254, ok_o255, Bool.and_true]

end TripleSum.A27
