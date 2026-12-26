import WeightBound.A27.Rows
/-! Orbit values, chunk 9 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o72 : FE := { u := ⟨4, 8, 8, 2⟩, cl := [⟨4, 8, 8, 2⟩, ⟨8, 4, 8, 2⟩, ⟨8, 8, 4, 2⟩], A := (-839422460113970881778076824924848128000), i := 0, f := 0, σ := ⟨4, 8, 8, 2⟩ }
theorem ok_o72 : feChk cert o72 = true := by decide +kernel

noncomputable def o73 : FE := { u := ⟨4, 8, 8, 3⟩, cl := [⟨4, 8, 8, 3⟩, ⟨8, 4, 8, 3⟩, ⟨8, 8, 4, 3⟩], A := (-2307150049333640595727956652067704012800), i := 0, f := 0, σ := ⟨4, 8, 8, 3⟩ }
theorem ok_o73 : feChk cert o73 = true := by decide +kernel

noncomputable def o74 : FE := { u := ⟨4, 8, 8, 4⟩, cl := [⟨4, 8, 8, 4⟩, ⟨8, 4, 8, 4⟩, ⟨8, 8, 4, 4⟩], A := 7342909707651837748653988676274801868800, i := 8, f := 2450, σ := ⟨8, 4, 8, 4⟩ }
theorem ok_o74 : feChk cert o74 = true := by decide +kernel

noncomputable def o75 : FE := { u := ⟨4, 8, 9, 0⟩, cl := [⟨4, 8, 9, 0⟩, ⟨4, 9, 8, 0⟩, ⟨8, 4, 9, 0⟩, ⟨8, 9, 4, 0⟩, ⟨9, 4, 8, 0⟩, ⟨9, 8, 4, 0⟩], A := (-23539608791096844050596085102643511296000), i := 0, f := 0, σ := ⟨4, 8, 9, 0⟩ }
theorem ok_o75 : feChk cert o75 = true := by decide +kernel

noncomputable def o76 : FE := { u := ⟨4, 8, 9, 1⟩, cl := [⟨4, 8, 9, 1⟩, ⟨4, 9, 8, 1⟩, ⟨8, 4, 9, 1⟩, ⟨8, 9, 4, 1⟩, ⟨9, 4, 8, 1⟩, ⟨9, 8, 4, 1⟩], A := (-4266025361004014489592649575655538688000), i := 0, f := 0, σ := ⟨4, 8, 9, 1⟩ }
theorem ok_o76 : feChk cert o76 = true := by decide +kernel

noncomputable def o77 : FE := { u := ⟨4, 8, 9, 2⟩, cl := [⟨4, 8, 9, 2⟩, ⟨4, 9, 8, 2⟩, ⟨8, 4, 9, 2⟩, ⟨8, 9, 4, 2⟩, ⟨9, 4, 8, 2⟩, ⟨9, 8, 4, 2⟩], A := 131054130932206002221631859044699340800, i := 8, f := 47040, σ := ⟨8, 4, 9, 2⟩ }
theorem ok_o77 : feChk cert o77 = true := by decide +kernel

noncomputable def o78 : FE := { u := ⟨4, 8, 9, 3⟩, cl := [⟨4, 8, 9, 3⟩, ⟨4, 9, 8, 3⟩, ⟨8, 4, 9, 3⟩, ⟨8, 9, 4, 3⟩, ⟨9, 4, 8, 3⟩, ⟨9, 8, 4, 3⟩], A := (-1930693116783557090063987921976400281600), i := 0, f := 0, σ := ⟨4, 8, 9, 3⟩ }
theorem ok_o78 : feChk cert o78 = true := by decide +kernel

noncomputable def o79 : FE := { u := ⟨4, 8, 10, 0⟩, cl := [⟨4, 8, 10, 0⟩, ⟨4, 10, 8, 0⟩, ⟨8, 4, 10, 0⟩, ⟨8, 10, 4, 0⟩, ⟨10, 4, 8, 0⟩, ⟨10, 8, 4, 0⟩], A := 6255457901312815331154560771111780352000, i := 8, f := 588, σ := ⟨8, 4, 10, 0⟩ }
theorem ok_o79 : feChk cert o79 = true := by decide +kernel

noncomputable def E9 : List FE := [o72, o73, o74, o75, o76, o77, o78, o79]

theorem ok_E9 : E9.all (feChk cert) = true := by
  simp only [E9, List.all_cons, List.all_nil, ok_o72, ok_o73, ok_o74, ok_o75, ok_o76, ok_o77, ok_o78, ok_o79, Bool.and_true]

end TripleSum.A27
