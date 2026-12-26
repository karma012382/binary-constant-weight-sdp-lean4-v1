import WeightBound.A22.Rows
/-! Orbit values, chunk 3 (A22). -/
namespace TripleSum.A22
open TripleSum
set_option maxRecDepth 100000

noncomputable def o24 : FE := { u := ⟨3, 4, 5, 4⟩, cl := [⟨3, 4, 5, 4⟩, ⟨3, 5, 4, 4⟩, ⟨4, 3, 5, 4⟩, ⟨4, 5, 3, 4⟩, ⟨5, 3, 4, 4⟩, ⟨5, 4, 3, 4⟩], A := (-9770800413450437618526226072538745432366685248271570411448256430080), i := 0, f := 0, σ := ⟨3, 4, 5, 4⟩ }
theorem ok_o24 : feChk2 cert2 o24 = true := by decide +kernel

noncomputable def o25 : FE := { u := ⟨3, 4, 6, 2⟩, cl := [⟨3, 4, 6, 2⟩, ⟨3, 6, 4, 2⟩, ⟨4, 3, 6, 2⟩, ⟨4, 6, 3, 2⟩, ⟨6, 3, 4, 2⟩, ⟨6, 4, 3, 2⟩], A := (-19467133273060623081240258720942281852504446980387835132491249745920), i := 0, f := 0, σ := ⟨3, 4, 6, 2⟩ }
theorem ok_o25 : feChk2 cert2 o25 = true := by decide +kernel

noncomputable def o26 : FE := { u := ⟨3, 4, 6, 3⟩, cl := [⟨3, 4, 6, 3⟩, ⟨3, 6, 4, 3⟩, ⟨4, 3, 6, 3⟩, ⟨4, 6, 3, 3⟩, ⟨6, 3, 4, 3⟩, ⟨6, 4, 3, 3⟩], A := (-7947966164148235870646726995345467942861466708179827506166649323520), i := 0, f := 0, σ := ⟨3, 4, 6, 3⟩ }
theorem ok_o26 : feChk2 cert2 o26 = true := by decide +kernel

noncomputable def o27 : FE := { u := ⟨3, 4, 7, 2⟩, cl := [⟨3, 4, 7, 2⟩, ⟨3, 7, 4, 2⟩, ⟨4, 3, 7, 2⟩, ⟨4, 7, 3, 2⟩, ⟨7, 3, 4, 2⟩, ⟨7, 4, 3, 2⟩], A := (-24831382900429815578141859771020848388076682577434218231508783595520), i := 0, f := 0, σ := ⟨3, 4, 7, 2⟩ }
theorem ok_o27 : feChk2 cert2 o27 = true := by decide +kernel

noncomputable def o28 : FE := { u := ⟨3, 5, 5, 1⟩, cl := [⟨3, 5, 5, 1⟩, ⟨5, 3, 5, 1⟩, ⟨5, 5, 3, 1⟩], A := (-262672478892412538000758786172876426624641618242791145748314036633600), i := 0, f := 0, σ := ⟨3, 5, 5, 1⟩ }
theorem ok_o28 : feChk2 cert2 o28 = true := by decide +kernel

noncomputable def o29 : FE := { u := ⟨3, 5, 5, 2⟩, cl := [⟨3, 5, 5, 2⟩, ⟨5, 3, 5, 2⟩, ⟨5, 5, 3, 2⟩], A := (-4037360505531546838558032100999257070030409633411425409835749867520), i := 0, f := 0, σ := ⟨3, 5, 5, 2⟩ }
theorem ok_o29 : feChk2 cert2 o29 = true := by decide +kernel

noncomputable def o30 : FE := { u := ⟨3, 5, 5, 3⟩, cl := [⟨3, 5, 5, 3⟩, ⟨5, 3, 5, 3⟩, ⟨5, 5, 3, 3⟩], A := (-1974317959393221812899209149959954150107449364314089482767239741440), i := 0, f := 0, σ := ⟨3, 5, 5, 3⟩ }
theorem ok_o30 : feChk2 cert2 o30 = true := by decide +kernel

noncomputable def o31 : FE := { u := ⟨3, 5, 5, 4⟩, cl := [⟨3, 5, 5, 4⟩, ⟨5, 3, 5, 4⟩, ⟨5, 5, 3, 4⟩], A := (-13585750511093045366102705249290598925738543095786237825429746483200), i := 0, f := 0, σ := ⟨3, 5, 5, 4⟩ }
theorem ok_o31 : feChk2 cert2 o31 = true := by decide +kernel

noncomputable def E3 : List FE := [o24, o25, o26, o27, o28, o29, o30, o31]

theorem ok_E3 : E3.all (feChk2 cert2) = true := by
  simp only [E3, List.all_cons, List.all_nil, ok_o24, ok_o25, ok_o26, ok_o27, ok_o28, ok_o29, ok_o30, ok_o31, Bool.and_true]

end TripleSum.A22
