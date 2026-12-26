import WeightBound.A27.Rows
/-! Orbit values, chunk 1 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o8 : FE := { u := ⟨0, 11, 11, 1⟩, cl := [⟨0, 11, 11, 1⟩, ⟨11, 0, 11, 1⟩, ⟨11, 11, 0, 1⟩], A := (-11084061338941883886565638157272294516326400000), i := 11, f := 1, σ := ⟨0, 11, 11, 1⟩ }
theorem ok_o8 : feChk cert o8 = true := by decide +kernel

noncomputable def o9 : FE := { u := ⟨0, 12, 12, 0⟩, cl := [⟨0, 12, 12, 0⟩, ⟨12, 0, 12, 0⟩, ⟨12, 12, 0, 0⟩], A := (-34063277601522809892450044385092111197337026560000), i := 12, f := 1, σ := ⟨0, 12, 12, 0⟩ }
theorem ok_o9 : feChk cert o9 = true := by decide +kernel

noncomputable def o10 : FE := { u := ⟨4, 4, 4, 4⟩, cl := [⟨4, 4, 4, 4⟩], A := (-17875443715695032712379941816320427609292800), i := 0, f := 0, σ := ⟨4, 4, 4, 4⟩ }
theorem ok_o10 : feChk cert o10 = true := by decide +kernel

noncomputable def o11 : FE := { u := ⟨4, 4, 4, 5⟩, cl := [⟨4, 4, 4, 5⟩], A := (-29650004513146608036002026296849727488000), i := 0, f := 0, σ := ⟨4, 4, 4, 5⟩ }
theorem ok_o11 : feChk cert o11 = true := by decide +kernel

noncomputable def o12 : FE := { u := ⟨4, 4, 4, 6⟩, cl := [⟨4, 4, 4, 6⟩], A := (-9530892281137170714713055976989759897600), i := 0, f := 0, σ := ⟨4, 4, 4, 6⟩ }
theorem ok_o12 : feChk cert o12 = true := by decide +kernel

noncomputable def o13 : FE := { u := ⟨4, 4, 4, 7⟩, cl := [⟨4, 4, 4, 7⟩], A := (-24745147498790978247550550196001072742400), i := 0, f := 0, σ := ⟨4, 4, 4, 7⟩ }
theorem ok_o13 : feChk cert o13 = true := by decide +kernel

noncomputable def o14 : FE := { u := ⟨4, 4, 4, 8⟩, cl := [⟨4, 4, 4, 8⟩], A := 323467543145245827657499019233735370342400, i := 4, f := 330, σ := ⟨4, 4, 4, 8⟩ }
theorem ok_o14 : feChk cert o14 = true := by decide +kernel

noncomputable def o15 : FE := { u := ⟨4, 4, 5, 4⟩, cl := [⟨4, 4, 5, 4⟩, ⟨4, 5, 4, 4⟩, ⟨5, 4, 4, 4⟩], A := (-174647914769927566367878159499148656640000), i := 0, f := 0, σ := ⟨4, 4, 5, 4⟩ }
theorem ok_o15 : feChk cert o15 = true := by decide +kernel

noncomputable def E1 : List FE := [o8, o9, o10, o11, o12, o13, o14, o15]

theorem ok_E1 : E1.all (feChk cert) = true := by
  simp only [E1, List.all_cons, List.all_nil, ok_o8, ok_o9, ok_o10, ok_o11, ok_o12, ok_o13, ok_o14, ok_o15, Bool.and_true]

end TripleSum.A27
