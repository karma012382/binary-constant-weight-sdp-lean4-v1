import WeightBound.A27.Rows
/-! Orbit values, chunk 0 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o0 : FE := { u := ⟨0, 0, 0, 12⟩, cl := [⟨0, 0, 0, 12⟩], A := (-409344848321671645584909948423205448948121600000), i := 0, f := 1, σ := ⟨0, 0, 0, 12⟩ }
theorem ok_o0 : feChk cert o0 = true := by decide +kernel

noncomputable def o1 : FE := { u := ⟨0, 4, 4, 8⟩, cl := [⟨0, 4, 4, 8⟩, ⟨4, 0, 4, 8⟩, ⟨4, 4, 0, 8⟩], A := (-510173487722931719779250306304550681706496000), i := 4, f := 1, σ := ⟨0, 4, 4, 8⟩ }
theorem ok_o1 : feChk cert o1 = true := by decide +kernel

noncomputable def o2 : FE := { u := ⟨0, 5, 5, 7⟩, cl := [⟨0, 5, 5, 7⟩, ⟨5, 0, 5, 7⟩, ⟨5, 5, 0, 7⟩], A := (-913891632755055152830103837211396931584000000), i := 5, f := 1, σ := ⟨0, 5, 5, 7⟩ }
theorem ok_o2 : feChk cert o2 = true := by decide +kernel

noncomputable def o3 : FE := { u := ⟨0, 6, 6, 6⟩, cl := [⟨0, 6, 6, 6⟩, ⟨6, 0, 6, 6⟩, ⟨6, 6, 0, 6⟩], A := (-74914628872314890268835880881495883120640000), i := 6, f := 1, σ := ⟨0, 6, 6, 6⟩ }
theorem ok_o3 : feChk cert o3 = true := by decide +kernel

noncomputable def o4 : FE := { u := ⟨0, 7, 7, 5⟩, cl := [⟨0, 7, 7, 5⟩, ⟨7, 0, 7, 5⟩, ⟨7, 7, 0, 5⟩], A := (-366011191978491674959681698874637313638400000), i := 7, f := 1, σ := ⟨0, 7, 7, 5⟩ }
theorem ok_o4 : feChk cert o4 = true := by decide +kernel

noncomputable def o5 : FE := { u := ⟨0, 8, 8, 4⟩, cl := [⟨0, 8, 8, 4⟩, ⟨8, 0, 8, 4⟩, ⟨8, 8, 0, 4⟩], A := (-160383256322722755249666323951214774976512000), i := 8, f := 1, σ := ⟨0, 8, 8, 4⟩ }
theorem ok_o5 : feChk cert o5 = true := by decide +kernel

noncomputable def o6 : FE := { u := ⟨0, 9, 9, 3⟩, cl := [⟨0, 9, 9, 3⟩, ⟨9, 0, 9, 3⟩, ⟨9, 9, 0, 3⟩], A := (-743248645016449542747099717814719350833152000), i := 9, f := 1, σ := ⟨0, 9, 9, 3⟩ }
theorem ok_o6 : feChk cert o6 = true := by decide +kernel

noncomputable def o7 : FE := { u := ⟨0, 10, 10, 2⟩, cl := [⟨0, 10, 10, 2⟩, ⟨10, 0, 10, 2⟩, ⟨10, 10, 0, 2⟩], A := (-2398686043755248766265788829109676146688000000), i := 10, f := 1, σ := ⟨0, 10, 10, 2⟩ }
theorem ok_o7 : feChk cert o7 = true := by decide +kernel

noncomputable def E0 : List FE := [o0, o1, o2, o3, o4, o5, o6, o7]

theorem ok_E0 : E0.all (feChk cert) = true := by
  simp only [E0, List.all_cons, List.all_nil, ok_o0, ok_o1, ok_o2, ok_o3, ok_o4, ok_o5, ok_o6, ok_o7, Bool.and_true]

end TripleSum.A27
