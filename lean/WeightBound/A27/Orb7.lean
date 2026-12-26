import WeightBound.A27.Rows
/-! Orbit values, chunk 7 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o56 : FE := { u := ⟨4, 7, 7, 2⟩, cl := [⟨4, 7, 7, 2⟩, ⟨7, 4, 7, 2⟩, ⟨7, 7, 4, 2⟩], A := (-7535431379134654098990722815825752883200), i := 0, f := 0, σ := ⟨4, 7, 7, 2⟩ }
theorem ok_o56 : feChk cert o56 = true := by decide +kernel

noncomputable def o57 : FE := { u := ⟨4, 7, 7, 3⟩, cl := [⟨4, 7, 7, 3⟩, ⟨7, 4, 7, 3⟩, ⟨7, 7, 4, 3⟩], A := (-1273530049285580744980626275857072128000), i := 0, f := 0, σ := ⟨4, 7, 7, 3⟩ }
theorem ok_o57 : feChk cert o57 = true := by decide +kernel

noncomputable def o58 : FE := { u := ⟨4, 7, 7, 4⟩, cl := [⟨4, 7, 7, 4⟩, ⟨7, 4, 7, 4⟩, ⟨7, 7, 4, 4⟩], A := (-1810177631771022541086011627292485222400), i := 0, f := 0, σ := ⟨4, 7, 7, 4⟩ }
theorem ok_o58 : feChk cert o58 = true := by decide +kernel

noncomputable def o59 : FE := { u := ⟨4, 7, 7, 5⟩, cl := [⟨4, 7, 7, 5⟩, ⟨7, 4, 7, 5⟩, ⟨7, 7, 4, 5⟩], A := (-41428595337273277338792245379999989760000), i := 0, f := 0, σ := ⟨4, 7, 7, 5⟩ }
theorem ok_o59 : feChk cert o59 = true := by decide +kernel

noncomputable def o60 : FE := { u := ⟨4, 7, 8, 1⟩, cl := [⟨4, 7, 8, 1⟩, ⟨4, 8, 7, 1⟩, ⟨7, 4, 8, 1⟩, ⟨7, 8, 4, 1⟩, ⟨8, 4, 7, 1⟩, ⟨8, 7, 4, 1⟩], A := (-9191177182913220469457261895458016460800), i := 0, f := 0, σ := ⟨4, 7, 8, 1⟩ }
theorem ok_o60 : feChk cert o60 = true := by decide +kernel

noncomputable def o61 : FE := { u := ⟨4, 7, 8, 2⟩, cl := [⟨4, 7, 8, 2⟩, ⟨4, 8, 7, 2⟩, ⟨7, 4, 8, 2⟩, ⟨7, 8, 4, 2⟩, ⟨8, 4, 7, 2⟩, ⟨8, 7, 4, 2⟩], A := (-2218760394157703650525446113599684608000), i := 0, f := 0, σ := ⟨4, 7, 8, 2⟩ }
theorem ok_o61 : feChk cert o61 = true := by decide +kernel

noncomputable def o62 : FE := { u := ⟨4, 7, 8, 3⟩, cl := [⟨4, 7, 8, 3⟩, ⟨4, 8, 7, 3⟩, ⟨7, 4, 8, 3⟩, ⟨7, 8, 4, 3⟩, ⟨8, 4, 7, 3⟩, ⟨8, 7, 4, 3⟩], A := (-600873625842122061253373762998370304000), i := 0, f := 0, σ := ⟨4, 7, 8, 3⟩ }
theorem ok_o62 : feChk cert o62 = true := by decide +kernel

noncomputable def o63 : FE := { u := ⟨4, 7, 8, 4⟩, cl := [⟨4, 7, 8, 4⟩, ⟨4, 8, 7, 4⟩, ⟨7, 4, 8, 4⟩, ⟨7, 8, 4, 4⟩, ⟨8, 4, 7, 4⟩, ⟨8, 7, 4, 4⟩], A := (-4553492672656461865623678180253709107200), i := 0, f := 0, σ := ⟨4, 7, 8, 4⟩ }
theorem ok_o63 : feChk cert o63 = true := by decide +kernel

noncomputable def E7 : List FE := [o56, o57, o58, o59, o60, o61, o62, o63]

theorem ok_E7 : E7.all (feChk cert) = true := by
  simp only [E7, List.all_cons, List.all_nil, ok_o56, ok_o57, ok_o58, ok_o59, ok_o60, ok_o61, ok_o62, ok_o63, Bool.and_true]

end TripleSum.A27
