import WeightBound.A27.Rows
/-! Orbit values, chunk 40 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o320 : FE := { u := ⟨8, 8, 8, 1⟩, cl := [⟨8, 8, 8, 1⟩], A := (-2319488575403533605529290827743887360000), i := 0, f := 0, σ := ⟨8, 8, 8, 1⟩ }
theorem ok_o320 : feChk cert o320 = true := by decide +kernel

noncomputable def o321 : FE := { u := ⟨8, 8, 8, 2⟩, cl := [⟨8, 8, 8, 2⟩], A := (-17727404122153871795314233870995423232000), i := 0, f := 0, σ := ⟨8, 8, 8, 2⟩ }
theorem ok_o321 : feChk cert o321 = true := by decide +kernel

noncomputable def o322 : FE := { u := ⟨8, 8, 8, 3⟩, cl := [⟨8, 8, 8, 3⟩], A := (-9876607008677522994306820004192989848010752000), i := 0, f := 0, σ := ⟨8, 8, 8, 3⟩ }
theorem ok_o322 : feChk cert o322 = true := by decide +kernel

noncomputable def o323 : FE := { u := ⟨8, 8, 9, 0⟩, cl := [⟨8, 8, 9, 0⟩, ⟨8, 9, 8, 0⟩, ⟨9, 8, 8, 0⟩], A := 167428941007296925570869807946924032000, i := 8, f := 82320, σ := ⟨8, 8, 9, 0⟩ }
theorem ok_o323 : feChk cert o323 = true := by decide +kernel

noncomputable def o324 : FE := { u := ⟨8, 8, 9, 1⟩, cl := [⟨8, 8, 9, 1⟩, ⟨8, 9, 8, 1⟩, ⟨9, 8, 8, 1⟩], A := (-727303343095530146941960573144793088000), i := 0, f := 0, σ := ⟨8, 8, 9, 1⟩ }
theorem ok_o324 : feChk cert o324 = true := by decide +kernel

noncomputable def o325 : FE := { u := ⟨8, 8, 9, 2⟩, cl := [⟨8, 8, 9, 2⟩, ⟨8, 9, 8, 2⟩, ⟨9, 8, 8, 2⟩], A := (-125426418425296555409159330053289410560000), i := 0, f := 0, σ := ⟨8, 8, 9, 2⟩ }
theorem ok_o325 : feChk cert o325 = true := by decide +kernel

noncomputable def o326 : FE := { u := ⟨8, 8, 10, 0⟩, cl := [⟨8, 8, 10, 0⟩, ⟨8, 10, 8, 0⟩, ⟨10, 8, 8, 0⟩], A := 901360052077475493739310212420573593600, i := 8, f := 13720, σ := ⟨8, 8, 10, 0⟩ }
theorem ok_o326 : feChk cert o326 = true := by decide +kernel

noncomputable def o327 : FE := { u := ⟨8, 8, 10, 1⟩, cl := [⟨8, 8, 10, 1⟩, ⟨8, 10, 8, 1⟩, ⟨10, 8, 8, 1⟩], A := (-242786808802943997395534652369537073152000), i := 0, f := 0, σ := ⟨8, 8, 10, 1⟩ }
theorem ok_o327 : feChk cert o327 = true := by decide +kernel

noncomputable def E40 : List FE := [o320, o321, o322, o323, o324, o325, o326, o327]

theorem ok_E40 : E40.all (feChk cert) = true := by
  simp only [E40, List.all_cons, List.all_nil, ok_o320, ok_o321, ok_o322, ok_o323, ok_o324, ok_o325, ok_o326, ok_o327, Bool.and_true]

end TripleSum.A27
