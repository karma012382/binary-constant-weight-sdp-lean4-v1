import WeightBound.A27.Rows
/-! Orbit values, chunk 26 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o208 : FE := { u := ⟨6, 6, 7, 2⟩, cl := [⟨6, 6, 7, 2⟩, ⟨6, 7, 6, 2⟩, ⟨7, 6, 6, 2⟩], A := (-235188091465264063058421153936451829760), i := 0, f := 0, σ := ⟨6, 6, 7, 2⟩ }
theorem ok_o208 : feChk cert o208 = true := by decide +kernel

noncomputable def o209 : FE := { u := ⟨6, 6, 7, 3⟩, cl := [⟨6, 6, 7, 3⟩, ⟨6, 7, 6, 3⟩, ⟨7, 6, 6, 3⟩], A := (-7425658673023330357746313620891893760), i := 0, f := 0, σ := ⟨6, 6, 7, 3⟩ }
theorem ok_o209 : feChk cert o209 = true := by decide +kernel

noncomputable def o210 : FE := { u := ⟨6, 6, 7, 4⟩, cl := [⟨6, 6, 7, 4⟩, ⟨6, 7, 6, 4⟩, ⟨7, 6, 6, 4⟩], A := (-22958812080687764392252080258023424000), i := 0, f := 0, σ := ⟨6, 6, 7, 4⟩ }
theorem ok_o210 : feChk cert o210 = true := by decide +kernel

noncomputable def o211 : FE := { u := ⟨6, 6, 7, 5⟩, cl := [⟨6, 6, 7, 5⟩, ⟨6, 7, 6, 5⟩, ⟨7, 6, 6, 5⟩], A := (-233173729643817036367204313569689600000), i := 0, f := 0, σ := ⟨6, 6, 7, 5⟩ }
theorem ok_o211 : feChk cert o211 = true := by decide +kernel

noncomputable def o212 : FE := { u := ⟨6, 6, 8, 0⟩, cl := [⟨6, 6, 8, 0⟩, ⟨6, 8, 6, 0⟩, ⟨8, 6, 6, 0⟩], A := (-5867623349096635311960232766354868928512000), i := 0, f := 0, σ := ⟨6, 6, 8, 0⟩ }
theorem ok_o212 : feChk cert o212 = true := by decide +kernel

noncomputable def o213 : FE := { u := ⟨6, 6, 8, 1⟩, cl := [⟨6, 6, 8, 1⟩, ⟨6, 8, 6, 1⟩, ⟨8, 6, 6, 1⟩], A := (-319469269259916010656634131418447872000), i := 0, f := 0, σ := ⟨6, 6, 8, 1⟩ }
theorem ok_o213 : feChk cert o213 = true := by decide +kernel

noncomputable def o214 : FE := { u := ⟨6, 6, 8, 2⟩, cl := [⟨6, 6, 8, 2⟩, ⟨6, 8, 6, 2⟩, ⟨8, 6, 6, 2⟩], A := (-3122201822307709068616330833674895360), i := 0, f := 0, σ := ⟨6, 6, 8, 2⟩ }
theorem ok_o214 : feChk cert o214 = true := by decide +kernel

noncomputable def o215 : FE := { u := ⟨6, 6, 8, 3⟩, cl := [⟨6, 6, 8, 3⟩, ⟨6, 8, 6, 3⟩, ⟨8, 6, 6, 3⟩], A := 13981480155940971738400652349407232000, i := 6, f := 302400, σ := ⟨6, 6, 8, 3⟩ }
theorem ok_o215 : feChk cert o215 = true := by decide +kernel

noncomputable def E26 : List FE := [o208, o209, o210, o211, o212, o213, o214, o215]

theorem ok_E26 : E26.all (feChk cert) = true := by
  simp only [E26, List.all_cons, List.all_nil, ok_o208, ok_o209, ok_o210, ok_o211, ok_o212, ok_o213, ok_o214, ok_o215, Bool.and_true]

end TripleSum.A27
