import WeightBound.A22.Rows
/-! Orbit values, chunk 17 (A22). -/
namespace TripleSum.A22
open TripleSum
set_option maxRecDepth 100000

noncomputable def o136 : FE := { u := ⟨5, 7, 8, 0⟩, cl := [⟨5, 7, 8, 0⟩, ⟨5, 8, 7, 0⟩, ⟨7, 5, 8, 0⟩, ⟨7, 8, 5, 0⟩, ⟨8, 5, 7, 0⟩, ⟨8, 7, 5, 0⟩], A := (-9754833431439678704513594820881855006483870807861578315176848916480), i := 0, f := 0, σ := ⟨5, 7, 8, 0⟩ }
theorem ok_o136 : feChk2 cert2 o136 = true := by decide +kernel

noncomputable def o137 : FE := { u := ⟨5, 7, 8, 1⟩, cl := [⟨5, 7, 8, 1⟩, ⟨5, 8, 7, 1⟩, ⟨7, 5, 8, 1⟩, ⟨7, 8, 5, 1⟩, ⟨8, 5, 7, 1⟩, ⟨8, 7, 5, 1⟩], A := (-97938948404168740559686592343996998055053550528894772357778060083200), i := 0, f := 0, σ := ⟨5, 7, 8, 1⟩ }
theorem ok_o137 : feChk2 cert2 o137 = true := by decide +kernel

noncomputable def o138 : FE := { u := ⟨5, 7, 9, 0⟩, cl := [⟨5, 7, 9, 0⟩, ⟨5, 9, 7, 0⟩, ⟨7, 5, 9, 0⟩, ⟨7, 9, 5, 0⟩, ⟨9, 5, 7, 0⟩, ⟨9, 7, 5, 0⟩], A := (-165146137197341964301992068014496886632736304013400458173135139635200), i := 0, f := 0, σ := ⟨5, 7, 9, 0⟩ }
theorem ok_o138 : feChk2 cert2 o138 = true := by decide +kernel

noncomputable def o139 : FE := { u := ⟨5, 8, 8, 0⟩, cl := [⟨5, 8, 8, 0⟩, ⟨8, 5, 8, 0⟩, ⟨8, 8, 5, 0⟩], A := (-50458913834122867262548890693890488818516697095748393274649681592320), i := 0, f := 0, σ := ⟨5, 8, 8, 0⟩ }
theorem ok_o139 : feChk2 cert2 o139 = true := by decide +kernel

noncomputable def o140 : FE := { u := ⟨5, 8, 8, 1⟩, cl := [⟨5, 8, 8, 1⟩, ⟨8, 5, 8, 1⟩, ⟨8, 8, 5, 1⟩], A := (-2202925396236129533217617340794591369468560987550094664242384863232000), i := 0, f := 0, σ := ⟨5, 8, 8, 1⟩ }
theorem ok_o140 : feChk2 cert2 o140 = true := by decide +kernel

noncomputable def o141 : FE := { u := ⟨5, 8, 9, 0⟩, cl := [⟨5, 8, 9, 0⟩, ⟨5, 9, 8, 0⟩, ⟨8, 5, 9, 0⟩, ⟨8, 9, 5, 0⟩, ⟨9, 5, 8, 0⟩, ⟨9, 8, 5, 0⟩], A := (-4085987219750666341245073958190024995364599838633920206539179478220800), i := 0, f := 0, σ := ⟨5, 8, 9, 0⟩ }
theorem ok_o141 : feChk2 cert2 o141 = true := by decide +kernel

noncomputable def o142 : FE := { u := ⟨6, 6, 6, 0⟩, cl := [⟨6, 6, 6, 0⟩], A := (-722026543889697406636519567382970294501761997747727364649054633984), i := 0, f := 0, σ := ⟨6, 6, 6, 0⟩ }
theorem ok_o142 : feChk2 cert2 o142 = true := by decide +kernel

noncomputable def o143 : FE := { u := ⟨6, 6, 6, 1⟩, cl := [⟨6, 6, 6, 1⟩], A := (-313376068781143380184440328048732254981607062737956654306358722560), i := 0, f := 0, σ := ⟨6, 6, 6, 1⟩ }
theorem ok_o143 : feChk2 cert2 o143 = true := by decide +kernel

noncomputable def E17 : List FE := [o136, o137, o138, o139, o140, o141, o142, o143]

theorem ok_E17 : E17.all (feChk2 cert2) = true := by
  simp only [E17, List.all_cons, List.all_nil, ok_o136, ok_o137, ok_o138, ok_o139, ok_o140, ok_o141, ok_o142, ok_o143, Bool.and_true]

end TripleSum.A22
