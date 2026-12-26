import WeightBound.A28.Rows
/-! Orbit values, chunk 26 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o208 : FE := { u := ⟨5, 9, 9, 0⟩, cl := [⟨5, 9, 9, 0⟩, ⟨9, 5, 9, 0⟩, ⟨9, 9, 5, 0⟩], A := (-6308995662380449628557798533064649480074495195463394839381491052424048402678519882055680000), i := 0, f := 0, σ := ⟨5, 9, 9, 0⟩ }
theorem ok_o208 : feChk2 cert2 o208 = true := by decide +kernel

noncomputable def o209 : FE := { u := ⟨5, 9, 9, 1⟩, cl := [⟨5, 9, 9, 1⟩, ⟨9, 5, 9, 1⟩, ⟨9, 9, 5, 1⟩], A := (-1433963912042752019027603948408140682493401659857681405603704032622331512174621491200), i := 0, f := 0, σ := ⟨5, 9, 9, 1⟩ }
theorem ok_o209 : feChk2 cert2 o209 = true := by decide +kernel

noncomputable def o210 : FE := { u := ⟨5, 9, 9, 2⟩, cl := [⟨5, 9, 9, 2⟩, ⟨9, 5, 9, 2⟩, ⟨9, 9, 5, 2⟩], A := (-159266525021269091877145008257674508451851940399540047748699638562542838388831027200), i := 0, f := 0, σ := ⟨5, 9, 9, 2⟩ }
theorem ok_o210 : feChk2 cert2 o210 = true := by decide +kernel

noncomputable def o211 : FE := { u := ⟨5, 9, 9, 3⟩, cl := [⟨5, 9, 9, 3⟩, ⟨9, 5, 9, 3⟩, ⟨9, 9, 5, 3⟩], A := (-159266752146467016747590258868057236967437718942208500985174783716833917940426342400), i := 0, f := 0, σ := ⟨5, 9, 9, 3⟩ }
theorem ok_o211 : feChk2 cert2 o211 = true := by decide +kernel

noncomputable def o212 : FE := { u := ⟨5, 9, 9, 4⟩, cl := [⟨5, 9, 9, 4⟩, ⟨9, 5, 9, 4⟩, ⟨9, 9, 5, 4⟩], A := (-1433976240126821069924630512277790078450305456498884124909469570170153678080573440000), i := 0, f := 0, σ := ⟨5, 9, 9, 4⟩ }
theorem ok_o212 : feChk2 cert2 o212 = true := by decide +kernel

noncomputable def o213 : FE := { u := ⟨5, 9, 9, 5⟩, cl := [⟨5, 9, 9, 5⟩, ⟨9, 5, 9, 5⟩, ⟨9, 9, 5, 5⟩], A := (-6310111131463965571909901907433497754777986093069004065428551200016364656256184987156480000), i := 0, f := 0, σ := ⟨5, 9, 9, 5⟩ }
theorem ok_o213 : feChk2 cert2 o213 = true := by decide +kernel

noncomputable def o214 : FE := { u := ⟨5, 9, 10, 0⟩, cl := [⟨5, 9, 10, 0⟩, ⟨5, 10, 9, 0⟩, ⟨9, 5, 10, 0⟩, ⟨9, 10, 5, 0⟩, ⟨10, 5, 9, 0⟩, ⟨10, 9, 5, 0⟩], A := (-111459724063591863374883761313448589804512808095615743835886929443890573798692356096000), i := 0, f := 0, σ := ⟨5, 9, 10, 0⟩ }
theorem ok_o214 : feChk2 cert2 o214 = true := by decide +kernel

noncomputable def o215 : FE := { u := ⟨5, 9, 10, 1⟩, cl := [⟨5, 9, 10, 1⟩, ⟨5, 10, 9, 1⟩, ⟨9, 5, 10, 1⟩, ⟨9, 10, 5, 1⟩, ⟨10, 5, 9, 1⟩, ⟨10, 9, 5, 1⟩], A := (-2392594845253316371632580317982352669431834168504101770242998483959758011774900633600), i := 0, f := 0, σ := ⟨5, 9, 10, 1⟩ }
theorem ok_o215 : feChk2 cert2 o215 = true := by decide +kernel

noncomputable def E26 : List FE := [o208, o209, o210, o211, o212, o213, o214, o215]

theorem ok_E26 : E26.all (feChk2 cert2) = true := by
  simp only [E26, List.all_cons, List.all_nil, ok_o208, ok_o209, ok_o210, ok_o211, ok_o212, ok_o213, ok_o214, ok_o215, Bool.and_true]

end TripleSum.A28
