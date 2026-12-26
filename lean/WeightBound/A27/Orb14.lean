import WeightBound.A27.Rows
/-! Orbit values, chunk 14 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o112 : FE := { u := ⟨5, 5, 6, 4⟩, cl := [⟨5, 5, 6, 4⟩, ⟨5, 6, 5, 4⟩, ⟨6, 5, 5, 4⟩], A := (-6285680855763385998637186588515867033600), i := 0, f := 0, σ := ⟨5, 5, 6, 4⟩ }
theorem ok_o112 : feChk cert o112 = true := by decide +kernel

noncomputable def o113 : FE := { u := ⟨5, 5, 6, 5⟩, cl := [⟨5, 5, 6, 5⟩, ⟨5, 6, 5, 5⟩, ⟨6, 5, 5, 5⟩], A := (-22555439923739114597170227905999300198400), i := 0, f := 0, σ := ⟨5, 5, 6, 5⟩ }
theorem ok_o113 : feChk cert o113 = true := by decide +kernel

noncomputable def o114 : FE := { u := ⟨5, 5, 6, 6⟩, cl := [⟨5, 5, 6, 6⟩, ⟨5, 6, 5, 6⟩, ⟨6, 5, 5, 6⟩], A := (-7875294251666675403350764414690299740160000), i := 0, f := 0, σ := ⟨5, 5, 6, 6⟩ }
theorem ok_o114 : feChk cert o114 = true := by decide +kernel

noncomputable def o115 : FE := { u := ⟨5, 5, 7, 2⟩, cl := [⟨5, 5, 7, 2⟩, ⟨5, 7, 5, 2⟩, ⟨7, 5, 5, 2⟩], A := (-127926140801384149640364439689627058342723584000), i := 0, f := 0, σ := ⟨5, 5, 7, 2⟩ }
theorem ok_o115 : feChk cert o115 = true := by decide +kernel

noncomputable def o116 : FE := { u := ⟨5, 5, 7, 3⟩, cl := [⟨5, 5, 7, 3⟩, ⟨5, 7, 5, 3⟩, ⟨7, 5, 5, 3⟩], A := (-30479264886583905870943078437372045557760), i := 0, f := 0, σ := ⟨5, 5, 7, 3⟩ }
theorem ok_o116 : feChk cert o116 = true := by decide +kernel

noncomputable def o117 : FE := { u := ⟨5, 5, 7, 4⟩, cl := [⟨5, 5, 7, 4⟩, ⟨5, 7, 5, 4⟩, ⟨7, 5, 5, 4⟩], A := (-11636959684222218599969572397808604938240), i := 0, f := 0, σ := ⟨5, 5, 7, 4⟩ }
theorem ok_o117 : feChk cert o117 = true := by decide +kernel

noncomputable def o118 : FE := { u := ⟨5, 5, 7, 5⟩, cl := [⟨5, 5, 7, 5⟩, ⟨5, 7, 5, 5⟩, ⟨7, 5, 5, 5⟩], A := (-43503865673611591748637004816931880960000), i := 0, f := 0, σ := ⟨5, 5, 7, 5⟩ }
theorem ok_o118 : feChk cert o118 = true := by decide +kernel

noncomputable def o119 : FE := { u := ⟨5, 5, 8, 2⟩, cl := [⟨5, 5, 8, 2⟩, ⟨5, 8, 5, 2⟩, ⟨8, 5, 5, 2⟩], A := (-130308400193617262925489092093288644608000), i := 0, f := 0, σ := ⟨5, 5, 8, 2⟩ }
theorem ok_o119 : feChk cert o119 = true := by decide +kernel

noncomputable def E14 : List FE := [o112, o113, o114, o115, o116, o117, o118, o119]

theorem ok_E14 : E14.all (feChk cert) = true := by
  simp only [E14, List.all_cons, List.all_nil, ok_o112, ok_o113, ok_o114, ok_o115, ok_o116, ok_o117, ok_o118, ok_o119, Bool.and_true]

end TripleSum.A27
