import WeightBound.A27.Rows
/-! Orbit values, chunk 33 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o264 : FE := { u := ⟨6, 9, 9, 1⟩, cl := [⟨6, 9, 9, 1⟩, ⟨9, 6, 9, 1⟩, ⟨9, 9, 6, 1⟩], A := (-922326820936464359284843509131614617600), i := 0, f := 0, σ := ⟨6, 9, 9, 1⟩ }
theorem ok_o264 : feChk cert o264 = true := by decide +kernel

noncomputable def o265 : FE := { u := ⟨6, 9, 9, 2⟩, cl := [⟨6, 9, 9, 2⟩, ⟨9, 6, 9, 2⟩, ⟨9, 9, 6, 2⟩], A := (-21031518620911313321006003619555704832000), i := 0, f := 0, σ := ⟨6, 9, 9, 2⟩ }
theorem ok_o265 : feChk cert o265 = true := by decide +kernel

noncomputable def o266 : FE := { u := ⟨6, 9, 9, 3⟩, cl := [⟨6, 9, 9, 3⟩, ⟨9, 6, 9, 3⟩, ⟨9, 9, 6, 3⟩], A := (-123756122087837801015289556868691841253376000), i := 0, f := 0, σ := ⟨6, 9, 9, 3⟩ }
theorem ok_o266 : feChk cert o266 = true := by decide +kernel

noncomputable def o267 : FE := { u := ⟨6, 9, 10, 0⟩, cl := [⟨6, 9, 10, 0⟩, ⟨6, 10, 9, 0⟩, ⟨9, 6, 10, 0⟩, ⟨9, 10, 6, 0⟩, ⟨10, 6, 9, 0⟩, ⟨10, 9, 6, 0⟩], A := (-7804000398157464758162717505044348928000), i := 0, f := 0, σ := ⟨6, 9, 10, 0⟩ }
theorem ok_o267 : feChk cert o267 = true := by decide +kernel

noncomputable def o268 : FE := { u := ⟨6, 9, 10, 1⟩, cl := [⟨6, 9, 10, 1⟩, ⟨6, 10, 9, 1⟩, ⟨9, 6, 10, 1⟩, ⟨9, 10, 6, 1⟩, ⟨10, 6, 9, 1⟩, ⟨10, 9, 6, 1⟩], A := (-4414882697033597411737904686791917568000), i := 0, f := 0, σ := ⟨6, 9, 10, 1⟩ }
theorem ok_o268 : feChk cert o268 = true := by decide +kernel

noncomputable def o269 : FE := { u := ⟨6, 9, 10, 2⟩, cl := [⟨6, 9, 10, 2⟩, ⟨6, 10, 9, 2⟩, ⟨9, 6, 10, 2⟩, ⟨9, 10, 6, 2⟩, ⟨10, 6, 9, 2⟩, ⟨10, 9, 6, 2⟩], A := (-2121716106970150758323062583569302945792000), i := 0, f := 0, σ := ⟨6, 9, 10, 2⟩ }
theorem ok_o269 : feChk cert o269 = true := by decide +kernel

noncomputable def o270 : FE := { u := ⟨6, 9, 11, 0⟩, cl := [⟨6, 9, 11, 0⟩, ⟨6, 11, 9, 0⟩, ⟨9, 6, 11, 0⟩, ⟨9, 11, 6, 0⟩, ⟨11, 6, 9, 0⟩, ⟨11, 9, 6, 0⟩], A := (-89101611734685475915690633902925283328000), i := 0, f := 0, σ := ⟨6, 9, 11, 0⟩ }
theorem ok_o270 : feChk cert o270 = true := by decide +kernel

noncomputable def o271 : FE := { u := ⟨6, 9, 11, 1⟩, cl := [⟨6, 9, 11, 1⟩, ⟨6, 11, 9, 1⟩, ⟨9, 6, 11, 1⟩, ⟨9, 11, 6, 1⟩, ⟨11, 6, 9, 1⟩, ⟨11, 9, 6, 1⟩], A := 12530553900711844127004085243890106368000, i := 6, f := 90, σ := ⟨6, 9, 11, 1⟩ }
theorem ok_o271 : feChk cert o271 = true := by decide +kernel

noncomputable def E33 : List FE := [o264, o265, o266, o267, o268, o269, o270, o271]

theorem ok_E33 : E33.all (feChk cert) = true := by
  simp only [E33, List.all_cons, List.all_nil, ok_o264, ok_o265, ok_o266, ok_o267, ok_o268, ok_o269, ok_o270, ok_o271, Bool.and_true]

end TripleSum.A27
