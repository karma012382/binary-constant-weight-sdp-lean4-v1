import WeightBound.A27.Rows
/-! Orbit values, chunk 13 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o104 : FE := { u := ⟨5, 5, 5, 2⟩, cl := [⟨5, 5, 5, 2⟩], A := 4936884454505217373261380938928173875200000, i := 5, f := 21, σ := ⟨5, 5, 5, 2⟩ }
theorem ok_o104 : feChk cert o104 = true := by decide +kernel

noncomputable def o105 : FE := { u := ⟨5, 5, 5, 3⟩, cl := [⟨5, 5, 5, 3⟩], A := (-123505412252102537452710312519188213360712744960), i := 0, f := 0, σ := ⟨5, 5, 5, 3⟩ }
theorem ok_o105 : feChk cert o105 = true := by decide +kernel

noncomputable def o106 : FE := { u := ⟨5, 5, 5, 4⟩, cl := [⟨5, 5, 5, 4⟩], A := (-66610373648355213157704411328921164840960), i := 0, f := 0, σ := ⟨5, 5, 5, 4⟩ }
theorem ok_o106 : feChk cert o106 = true := by decide +kernel

noncomputable def o107 : FE := { u := ⟨5, 5, 5, 5⟩, cl := [⟨5, 5, 5, 5⟩], A := (-44815818164588388368064904433973696921600), i := 0, f := 0, σ := ⟨5, 5, 5, 5⟩ }
theorem ok_o107 : feChk cert o107 = true := by decide +kernel

noncomputable def o108 : FE := { u := ⟨5, 5, 5, 6⟩, cl := [⟨5, 5, 5, 6⟩], A := (-124398925495789624979199163027403518771200), i := 0, f := 0, σ := ⟨5, 5, 5, 6⟩ }
theorem ok_o108 : feChk cert o108 = true := by decide +kernel

noncomputable def o109 : FE := { u := ⟨5, 5, 5, 7⟩, cl := [⟨5, 5, 5, 7⟩], A := (-26053551370582232443454047811702979192422400000), i := 0, f := 0, σ := ⟨5, 5, 5, 7⟩ }
theorem ok_o109 : feChk cert o109 = true := by decide +kernel

noncomputable def o110 : FE := { u := ⟨5, 5, 6, 2⟩, cl := [⟨5, 5, 6, 2⟩, ⟨5, 6, 5, 2⟩, ⟨6, 5, 5, 2⟩], A := (-9638977904388278771874453885875650560000), i := 0, f := 0, σ := ⟨5, 5, 6, 2⟩ }
theorem ok_o110 : feChk cert o110 = true := by decide +kernel

noncomputable def o111 : FE := { u := ⟨5, 5, 6, 3⟩, cl := [⟨5, 5, 6, 3⟩, ⟨5, 6, 5, 3⟩, ⟨6, 5, 5, 3⟩], A := (-14490928482750473751178983778953084272640), i := 0, f := 0, σ := ⟨5, 5, 6, 3⟩ }
theorem ok_o111 : feChk cert o111 = true := by decide +kernel

noncomputable def E13 : List FE := [o104, o105, o106, o107, o108, o109, o110, o111]

theorem ok_E13 : E13.all (feChk cert) = true := by
  simp only [E13, List.all_cons, List.all_nil, ok_o104, ok_o105, ok_o106, ok_o107, ok_o108, ok_o109, ok_o110, ok_o111, Bool.and_true]

end TripleSum.A27
