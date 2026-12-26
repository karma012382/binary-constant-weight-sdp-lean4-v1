import WeightBound.A27.Rows
/-! Orbit values, chunk 20 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o160 : FE := { u := ⟨5, 7, 9, 3⟩, cl := [⟨5, 7, 9, 3⟩, ⟨5, 9, 7, 3⟩, ⟨7, 5, 9, 3⟩, ⟨7, 9, 5, 3⟩, ⟨9, 5, 7, 3⟩, ⟨9, 7, 5, 3⟩], A := (-2356984689501410326704924383670750412800), i := 0, f := 0, σ := ⟨5, 7, 9, 3⟩ }
theorem ok_o160 : feChk cert o160 = true := by decide +kernel

noncomputable def o161 : FE := { u := ⟨5, 7, 10, 0⟩, cl := [⟨5, 7, 10, 0⟩, ⟨5, 10, 7, 0⟩, ⟨7, 5, 10, 0⟩, ⟨7, 10, 5, 0⟩, ⟨10, 5, 7, 0⟩, ⟨10, 7, 5, 0⟩], A := (-6328209437742053651504102452391156121600000), i := 0, f := 0, σ := ⟨5, 7, 10, 0⟩ }
theorem ok_o161 : feChk cert o161 = true := by decide +kernel

noncomputable def o162 : FE := { u := ⟨5, 7, 10, 1⟩, cl := [⟨5, 7, 10, 1⟩, ⟨5, 10, 7, 1⟩, ⟨7, 5, 10, 1⟩, ⟨7, 10, 5, 1⟩, ⟨10, 5, 7, 1⟩, ⟨10, 7, 5, 1⟩], A := (-101493539819472661775679617797857686323200), i := 0, f := 0, σ := ⟨5, 7, 10, 1⟩ }
theorem ok_o162 : feChk cert o162 = true := by decide +kernel

noncomputable def o163 : FE := { u := ⟨5, 7, 10, 2⟩, cl := [⟨5, 7, 10, 2⟩, ⟨5, 10, 7, 2⟩, ⟨7, 5, 10, 2⟩, ⟨7, 10, 5, 2⟩, ⟨10, 5, 7, 2⟩, ⟨10, 7, 5, 2⟩], A := (-68744380290026724112100575423078858752000), i := 0, f := 0, σ := ⟨5, 7, 10, 2⟩ }
theorem ok_o163 : feChk cert o163 = true := by decide +kernel

noncomputable def o164 : FE := { u := ⟨5, 7, 11, 0⟩, cl := [⟨5, 7, 11, 0⟩, ⟨5, 11, 7, 0⟩, ⟨7, 5, 11, 0⟩, ⟨7, 11, 5, 0⟩, ⟨11, 5, 7, 0⟩, ⟨11, 7, 5, 0⟩], A := (-249282318449349743707080062733121486848000), i := 0, f := 0, σ := ⟨5, 7, 11, 0⟩ }
theorem ok_o164 : feChk cert o164 = true := by decide +kernel

noncomputable def o165 : FE := { u := ⟨5, 7, 11, 1⟩, cl := [⟨5, 7, 11, 1⟩, ⟨5, 11, 7, 1⟩, ⟨7, 5, 11, 1⟩, ⟨7, 11, 5, 1⟩, ⟨11, 5, 7, 1⟩, ⟨11, 7, 5, 1⟩], A := (-156649718837645853932466774193867849728000), i := 0, f := 0, σ := ⟨5, 7, 11, 1⟩ }
theorem ok_o165 : feChk cert o165 = true := by decide +kernel

noncomputable def o166 : FE := { u := ⟨5, 7, 12, 0⟩, cl := [⟨5, 7, 12, 0⟩, ⟨5, 12, 7, 0⟩, ⟨7, 5, 12, 0⟩, ⟨7, 12, 5, 0⟩, ⟨12, 5, 7, 0⟩, ⟨12, 7, 5, 0⟩], A := (-2014184108077444509890372691067403762537594880000), i := 0, f := 0, σ := ⟨5, 7, 12, 0⟩ }
theorem ok_o166 : feChk cert o166 = true := by decide +kernel

noncomputable def o167 : FE := { u := ⟨5, 8, 8, 0⟩, cl := [⟨5, 8, 8, 0⟩, ⟨8, 5, 8, 0⟩, ⟨8, 8, 5, 0⟩], A := (-55743952780449726334889594149432354406400), i := 0, f := 0, σ := ⟨5, 8, 8, 0⟩ }
theorem ok_o167 : feChk cert o167 = true := by decide +kernel

noncomputable def E20 : List FE := [o160, o161, o162, o163, o164, o165, o166, o167]

theorem ok_E20 : E20.all (feChk cert) = true := by
  simp only [E20, List.all_cons, List.all_nil, ok_o160, ok_o161, ok_o162, ok_o163, ok_o164, ok_o165, ok_o166, ok_o167, Bool.and_true]

end TripleSum.A27
