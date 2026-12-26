import WeightBound.A22.Rows
/-! Orbit values, chunk 20 (A22). -/
namespace TripleSum.A22
open TripleSum
set_option maxRecDepth 100000

noncomputable def o160 : FE := { u := ⟨7, 7, 7, 1⟩, cl := [⟨7, 7, 7, 1⟩], A := (-464344785933117520571221743335652421486485028293552581315502538752000), i := 0, f := 0, σ := ⟨7, 7, 7, 1⟩ }
theorem ok_o160 : feChk2 cert2 o160 = true := by decide +kernel

noncomputable def o161 : FE := { u := ⟨7, 7, 8, 0⟩, cl := [⟨7, 7, 8, 0⟩, ⟨7, 8, 7, 0⟩, ⟨8, 7, 7, 0⟩], A := (-217378576152561960939139390921777031132721900876875889288142651392000), i := 0, f := 0, σ := ⟨7, 7, 8, 0⟩ }
theorem ok_o161 : feChk2 cert2 o161 = true := by decide +kernel

noncomputable def E20 : List FE := [o160, o161]

theorem ok_E20 : E20.all (feChk2 cert2) = true := by
  simp only [E20, List.all_cons, List.all_nil, ok_o160, ok_o161, Bool.and_true]

end TripleSum.A22
