import WeightBound.A27.Rows
/-! Orbit values, chunk 24 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o192 : FE := { u := ⟨5, 10, 10, 0⟩, cl := [⟨5, 10, 10, 0⟩, ⟨10, 5, 10, 0⟩, ⟨10, 10, 5, 0⟩], A := (-786291042491574142231529590298222002176000), i := 0, f := 0, σ := ⟨5, 10, 10, 0⟩ }
theorem ok_o192 : feChk cert o192 = true := by decide +kernel

noncomputable def o193 : FE := { u := ⟨5, 10, 10, 1⟩, cl := [⟨5, 10, 10, 1⟩, ⟨10, 5, 10, 1⟩, ⟨10, 10, 5, 1⟩], A := (-863549204540174891644215209973556602470400), i := 0, f := 0, σ := ⟨5, 10, 10, 1⟩ }
theorem ok_o193 : feChk cert o193 = true := by decide +kernel

noncomputable def o194 : FE := { u := ⟨5, 10, 10, 2⟩, cl := [⟨5, 10, 10, 2⟩, ⟨10, 5, 10, 2⟩, ⟨10, 10, 5, 2⟩], A := (-4069776699697166669092978228710290227200000), i := 0, f := 0, σ := ⟨5, 10, 10, 2⟩ }
theorem ok_o194 : feChk cert o194 = true := by decide +kernel

noncomputable def o195 : FE := { u := ⟨5, 10, 11, 0⟩, cl := [⟨5, 10, 11, 0⟩, ⟨5, 11, 10, 0⟩, ⟨10, 5, 11, 0⟩, ⟨10, 11, 5, 0⟩, ⟨11, 5, 10, 0⟩, ⟨11, 10, 5, 0⟩], A := (-91395074300897229280309381046829318144000), i := 0, f := 0, σ := ⟨5, 10, 11, 0⟩ }
theorem ok_o195 : feChk cert o195 = true := by decide +kernel

noncomputable def o196 : FE := { u := ⟨5, 10, 11, 1⟩, cl := [⟨5, 10, 11, 1⟩, ⟨5, 11, 10, 1⟩, ⟨10, 5, 11, 1⟩, ⟨10, 11, 5, 1⟩, ⟨11, 5, 10, 1⟩, ⟨11, 10, 5, 1⟩], A := (-36524690011990410504587579751784293335040000), i := 0, f := 0, σ := ⟨5, 10, 11, 1⟩ }
theorem ok_o196 : feChk cert o196 = true := by decide +kernel

noncomputable def o197 : FE := { u := ⟨5, 10, 12, 0⟩, cl := [⟨5, 10, 12, 0⟩, ⟨5, 12, 10, 0⟩, ⟨10, 5, 12, 0⟩, ⟨10, 12, 5, 0⟩, ⟨12, 5, 10, 0⟩, ⟨12, 10, 5, 0⟩], A := (-6171113029419566760126871454510371441402183680000), i := 0, f := 0, σ := ⟨5, 10, 12, 0⟩ }
theorem ok_o197 : feChk cert o197 = true := by decide +kernel

noncomputable def o198 : FE := { u := ⟨5, 11, 11, 0⟩, cl := [⟨5, 11, 11, 0⟩, ⟨11, 5, 11, 0⟩, ⟨11, 11, 5, 0⟩], A := (-237934563553984205645903679572586478436352000), i := 0, f := 0, σ := ⟨5, 11, 11, 0⟩ }
theorem ok_o198 : feChk cert o198 = true := by decide +kernel

noncomputable def o199 : FE := { u := ⟨6, 6, 6, 0⟩, cl := [⟨6, 6, 6, 0⟩], A := (-5326437641565945105951314546702753464320000), i := 0, f := 0, σ := ⟨6, 6, 6, 0⟩ }
theorem ok_o199 : feChk cert o199 = true := by decide +kernel

noncomputable def E24 : List FE := [o192, o193, o194, o195, o196, o197, o198, o199]

theorem ok_E24 : E24.all (feChk cert) = true := by
  simp only [E24, List.all_cons, List.all_nil, ok_o192, ok_o193, ok_o194, ok_o195, ok_o196, ok_o197, ok_o198, ok_o199, Bool.and_true]

end TripleSum.A27
