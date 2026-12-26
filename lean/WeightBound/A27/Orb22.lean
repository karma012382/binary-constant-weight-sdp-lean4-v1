import WeightBound.A27.Rows
/-! Orbit values, chunk 22 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o176 : FE := { u := ⟨5, 8, 10, 0⟩, cl := [⟨5, 8, 10, 0⟩, ⟨5, 10, 8, 0⟩, ⟨8, 5, 10, 0⟩, ⟨8, 10, 5, 0⟩, ⟨10, 5, 8, 0⟩, ⟨10, 8, 5, 0⟩], A := (-9078362088264137979581832813392953344000), i := 0, f := 0, σ := ⟨5, 8, 10, 0⟩ }
theorem ok_o176 : feChk cert o176 = true := by decide +kernel

noncomputable def o177 : FE := { u := ⟨5, 8, 10, 1⟩, cl := [⟨5, 8, 10, 1⟩, ⟨5, 10, 8, 1⟩, ⟨8, 5, 10, 1⟩, ⟨8, 10, 5, 1⟩, ⟨10, 5, 8, 1⟩, ⟨10, 8, 5, 1⟩], A := (-11378609436484411740060085073248203571200), i := 0, f := 0, σ := ⟨5, 8, 10, 1⟩ }
theorem ok_o177 : feChk cert o177 = true := by decide +kernel

noncomputable def o178 : FE := { u := ⟨5, 8, 10, 2⟩, cl := [⟨5, 8, 10, 2⟩, ⟨5, 10, 8, 2⟩, ⟨8, 5, 10, 2⟩, ⟨8, 10, 5, 2⟩, ⟨10, 5, 8, 2⟩, ⟨10, 8, 5, 2⟩], A := (-41712308006623402629330040716175343616000), i := 0, f := 0, σ := ⟨5, 8, 10, 2⟩ }
theorem ok_o178 : feChk cert o178 = true := by decide +kernel

noncomputable def o179 : FE := { u := ⟨5, 8, 11, 0⟩, cl := [⟨5, 8, 11, 0⟩, ⟨5, 11, 8, 0⟩, ⟨8, 5, 11, 0⟩, ⟨8, 11, 5, 0⟩, ⟨11, 5, 8, 0⟩, ⟨11, 8, 5, 0⟩], A := 12282243350687498030950249255759616409600, i := 8, f := 2240, σ := ⟨8, 5, 11, 0⟩ }
theorem ok_o179 : feChk cert o179 = true := by decide +kernel

noncomputable def o180 : FE := { u := ⟨5, 8, 11, 1⟩, cl := [⟨5, 8, 11, 1⟩, ⟨5, 11, 8, 1⟩, ⟨8, 5, 11, 1⟩, ⟨8, 11, 5, 1⟩, ⟨11, 5, 8, 1⟩, ⟨11, 8, 5, 1⟩], A := (-63735789890524948511358823382497886208000), i := 0, f := 0, σ := ⟨5, 8, 11, 1⟩ }
theorem ok_o180 : feChk cert o180 = true := by decide +kernel

noncomputable def o181 : FE := { u := ⟨5, 8, 12, 0⟩, cl := [⟨5, 8, 12, 0⟩, ⟨5, 12, 8, 0⟩, ⟨8, 5, 12, 0⟩, ⟨8, 12, 5, 0⟩, ⟨12, 5, 8, 0⟩, ⟨12, 8, 5, 0⟩], A := (-117752085010238617549997554816496298885120000), i := 0, f := 0, σ := ⟨5, 8, 12, 0⟩ }
theorem ok_o181 : feChk cert o181 = true := by decide +kernel

noncomputable def o182 : FE := { u := ⟨5, 9, 9, 0⟩, cl := [⟨5, 9, 9, 0⟩, ⟨9, 5, 9, 0⟩, ⟨9, 9, 5, 0⟩], A := (-95410733594060090477002820804772102144000), i := 0, f := 0, σ := ⟨5, 9, 9, 0⟩ }
theorem ok_o182 : feChk cert o182 = true := by decide +kernel

noncomputable def o183 : FE := { u := ⟨5, 9, 9, 1⟩, cl := [⟨5, 9, 9, 1⟩, ⟨9, 5, 9, 1⟩, ⟨9, 9, 5, 1⟩], A := (-12054311600262348085845405825089352499200), i := 0, f := 0, σ := ⟨5, 9, 9, 1⟩ }
theorem ok_o183 : feChk cert o183 = true := by decide +kernel

noncomputable def E22 : List FE := [o176, o177, o178, o179, o180, o181, o182, o183]

theorem ok_E22 : E22.all (feChk cert) = true := by
  simp only [E22, List.all_cons, List.all_nil, ok_o176, ok_o177, ok_o178, ok_o179, ok_o180, ok_o181, ok_o182, ok_o183, Bool.and_true]

end TripleSum.A27
