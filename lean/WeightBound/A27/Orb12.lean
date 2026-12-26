import WeightBound.A27.Rows
/-! Orbit values, chunk 12 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o96 : FE := { u := ⟨4, 10, 10, 1⟩, cl := [⟨4, 10, 10, 1⟩, ⟨10, 4, 10, 1⟩, ⟨10, 10, 4, 1⟩], A := (-159486899351353959135743735484248594841600), i := 0, f := 0, σ := ⟨4, 10, 10, 1⟩ }
theorem ok_o96 : feChk cert o96 = true := by decide +kernel

noncomputable def o97 : FE := { u := ⟨4, 10, 10, 2⟩, cl := [⟨4, 10, 10, 2⟩, ⟨10, 4, 10, 2⟩, ⟨10, 10, 4, 2⟩], A := 1152676075644946972100539450280437088256000, i := 4, f := 308, σ := ⟨4, 10, 10, 2⟩ }
theorem ok_o97 : feChk cert o97 = true := by decide +kernel

noncomputable def o98 : FE := { u := ⟨4, 10, 11, 0⟩, cl := [⟨4, 10, 11, 0⟩, ⟨4, 11, 10, 0⟩, ⟨10, 4, 11, 0⟩, ⟨10, 11, 4, 0⟩, ⟨11, 4, 10, 0⟩, ⟨11, 10, 4, 0⟩], A := (-252022843124585547846866611893252705484800), i := 0, f := 0, σ := ⟨4, 10, 11, 0⟩ }
theorem ok_o98 : feChk cert o98 = true := by decide +kernel

noncomputable def o99 : FE := { u := ⟨4, 10, 11, 1⟩, cl := [⟨4, 10, 11, 1⟩, ⟨4, 11, 10, 1⟩, ⟨10, 4, 11, 1⟩, ⟨10, 11, 4, 1⟩, ⟨11, 4, 10, 1⟩, ⟨11, 10, 4, 1⟩], A := (-68385764717535350230654285624104714240000), i := 0, f := 0, σ := ⟨4, 10, 11, 1⟩ }
theorem ok_o99 : feChk cert o99 = true := by decide +kernel

noncomputable def o100 : FE := { u := ⟨4, 10, 12, 0⟩, cl := [⟨4, 10, 12, 0⟩, ⟨4, 12, 10, 0⟩, ⟨10, 4, 12, 0⟩, ⟨10, 12, 4, 0⟩, ⟨12, 4, 10, 0⟩, ⟨12, 10, 4, 0⟩], A := (-1865070224180045452068912133384996072194048000), i := 0, f := 0, σ := ⟨4, 10, 12, 0⟩ }
theorem ok_o100 : feChk cert o100 = true := by decide +kernel

noncomputable def o101 : FE := { u := ⟨4, 11, 11, 0⟩, cl := [⟨4, 11, 11, 0⟩, ⟨11, 4, 11, 0⟩, ⟨11, 11, 4, 0⟩], A := 383990851590758127460881842949907808256000, i := 4, f := 176, σ := ⟨4, 11, 11, 0⟩ }
theorem ok_o101 : feChk cert o101 = true := by decide +kernel

noncomputable def o102 : FE := { u := ⟨4, 11, 11, 1⟩, cl := [⟨4, 11, 11, 1⟩, ⟨11, 4, 11, 1⟩, ⟨11, 11, 4, 1⟩], A := (-24298411256595720604695654609611869126656000), i := 0, f := 0, σ := ⟨4, 11, 11, 1⟩ }
theorem ok_o102 : feChk cert o102 = true := by decide +kernel

noncomputable def o103 : FE := { u := ⟨4, 11, 12, 0⟩, cl := [⟨4, 11, 12, 0⟩, ⟨4, 12, 11, 0⟩, ⟨11, 4, 12, 0⟩, ⟨11, 12, 4, 0⟩, ⟨12, 4, 11, 0⟩, ⟨12, 11, 4, 0⟩], A := (-82459595321321395871463295039268711930265600000), i := 0, f := 0, σ := ⟨4, 11, 12, 0⟩ }
theorem ok_o103 : feChk cert o103 = true := by decide +kernel

noncomputable def E12 : List FE := [o96, o97, o98, o99, o100, o101, o102, o103]

theorem ok_E12 : E12.all (feChk cert) = true := by
  simp only [E12, List.all_cons, List.all_nil, ok_o96, ok_o97, ok_o98, ok_o99, ok_o100, ok_o101, ok_o102, ok_o103, Bool.and_true]

end TripleSum.A27
