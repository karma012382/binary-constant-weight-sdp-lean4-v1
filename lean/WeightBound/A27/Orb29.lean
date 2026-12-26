import WeightBound.A27.Rows
/-! Orbit values, chunk 29 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o232 : FE := { u := ⟨6, 7, 7, 5⟩, cl := [⟨6, 7, 7, 5⟩, ⟨7, 6, 7, 5⟩, ⟨7, 7, 6, 5⟩], A := (-656472374007656421294731868156229217691893760000), i := 0, f := 0, σ := ⟨6, 7, 7, 5⟩ }
theorem ok_o232 : feChk cert o232 = true := by decide +kernel

noncomputable def o233 : FE := { u := ⟨6, 7, 8, 0⟩, cl := [⟨6, 7, 8, 0⟩, ⟨6, 8, 7, 0⟩, ⟨7, 6, 8, 0⟩, ⟨7, 8, 6, 0⟩, ⟨8, 6, 7, 0⟩, ⟨8, 7, 6, 0⟩], A := (-7198118763648543131475610344483717120000), i := 0, f := 0, σ := ⟨6, 7, 8, 0⟩ }
theorem ok_o233 : feChk cert o233 = true := by decide +kernel

noncomputable def o234 : FE := { u := ⟨6, 7, 8, 1⟩, cl := [⟨6, 7, 8, 1⟩, ⟨6, 8, 7, 1⟩, ⟨7, 6, 8, 1⟩, ⟨7, 8, 6, 1⟩, ⟨8, 6, 7, 1⟩, ⟨8, 7, 6, 1⟩], A := 1245334445760798474432786036110131200, i := 7, f := 205800, σ := ⟨7, 6, 8, 1⟩ }
theorem ok_o234 : feChk cert o234 = true := by decide +kernel

noncomputable def o235 : FE := { u := ⟨6, 7, 8, 2⟩, cl := [⟨6, 7, 8, 2⟩, ⟨6, 8, 7, 2⟩, ⟨7, 6, 8, 2⟩, ⟨7, 8, 6, 2⟩, ⟨8, 6, 7, 2⟩, ⟨8, 7, 6, 2⟩], A := (-46591150331941633857778124863832064000), i := 0, f := 0, σ := ⟨6, 7, 8, 2⟩ }
theorem ok_o235 : feChk cert o235 = true := by decide +kernel

noncomputable def o236 : FE := { u := ⟨6, 7, 8, 3⟩, cl := [⟨6, 7, 8, 3⟩, ⟨6, 8, 7, 3⟩, ⟨7, 6, 8, 3⟩, ⟨7, 8, 6, 3⟩, ⟨8, 6, 7, 3⟩, ⟨8, 7, 6, 3⟩], A := (-56008911384438414013903206880169164800), i := 0, f := 0, σ := ⟨6, 7, 8, 3⟩ }
theorem ok_o236 : feChk cert o236 = true := by decide +kernel

noncomputable def o237 : FE := { u := ⟨6, 7, 8, 4⟩, cl := [⟨6, 7, 8, 4⟩, ⟨6, 8, 7, 4⟩, ⟨7, 6, 8, 4⟩, ⟨7, 8, 6, 4⟩, ⟨8, 6, 7, 4⟩, ⟨8, 7, 6, 4⟩], A := 5085418640284085420462368052836564992000, i := 7, f := 2940, σ := ⟨7, 6, 8, 4⟩ }
theorem ok_o237 : feChk cert o237 = true := by decide +kernel

noncomputable def o238 : FE := { u := ⟨6, 7, 9, 0⟩, cl := [⟨6, 7, 9, 0⟩, ⟨6, 9, 7, 0⟩, ⟨7, 6, 9, 0⟩, ⟨7, 9, 6, 0⟩, ⟨9, 6, 7, 0⟩, ⟨9, 7, 6, 0⟩], A := (-2089384637654692831471522047816892416000), i := 0, f := 0, σ := ⟨6, 7, 9, 0⟩ }
theorem ok_o238 : feChk cert o238 = true := by decide +kernel

noncomputable def o239 : FE := { u := ⟨6, 7, 9, 1⟩, cl := [⟨6, 7, 9, 1⟩, ⟨6, 9, 7, 1⟩, ⟨7, 6, 9, 1⟩, ⟨7, 9, 6, 1⟩, ⟨9, 6, 7, 1⟩, ⟨9, 7, 6, 1⟩], A := (-270405689810659595634200904462237696000), i := 0, f := 0, σ := ⟨6, 7, 9, 1⟩ }
theorem ok_o239 : feChk cert o239 = true := by decide +kernel

noncomputable def E29 : List FE := [o232, o233, o234, o235, o236, o237, o238, o239]

theorem ok_E29 : E29.all (feChk cert) = true := by
  simp only [E29, List.all_cons, List.all_nil, ok_o232, ok_o233, ok_o234, ok_o235, ok_o236, ok_o237, ok_o238, ok_o239, Bool.and_true]

end TripleSum.A27
