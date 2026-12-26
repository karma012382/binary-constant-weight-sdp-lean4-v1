import WeightBound.A28.Rows
/-! Orbit values, chunk 53 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o424 : FE := { u := ⟨8, 8, 9, 1⟩, cl := [⟨8, 8, 9, 1⟩, ⟨8, 9, 8, 1⟩, ⟨9, 8, 8, 1⟩], A := (-36297480316274754918073503865847895403991922924405239367889923217667893411971072000), i := 0, f := 0, σ := ⟨8, 8, 9, 1⟩ }
theorem ok_o424 : feChk2 cert2 o424 = true := by decide +kernel

noncomputable def o425 : FE := { u := ⟨8, 8, 9, 2⟩, cl := [⟨8, 8, 9, 2⟩, ⟨8, 9, 8, 2⟩, ⟨9, 8, 8, 2⟩], A := (-36297505728031315164174878587042217700177528464193648338097675471510595387470643200), i := 0, f := 0, σ := ⟨8, 8, 9, 2⟩ }
theorem ok_o425 : feChk2 cert2 o425 = true := by decide +kernel

noncomputable def o426 : FE := { u := ⟨8, 8, 9, 3⟩, cl := [⟨8, 8, 9, 3⟩, ⟨8, 9, 8, 3⟩, ⟨9, 8, 8, 3⟩], A := (-425624782580183751631111319083425614310282351936284200938806453216318440398127104000), i := 0, f := 0, σ := ⟨8, 8, 9, 3⟩ }
theorem ok_o426 : feChk2 cert2 o426 = true := by decide +kernel

noncomputable def o427 : FE := { u := ⟨8, 8, 10, 0⟩, cl := [⟨8, 8, 10, 0⟩, ⟨8, 10, 8, 0⟩, ⟨10, 8, 8, 0⟩], A := (-480843463429468666048986583518006384114969364484205176825469645099020087041248460800), i := 0, f := 0, σ := ⟨8, 8, 10, 0⟩ }
theorem ok_o427 : feChk2 cert2 o427 = true := by decide +kernel

noncomputable def o428 : FE := { u := ⟨8, 8, 10, 1⟩, cl := [⟨8, 8, 10, 1⟩, ⟨8, 10, 8, 1⟩, ⟨10, 8, 8, 1⟩], A := (-125862898742748206364197607294867705416578076877653982095835293561468517592596480000), i := 0, f := 0, σ := ⟨8, 8, 10, 1⟩ }
theorem ok_o428 : feChk2 cert2 o428 = true := by decide +kernel

noncomputable def o429 : FE := { u := ⟨8, 8, 10, 2⟩, cl := [⟨8, 8, 10, 2⟩, ⟨8, 10, 8, 2⟩, ⟨10, 8, 8, 2⟩], A := (-480846942305374040321374205168082736532221709051593161940573026225155127139683532800), i := 0, f := 0, σ := ⟨8, 8, 10, 2⟩ }
theorem ok_o429 : feChk2 cert2 o429 = true := by decide +kernel

noncomputable def o430 : FE := { u := ⟨8, 8, 11, 0⟩, cl := [⟨8, 8, 11, 0⟩, ⟨8, 11, 8, 0⟩, ⟨11, 8, 8, 0⟩], A := (-1019109588150775984662467130858610444460767183384605992792822135477349896064860160000), i := 0, f := 0, σ := ⟨8, 8, 11, 0⟩ }
theorem ok_o430 : feChk2 cert2 o430 = true := by decide +kernel

noncomputable def o431 : FE := { u := ⟨8, 8, 11, 1⟩, cl := [⟨8, 8, 11, 1⟩, ⟨8, 11, 8, 1⟩, ⟨11, 8, 8, 1⟩], A := (-1019117774720075687237322866469537394000454044692461611471207116063073943892787200000), i := 0, f := 0, σ := ⟨8, 8, 11, 1⟩ }
theorem ok_o431 : feChk2 cert2 o431 = true := by decide +kernel

noncomputable def E53 : List FE := [o424, o425, o426, o427, o428, o429, o430, o431]

theorem ok_E53 : E53.all (feChk2 cert2) = true := by
  simp only [E53, List.all_cons, List.all_nil, ok_o424, ok_o425, ok_o426, ok_o427, ok_o428, ok_o429, ok_o430, ok_o431, Bool.and_true]

end TripleSum.A28
