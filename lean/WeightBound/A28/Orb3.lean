import WeightBound.A28.Rows
/-! Orbit values, chunk 3 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o24 : FE := { u := ⟨4, 4, 7, 6⟩, cl := [⟨4, 4, 7, 6⟩, ⟨4, 7, 4, 6⟩, ⟨7, 4, 4, 6⟩], A := (-485718132748814383974808774195547347693981161643114967785988860889571864309714124800), i := 0, f := 0, σ := ⟨4, 4, 7, 6⟩ }
theorem ok_o24 : feChk2 cert2 o24 = true := by decide +kernel

noncomputable def o25 : FE := { u := ⟨4, 4, 7, 7⟩, cl := [⟨4, 4, 7, 7⟩, ⟨4, 7, 4, 7⟩, ⟨7, 4, 4, 7⟩], A := (-485712350340229803389296790279534942305015773984633084817459734731422952048295936000), i := 0, f := 0, σ := ⟨4, 4, 7, 7⟩ }
theorem ok_o25 : feChk2 cert2 o25 = true := by decide +kernel

noncomputable def o26 : FE := { u := ⟨4, 4, 8, 6⟩, cl := [⟨4, 4, 8, 6⟩, ⟨4, 8, 4, 6⟩, ⟨8, 4, 4, 6⟩], A := (-831581555243154017237338610783551053232208707615564103709289869329299844827290009600), i := 0, f := 0, σ := ⟨4, 4, 8, 6⟩ }
theorem ok_o26 : feChk2 cert2 o26 = true := by decide +kernel

noncomputable def o27 : FE := { u := ⟨4, 5, 5, 5⟩, cl := [⟨4, 5, 5, 5⟩, ⟨5, 4, 5, 5⟩, ⟨5, 5, 4, 5⟩], A := (-30275595298976930166788025482822937941014269004718862376377429846389975610524958720000), i := 0, f := 0, σ := ⟨4, 5, 5, 5⟩ }
theorem ok_o27 : feChk2 cert2 o27 = true := by decide +kernel

noncomputable def o28 : FE := { u := ⟨4, 5, 5, 6⟩, cl := [⟨4, 5, 5, 6⟩, ⟨5, 4, 5, 6⟩, ⟨5, 5, 4, 6⟩], A := (-1791083753053457551408407172311614954120064334481151754519572707133118261132630425600), i := 0, f := 0, σ := ⟨4, 5, 5, 6⟩ }
theorem ok_o28 : feChk2 cert2 o28 = true := by decide +kernel

noncomputable def o29 : FE := { u := ⟨4, 5, 5, 7⟩, cl := [⟨4, 5, 5, 7⟩, ⟨5, 4, 5, 7⟩, ⟨5, 5, 4, 7⟩], A := (-520487433206331934440983143049888264902300096462492836186309493737812759650133606400), i := 0, f := 0, σ := ⟨4, 5, 5, 7⟩ }
theorem ok_o29 : feChk2 cert2 o29 = true := by decide +kernel

noncomputable def o30 : FE := { u := ⟨4, 5, 5, 8⟩, cl := [⟨4, 5, 5, 8⟩, ⟨5, 4, 5, 8⟩, ⟨5, 5, 4, 8⟩], A := (-1791177883056518400813367048310620447827395999377119086776489300306224080958259200000), i := 0, f := 0, σ := ⟨4, 5, 5, 8⟩ }
theorem ok_o30 : feChk2 cert2 o30 = true := by decide +kernel

noncomputable def o31 : FE := { u := ⟨4, 5, 5, 9⟩, cl := [⟨4, 5, 5, 9⟩, ⟨5, 4, 5, 9⟩, ⟨5, 5, 4, 9⟩], A := (-30277848208714913245037723779096953472948993581739309377138208443814453483363368960000), i := 0, f := 0, σ := ⟨4, 5, 5, 9⟩ }
theorem ok_o31 : feChk2 cert2 o31 = true := by decide +kernel

noncomputable def E3 : List FE := [o24, o25, o26, o27, o28, o29, o30, o31]

theorem ok_E3 : E3.all (feChk2 cert2) = true := by
  simp only [E3, List.all_cons, List.all_nil, ok_o24, ok_o25, ok_o26, ok_o27, ok_o28, ok_o29, ok_o30, ok_o31, Bool.and_true]

end TripleSum.A28
