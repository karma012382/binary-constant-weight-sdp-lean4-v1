import WeightBound.A28.Rows
/-! Orbit values, chunk 31 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o248 : FE := { u := ⟨6, 6, 6, 8⟩, cl := [⟨6, 6, 6, 8⟩], A := (-10691443163293955470727728177375114522760008210364920567255789806308858041624166400000), i := 0, f := 0, σ := ⟨6, 6, 6, 8⟩ }
theorem ok_o248 : feChk2 cert2 o248 = true := by decide +kernel

noncomputable def o249 : FE := { u := ⟨6, 6, 7, 2⟩, cl := [⟨6, 6, 7, 2⟩, ⟨6, 7, 6, 2⟩, ⟨7, 6, 6, 2⟩], A := (-34587979644336521095305045939454693094852062329153256116401046584971263491230924800000), i := 0, f := 0, σ := ⟨6, 6, 7, 2⟩ }
theorem ok_o249 : feChk2 cert2 o249 = true := by decide +kernel

noncomputable def o250 : FE := { u := ⟨6, 6, 7, 3⟩, cl := [⟨6, 6, 7, 3⟩, ⟨6, 7, 6, 3⟩, ⟨7, 6, 6, 3⟩], A := (-68882504419748056309444826387134028823298238975465937520182741892291343236988928000), i := 0, f := 0, σ := ⟨6, 6, 7, 3⟩ }
theorem ok_o250 : feChk2 cert2 o250 = true := by decide +kernel

noncomputable def o251 : FE := { u := ⟨6, 6, 7, 4⟩, cl := [⟨6, 6, 7, 4⟩, ⟨6, 7, 6, 4⟩, ⟨7, 6, 6, 4⟩], A := (-8832041591908257815093380701596131378252829142364965960809330707286435787209441280), i := 0, f := 0, σ := ⟨6, 6, 7, 4⟩ }
theorem ok_o251 : feChk2 cert2 o251 = true := by decide +kernel

noncomputable def o252 : FE := { u := ⟨6, 6, 7, 5⟩, cl := [⟨6, 6, 7, 5⟩, ⟨6, 7, 6, 5⟩, ⟨7, 6, 6, 5⟩], A := (-8832112194979927605446203824449124445888800672418522500902165821703103716146544640), i := 0, f := 0, σ := ⟨6, 6, 7, 5⟩ }
theorem ok_o252 : feChk2 cert2 o252 = true := by decide +kernel

noncomputable def o253 : FE := { u := ⟨6, 6, 7, 6⟩, cl := [⟨6, 6, 7, 6⟩, ⟨6, 7, 6, 6⟩, ⟨7, 6, 6, 6⟩], A := (-68882924690854586432836537236623239536335062715764004102701061200468834334539776000), i := 0, f := 0, σ := ⟨6, 6, 7, 6⟩ }
theorem ok_o253 : feChk2 cert2 o253 = true := by decide +kernel

noncomputable def o254 : FE := { u := ⟨6, 6, 7, 7⟩, cl := [⟨6, 6, 7, 7⟩, ⟨6, 7, 6, 7⟩, ⟨7, 6, 6, 7⟩], A := (-34566566155315877775635671828408775667405137971500857118004959147902226154200760320000), i := 0, f := 0, σ := ⟨6, 6, 7, 7⟩ }
theorem ok_o254 : feChk2 cert2 o254 = true := by decide +kernel

noncomputable def o255 : FE := { u := ⟨6, 6, 8, 2⟩, cl := [⟨6, 6, 8, 2⟩, ⟨6, 8, 6, 2⟩, ⟨8, 6, 6, 2⟩], A := (-690554498330500021443853985681005816958699503427434825300697501244820761379602432000), i := 0, f := 0, σ := ⟨6, 6, 8, 2⟩ }
theorem ok_o255 : feChk2 cert2 o255 = true := by decide +kernel

noncomputable def E31 : List FE := [o248, o249, o250, o251, o252, o253, o254, o255]

theorem ok_E31 : E31.all (feChk2 cert2) = true := by
  simp only [E31, List.all_cons, List.all_nil, ok_o248, ok_o249, ok_o250, ok_o251, ok_o252, ok_o253, ok_o254, ok_o255, Bool.and_true]

end TripleSum.A28
