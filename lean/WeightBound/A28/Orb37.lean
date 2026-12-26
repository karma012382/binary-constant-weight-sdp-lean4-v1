import WeightBound.A28.Rows
/-! Orbit values, chunk 37 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o296 : FE := { u := ⟨6, 7, 12, 2⟩, cl := [⟨6, 7, 12, 2⟩, ⟨6, 12, 7, 2⟩, ⟨7, 6, 12, 2⟩, ⟨7, 12, 6, 2⟩, ⟨12, 6, 7, 2⟩, ⟨12, 7, 6, 2⟩], A := (-23249486186342990944433306181908544349982941539678965055474511166372999187388170240000), i := 0, f := 0, σ := ⟨6, 7, 12, 2⟩ }
theorem ok_o296 : feChk2 cert2 o296 = true := by decide +kernel

noncomputable def o297 : FE := { u := ⟨6, 7, 13, 1⟩, cl := [⟨6, 7, 13, 1⟩, ⟨6, 13, 7, 1⟩, ⟨7, 6, 13, 1⟩, ⟨7, 13, 6, 1⟩, ⟨13, 6, 7, 1⟩, ⟨13, 7, 6, 1⟩], A := (-571228761374944600828645280032207657581292391342814501039309153160996461008400427253760000), i := 0, f := 0, σ := ⟨6, 7, 13, 1⟩ }
theorem ok_o297 : feChk2 cert2 o297 = true := by decide +kernel

noncomputable def o298 : FE := { u := ⟨6, 8, 8, 0⟩, cl := [⟨6, 8, 8, 0⟩, ⟨8, 6, 8, 0⟩, ⟨8, 8, 6, 0⟩], A := (-5956556736417349483074590074610222896249152270550118486483501969075042423937131190681600000), i := 0, f := 0, σ := ⟨6, 8, 8, 0⟩ }
theorem ok_o298 : feChk2 cert2 o298 = true := by decide +kernel

noncomputable def o299 : FE := { u := ⟨6, 8, 8, 1⟩, cl := [⟨6, 8, 8, 1⟩, ⟨8, 6, 8, 1⟩, ⟨8, 8, 6, 1⟩], A := (-615150623132188627700523855305716855547926590960350800252749501797661163326013440000), i := 0, f := 0, σ := ⟨6, 8, 8, 1⟩ }
theorem ok_o299 : feChk2 cert2 o299 = true := by decide +kernel

noncomputable def o300 : FE := { u := ⟨6, 8, 8, 2⟩, cl := [⟨6, 8, 8, 2⟩, ⟨8, 6, 8, 2⟩, ⟨8, 8, 6, 2⟩], A := (-23430660643182801972282470371115145571195209662321787710074025722815097477980487680), i := 0, f := 0, σ := ⟨6, 8, 8, 2⟩ }
theorem ok_o300 : feChk2 cert2 o300 = true := by decide +kernel

noncomputable def o301 : FE := { u := ⟨6, 8, 8, 3⟩, cl := [⟨6, 8, 8, 3⟩, ⟨8, 6, 8, 3⟩, ⟨8, 8, 6, 3⟩], A := (-8304842634896939812971026737614549323579263612019804293545140314154022503605862400), i := 0, f := 0, σ := ⟨6, 8, 8, 3⟩ }
theorem ok_o301 : feChk2 cert2 o301 = true := by decide +kernel

noncomputable def o302 : FE := { u := ⟨6, 8, 8, 4⟩, cl := [⟨6, 8, 8, 4⟩, ⟨8, 6, 8, 4⟩, ⟨8, 8, 6, 4⟩], A := (-23430846234982412307244304233776430042973702734752016649546064328828917677272596480), i := 0, f := 0, σ := ⟨6, 8, 8, 4⟩ }
theorem ok_o302 : feChk2 cert2 o302 = true := by decide +kernel

noncomputable def o303 : FE := { u := ⟨6, 8, 8, 5⟩, cl := [⟨6, 8, 8, 5⟩, ⟨8, 6, 8, 5⟩, ⟨8, 8, 6, 5⟩], A := (-615156267616235969015131130428363318052148073498761711452710036587608563966279680000), i := 0, f := 0, σ := ⟨6, 8, 8, 5⟩ }
theorem ok_o303 : feChk2 cert2 o303 = true := by decide +kernel

noncomputable def E37 : List FE := [o296, o297, o298, o299, o300, o301, o302, o303]

theorem ok_E37 : E37.all (feChk2 cert2) = true := by
  simp only [E37, List.all_cons, List.all_nil, ok_o296, ok_o297, ok_o298, ok_o299, ok_o300, ok_o301, ok_o302, ok_o303, Bool.and_true]

end TripleSum.A28
