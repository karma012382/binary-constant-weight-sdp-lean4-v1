import WeightBound.A28.Rows
/-! Orbit values, chunk 17 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o136 : FE := { u := ⟨5, 5, 7, 5⟩, cl := [⟨5, 5, 7, 5⟩, ⟨5, 7, 5, 5⟩, ⟨7, 5, 5, 5⟩], A := (-244634284399752590376844213703929575801327661604035768369355976906713593088783155200), i := 0, f := 0, σ := ⟨5, 5, 7, 5⟩ }
theorem ok_o136 : feChk2 cert2 o136 = true := by decide +kernel

noncomputable def o137 : FE := { u := ⟨5, 5, 7, 6⟩, cl := [⟨5, 5, 7, 6⟩, ⟨5, 7, 5, 6⟩, ⟨7, 5, 5, 6⟩], A := (-244632252680064308960963632876324342263378674076979139591893681716673434884662886400), i := 0, f := 0, σ := ⟨5, 5, 7, 6⟩ }
theorem ok_o137 : feChk2 cert2 o137 = true := by decide +kernel

noncomputable def o138 : FE := { u := ⟨5, 5, 7, 7⟩, cl := [⟨5, 5, 7, 7⟩, ⟨5, 7, 5, 7⟩, ⟨7, 5, 5, 7⟩], A := (-2033804840690402304343061788443394725053926991826133689543628620117406557369532416000), i := 0, f := 0, σ := ⟨5, 5, 7, 7⟩ }
theorem ok_o138 : feChk2 cert2 o138 = true := by decide +kernel

noncomputable def o139 : FE := { u := ⟨5, 5, 8, 4⟩, cl := [⟨5, 5, 8, 4⟩, ⟨5, 8, 5, 4⟩, ⟨8, 5, 5, 4⟩], A := (-1152368820279759939354420670042691470548721321028489799365366596011677737398829056000), i := 0, f := 0, σ := ⟨5, 5, 8, 4⟩ }
theorem ok_o139 : feChk2 cert2 o139 = true := by decide +kernel

noncomputable def o140 : FE := { u := ⟨5, 5, 8, 5⟩, cl := [⟨5, 5, 8, 5⟩, ⟨5, 8, 5, 5⟩, ⟨8, 5, 5, 5⟩], A := (-269521892381316999447725351847033002544661714735539371707290654969897369296122675200), i := 0, f := 0, σ := ⟨5, 5, 8, 5⟩ }
theorem ok_o140 : feChk2 cert2 o140 = true := by decide +kernel

noncomputable def o141 : FE := { u := ⟨5, 5, 8, 6⟩, cl := [⟨5, 5, 8, 6⟩, ⟨5, 8, 5, 6⟩, ⟨8, 5, 5, 6⟩], A := (-1152406753632401725772767249476239522319392437761838274946671103172184553302261760000), i := 0, f := 0, σ := ⟨5, 5, 8, 6⟩ }
theorem ok_o141 : feChk2 cert2 o141 = true := by decide +kernel

noncomputable def o142 : FE := { u := ⟨5, 5, 9, 4⟩, cl := [⟨5, 5, 9, 4⟩, ⟨5, 9, 5, 4⟩, ⟨9, 5, 5, 4⟩], A := (-1116214649097060991162774001467385348632093573651268211293209047371812312455315456000), i := 0, f := 0, σ := ⟨5, 5, 9, 4⟩ }
theorem ok_o142 : feChk2 cert2 o142 = true := by decide +kernel

noncomputable def o143 : FE := { u := ⟨5, 5, 9, 5⟩, cl := [⟨5, 5, 9, 5⟩, ⟨5, 9, 5, 5⟩, ⟨9, 5, 5, 5⟩], A := (-1116214393351487442220019668868789061759955360773448057727561684566270315415470080000), i := 0, f := 0, σ := ⟨5, 5, 9, 5⟩ }
theorem ok_o143 : feChk2 cert2 o143 = true := by decide +kernel

noncomputable def E17 : List FE := [o136, o137, o138, o139, o140, o141, o142, o143]

theorem ok_E17 : E17.all (feChk2 cert2) = true := by
  simp only [E17, List.all_cons, List.all_nil, ok_o136, ok_o137, ok_o138, ok_o139, ok_o140, ok_o141, ok_o142, ok_o143, Bool.and_true]

end TripleSum.A28
