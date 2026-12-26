import WeightBound.A28.Rows
/-! Orbit values, chunk 52 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o416 : FE := { u := ⟨7, 10, 10, 1⟩, cl := [⟨7, 10, 10, 1⟩, ⟨10, 7, 10, 1⟩, ⟨10, 10, 7, 1⟩], A := (-2014091892486555994876083249144936505240459333130660136314417746687664288251772928000), i := 0, f := 0, σ := ⟨7, 10, 10, 1⟩ }
theorem ok_o416 : feChk2 cert2 o416 = true := by decide +kernel

noncomputable def o417 : FE := { u := ⟨7, 10, 11, 0⟩, cl := [⟨7, 10, 11, 0⟩, ⟨7, 11, 10, 0⟩, ⟨10, 7, 11, 0⟩, ⟨10, 11, 7, 0⟩, ⟨11, 7, 10, 0⟩, ⟨11, 10, 7, 0⟩], A := (-10535499172488437132547694656934426488828048769117985302649238266244520993920280166400), i := 0, f := 0, σ := ⟨7, 10, 11, 0⟩ }
theorem ok_o417 : feChk2 cert2 o417 = true := by decide +kernel

noncomputable def o418 : FE := { u := ⟨8, 8, 8, 0⟩, cl := [⟨8, 8, 8, 0⟩], A := (-848312136593442062187994394578203632554501987336032397116035745309241389216694272000), i := 0, f := 0, σ := ⟨8, 8, 8, 0⟩ }
theorem ok_o418 : feChk2 cert2 o418 = true := by decide +kernel

noncomputable def o419 : FE := { u := ⟨8, 8, 8, 1⟩, cl := [⟨8, 8, 8, 1⟩], A := (-31549704676494102164679718064980844275244920997429176114014025411935269893963776000), i := 0, f := 0, σ := ⟨8, 8, 8, 1⟩ }
theorem ok_o419 : feChk2 cert2 o419 = true := by decide +kernel

noncomputable def o420 : FE := { u := ⟨8, 8, 8, 2⟩, cl := [⟨8, 8, 8, 2⟩], A := (-10966496605533714914500425342357716203530215047563921282226693617427326637090799616), i := 0, f := 0, σ := ⟨8, 8, 8, 2⟩ }
theorem ok_o420 : feChk2 cert2 o420 = true := by decide +kernel

noncomputable def o421 : FE := { u := ⟨8, 8, 8, 3⟩, cl := [⟨8, 8, 8, 3⟩], A := (-31549602934927289820632831165842064212275243795453775342785704501105840307044352000), i := 0, f := 0, σ := ⟨8, 8, 8, 3⟩ }
theorem ok_o421 : feChk2 cert2 o421 = true := by decide +kernel

noncomputable def o422 : FE := { u := ⟨8, 8, 8, 4⟩, cl := [⟨8, 8, 8, 4⟩], A := (-848313771487598290213247529634016158607515537607337726448316588068530793601826816000), i := 0, f := 0, σ := ⟨8, 8, 8, 4⟩ }
theorem ok_o422 : feChk2 cert2 o422 = true := by decide +kernel

noncomputable def o423 : FE := { u := ⟨8, 8, 9, 0⟩, cl := [⟨8, 8, 9, 0⟩, ⟨8, 9, 8, 0⟩, ⟨9, 8, 8, 0⟩], A := (-425634023517173822235211109374517738021527486050807010965547711402513454560444416000), i := 0, f := 0, σ := ⟨8, 8, 9, 0⟩ }
theorem ok_o423 : feChk2 cert2 o423 = true := by decide +kernel

noncomputable def E52 : List FE := [o416, o417, o418, o419, o420, o421, o422, o423]

theorem ok_E52 : E52.all (feChk2 cert2) = true := by
  simp only [E52, List.all_cons, List.all_nil, ok_o416, ok_o417, ok_o418, ok_o419, ok_o420, ok_o421, ok_o422, ok_o423, Bool.and_true]

end TripleSum.A28
