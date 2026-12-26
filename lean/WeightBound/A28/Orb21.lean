import WeightBound.A28.Rows
/-! Orbit values, chunk 21 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o168 : FE := { u := ⟨5, 7, 7, 4⟩, cl := [⟨5, 7, 7, 4⟩, ⟨7, 5, 7, 4⟩, ⟨7, 7, 5, 4⟩], A := (-46617404682121534671605365718347738457093414306661083744342595266560737820016640000), i := 0, f := 0, σ := ⟨5, 7, 7, 4⟩ }
theorem ok_o168 : feChk2 cert2 o168 = true := by decide +kernel

noncomputable def o169 : FE := { u := ⟨5, 7, 7, 5⟩, cl := [⟨5, 7, 7, 5⟩, ⟨7, 5, 7, 5⟩, ⟨7, 7, 5, 5⟩], A := (-46617500828692543117479563571911045209256188500566770608208290140517762155623219200), i := 0, f := 0, σ := ⟨5, 7, 7, 5⟩ }
theorem ok_o169 : feChk2 cert2 o169 = true := by decide +kernel

noncomputable def o170 : FE := { u := ⟨5, 7, 7, 6⟩, cl := [⟨5, 7, 7, 6⟩, ⟨7, 5, 7, 6⟩, ⟨7, 7, 5, 6⟩], A := (-396767324292616799847285867870649967947716200985542330655307766291412052120436736000), i := 0, f := 0, σ := ⟨5, 7, 7, 6⟩ }
theorem ok_o170 : feChk2 cert2 o170 = true := by decide +kernel

noncomputable def o171 : FE := { u := ⟨5, 7, 7, 7⟩, cl := [⟨5, 7, 7, 7⟩, ⟨7, 5, 7, 7⟩, ⟨7, 7, 5, 7⟩], A := (-21575947876814109840562163166694326426267470351041860894413213859564401322381803520000), i := 0, f := 0, σ := ⟨5, 7, 7, 7⟩ }
theorem ok_o171 : feChk2 cert2 o171 = true := by decide +kernel

noncomputable def o172 : FE := { u := ⟨5, 7, 8, 2⟩, cl := [⟨5, 7, 8, 2⟩, ⟨5, 8, 7, 2⟩, ⟨7, 5, 8, 2⟩, ⟨7, 8, 5, 2⟩, ⟨8, 5, 7, 2⟩, ⟨8, 7, 5, 2⟩], A := (-22420089978491515910113247478925404633501515262129645215601594358972651635260522496000), i := 0, f := 0, σ := ⟨5, 7, 8, 2⟩ }
theorem ok_o172 : feChk2 cert2 o172 = true := by decide +kernel

noncomputable def o173 : FE := { u := ⟨5, 7, 8, 3⟩, cl := [⟨5, 7, 8, 3⟩, ⟨5, 8, 7, 3⟩, ⟨7, 5, 8, 3⟩, ⟨7, 8, 5, 3⟩, ⟨8, 5, 7, 3⟩, ⟨8, 7, 5, 3⟩], A := (-140332329885495301549183093541842085569979256217062466714099326204747935862541516800), i := 0, f := 0, σ := ⟨5, 7, 8, 3⟩ }
theorem ok_o173 : feChk2 cert2 o173 = true := by decide +kernel

noncomputable def o174 : FE := { u := ⟨5, 7, 8, 4⟩, cl := [⟨5, 7, 8, 4⟩, ⟨5, 8, 7, 4⟩, ⟨7, 5, 8, 4⟩, ⟨7, 8, 5, 4⟩, ⟨8, 5, 7, 4⟩, ⟨8, 7, 5, 4⟩], A := (-48423707921906874922107356774923556290523901610461241363748083824561418051937894400), i := 0, f := 0, σ := ⟨5, 7, 8, 4⟩ }
theorem ok_o174 : feChk2 cert2 o174 = true := by decide +kernel

noncomputable def o175 : FE := { u := ⟨5, 7, 8, 5⟩, cl := [⟨5, 7, 8, 5⟩, ⟨5, 8, 7, 5⟩, ⟨7, 5, 8, 5⟩, ⟨7, 8, 5, 5⟩, ⟨8, 5, 7, 5⟩, ⟨8, 7, 5, 5⟩], A := (-140333026805297133116973875234697308418830357191871914786074564198037417062354124800), i := 0, f := 0, σ := ⟨5, 7, 8, 5⟩ }
theorem ok_o175 : feChk2 cert2 o175 = true := by decide +kernel

noncomputable def E21 : List FE := [o168, o169, o170, o171, o172, o173, o174, o175]

theorem ok_E21 : E21.all (feChk2 cert2) = true := by
  simp only [E21, List.all_cons, List.all_nil, ok_o168, ok_o169, ok_o170, ok_o171, ok_o172, ok_o173, ok_o174, ok_o175, Bool.and_true]

end TripleSum.A28
