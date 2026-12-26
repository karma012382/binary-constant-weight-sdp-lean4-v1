import WeightBound.A28.Rows
/-! Orbit values, chunk 32 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o256 : FE := { u := ⟨6, 6, 8, 3⟩, cl := [⟨6, 6, 8, 3⟩, ⟨6, 8, 6, 3⟩, ⟨8, 6, 6, 3⟩], A := (-23036958020318386040172667644678815398839542366777209575078587612989445162139648000), i := 0, f := 0, σ := ⟨6, 6, 8, 3⟩ }
theorem ok_o256 : feChk2 cert2 o256 = true := by decide +kernel

noncomputable def o257 : FE := { u := ⟨6, 6, 8, 4⟩, cl := [⟨6, 6, 8, 4⟩, ⟨6, 8, 6, 4⟩, ⟨8, 6, 6, 4⟩], A := (-7851988809150754996577849992208165205769111034910189457354053628183696379347992576), i := 0, f := 0, σ := ⟨6, 6, 8, 4⟩ }
theorem ok_o257 : feChk2 cert2 o257 = true := by decide +kernel

noncomputable def o258 : FE := { u := ⟨6, 6, 8, 5⟩, cl := [⟨6, 6, 8, 5⟩, ⟨6, 8, 6, 5⟩, ⟨8, 6, 6, 5⟩], A := (-23037077297253247321729366259375600370851336860690644017016569745602866071994368000), i := 0, f := 0, σ := ⟨6, 6, 8, 5⟩ }
theorem ok_o258 : feChk2 cert2 o258 = true := by decide +kernel

noncomputable def o259 : FE := { u := ⟨6, 6, 8, 6⟩, cl := [⟨6, 6, 8, 6⟩, ⟨6, 8, 6, 6⟩, ⟨8, 6, 6, 6⟩], A := (-690575623177548753430748021523619922945662506422497163303211435196803478393454592000), i := 0, f := 0, σ := ⟨6, 6, 8, 6⟩ }
theorem ok_o259 : feChk2 cert2 o259 = true := by decide +kernel

noncomputable def o260 : FE := { u := ⟨6, 6, 9, 2⟩, cl := [⟨6, 6, 9, 2⟩, ⟨6, 9, 6, 2⟩, ⟨9, 6, 6, 2⟩], A := (-266605821222071389555501266803707319841676275792954754097917076717767117837959168000), i := 0, f := 0, σ := ⟨6, 6, 9, 2⟩ }
theorem ok_o260 : feChk2 cert2 o260 = true := by decide +kernel

noncomputable def o261 : FE := { u := ⟨6, 6, 9, 3⟩, cl := [⟨6, 6, 9, 3⟩, ⟨6, 9, 6, 3⟩, ⟨9, 6, 6, 3⟩], A := (-23831572917875203372076096532563448972462223304750433477006654930151789550999961600), i := 0, f := 0, σ := ⟨6, 6, 9, 3⟩ }
theorem ok_o261 : feChk2 cert2 o261 = true := by decide +kernel

noncomputable def o262 : FE := { u := ⟨6, 6, 9, 4⟩, cl := [⟨6, 6, 9, 4⟩, ⟨6, 9, 6, 4⟩, ⟨9, 6, 6, 4⟩], A := (-23831916406610349742463788612793065464320586395089597633707243856192019979514675200), i := 0, f := 0, σ := ⟨6, 6, 9, 4⟩ }
theorem ok_o262 : feChk2 cert2 o262 = true := by decide +kernel

noncomputable def o263 : FE := { u := ⟨6, 6, 9, 5⟩, cl := [⟨6, 6, 9, 5⟩, ⟨6, 9, 6, 5⟩, ⟨9, 6, 6, 5⟩], A := (-266610885523046895692424173125140207498910942164703177251503916458493864660959232000), i := 0, f := 0, σ := ⟨6, 6, 9, 5⟩ }
theorem ok_o263 : feChk2 cert2 o263 = true := by decide +kernel

noncomputable def E32 : List FE := [o256, o257, o258, o259, o260, o261, o262, o263]

theorem ok_E32 : E32.all (feChk2 cert2) = true := by
  simp only [E32, List.all_cons, List.all_nil, ok_o256, ok_o257, ok_o258, ok_o259, ok_o260, ok_o261, ok_o262, ok_o263, Bool.and_true]

end TripleSum.A28
