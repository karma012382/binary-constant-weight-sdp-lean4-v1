import WeightBound.A28.Rows
/-! Orbit values, chunk 43 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o344 : FE := { u := ⟨6, 10, 11, 0⟩, cl := [⟨6, 10, 11, 0⟩, ⟨6, 11, 10, 0⟩, ⟨10, 6, 11, 0⟩, ⟨10, 11, 6, 0⟩, ⟨11, 6, 10, 0⟩, ⟨11, 10, 6, 0⟩], A := (-3990854138287766621143656723979189726853735457485990697327775007508042554002322227200), i := 0, f := 0, σ := ⟨6, 10, 11, 0⟩ }
theorem ok_o344 : feChk2 cert2 o344 = true := by decide +kernel

noncomputable def o345 : FE := { u := ⟨6, 10, 11, 1⟩, cl := [⟨6, 10, 11, 1⟩, ⟨6, 11, 10, 1⟩, ⟨10, 6, 11, 1⟩, ⟨10, 11, 6, 1⟩, ⟨11, 6, 10, 1⟩, ⟨11, 10, 6, 1⟩], A := (-3990839914802745248687667823207045810369671971628806237037579992639044233870704640000), i := 0, f := 0, σ := ⟨6, 10, 11, 1⟩ }
theorem ok_o345 : feChk2 cert2 o345 = true := by decide +kernel

noncomputable def o346 : FE := { u := ⟨6, 10, 12, 0⟩, cl := [⟨6, 10, 12, 0⟩, ⟨6, 12, 10, 0⟩, ⟨10, 6, 12, 0⟩, ⟨10, 12, 6, 0⟩, ⟨12, 6, 10, 0⟩, ⟨12, 10, 6, 0⟩], A := (-125784829557290639615744981557972260402394316415723914387725176836818850852029385932800), i := 0, f := 0, σ := ⟨6, 10, 12, 0⟩ }
theorem ok_o346 : feChk2 cert2 o346 = true := by decide +kernel

noncomputable def o347 : FE := { u := ⟨6, 11, 11, 0⟩, cl := [⟨6, 11, 11, 0⟩, ⟨11, 6, 11, 0⟩, ⟨11, 11, 6, 0⟩], A := (-14319601886800460645096104122474573183665192244202687622220020137672144465928021606400), i := 0, f := 0, σ := ⟨6, 11, 11, 0⟩ }
theorem ok_o347 : feChk2 cert2 o347 = true := by decide +kernel

noncomputable def o348 : FE := { u := ⟨7, 7, 7, 0⟩, cl := [⟨7, 7, 7, 0⟩], A := (-2023855753045664983322544703673525652894778728252490707769248190358027006211216459694080000), i := 0, f := 0, σ := ⟨7, 7, 7, 0⟩ }
theorem ok_o348 : feChk2 cert2 o348 = true := by decide +kernel

noncomputable def o349 : FE := { u := ⟨7, 7, 7, 1⟩, cl := [⟨7, 7, 7, 1⟩], A := (-928582859759696412659703502132838942786192519319783462705397549264382135334738780487680000), i := 0, f := 0, σ := ⟨7, 7, 7, 1⟩ }
theorem ok_o349 : feChk2 cert2 o349 = true := by decide +kernel

noncomputable def o350 : FE := { u := ⟨7, 7, 7, 2⟩, cl := [⟨7, 7, 7, 2⟩], A := (-86629685104667204962798406960553259192591059543466558292150983209405957946736640000), i := 0, f := 0, σ := ⟨7, 7, 7, 2⟩ }
theorem ok_o350 : feChk2 cert2 o350 = true := by decide +kernel

noncomputable def o351 : FE := { u := ⟨7, 7, 7, 3⟩, cl := [⟨7, 7, 7, 3⟩], A := (-10543229817863636250808133898506542644795920031338334040053602938170065814577741824), i := 0, f := 0, σ := ⟨7, 7, 7, 3⟩ }
theorem ok_o351 : feChk2 cert2 o351 = true := by decide +kernel

noncomputable def E43 : List FE := [o344, o345, o346, o347, o348, o349, o350, o351]

theorem ok_E43 : E43.all (feChk2 cert2) = true := by
  simp only [E43, List.all_cons, List.all_nil, ok_o344, ok_o345, ok_o346, ok_o347, ok_o348, ok_o349, ok_o350, ok_o351, Bool.and_true]

end TripleSum.A28
