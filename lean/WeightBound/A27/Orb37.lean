import WeightBound.A27.Rows
/-! Orbit values, chunk 37 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o296 : FE := { u := ⟨7, 7, 12, 0⟩, cl := [⟨7, 7, 12, 0⟩, ⟨7, 12, 7, 0⟩, ⟨12, 7, 7, 0⟩], A := (-394962397625507663900398033625741493534720000), i := 0, f := 0, σ := ⟨7, 7, 12, 0⟩ }
theorem ok_o296 : feChk cert o296 = true := by decide +kernel

noncomputable def o297 : FE := { u := ⟨7, 8, 8, 0⟩, cl := [⟨7, 8, 8, 0⟩, ⟨8, 7, 8, 0⟩, ⟨8, 8, 7, 0⟩], A := (-1769097446981601828132164059126982246400), i := 0, f := 0, σ := ⟨7, 8, 8, 0⟩ }
theorem ok_o297 : feChk cert o297 = true := by decide +kernel

noncomputable def o298 : FE := { u := ⟨7, 8, 8, 1⟩, cl := [⟨7, 8, 8, 1⟩, ⟨8, 7, 8, 1⟩, ⟨8, 8, 7, 1⟩], A := (-99252920120837067644257621413388615680), i := 0, f := 0, σ := ⟨7, 8, 8, 1⟩ }
theorem ok_o298 : feChk cert o298 = true := by decide +kernel

noncomputable def o299 : FE := { u := ⟨7, 8, 8, 2⟩, cl := [⟨7, 8, 8, 2⟩, ⟨8, 7, 8, 2⟩, ⟨8, 8, 7, 2⟩], A := (-302227982922767581411762077589045248000), i := 0, f := 0, σ := ⟨7, 8, 8, 2⟩ }
theorem ok_o299 : feChk cert o299 = true := by decide +kernel

noncomputable def o300 : FE := { u := ⟨7, 8, 8, 3⟩, cl := [⟨7, 8, 8, 3⟩, ⟨8, 7, 8, 3⟩, ⟨8, 8, 7, 3⟩], A := (-26633855088443255449328269081561792512000), i := 0, f := 0, σ := ⟨7, 8, 8, 3⟩ }
theorem ok_o300 : feChk cert o300 = true := by decide +kernel

noncomputable def o301 : FE := { u := ⟨7, 8, 8, 4⟩, cl := [⟨7, 8, 8, 4⟩, ⟨8, 7, 8, 4⟩, ⟨8, 8, 7, 4⟩], A := (-674222480150763233738018434753186942131634176000), i := 0, f := 0, σ := ⟨7, 8, 8, 4⟩ }
theorem ok_o301 : feChk cert o301 = true := by decide +kernel

noncomputable def o302 : FE := { u := ⟨7, 8, 9, 0⟩, cl := [⟨7, 8, 9, 0⟩, ⟨7, 9, 8, 0⟩, ⟨8, 7, 9, 0⟩, ⟨8, 9, 7, 0⟩, ⟨9, 7, 8, 0⟩, ⟨9, 8, 7, 0⟩], A := (-760292220121624460034254975574579609600), i := 0, f := 0, σ := ⟨7, 8, 9, 0⟩ }
theorem ok_o302 : feChk cert o302 = true := by decide +kernel

noncomputable def o303 : FE := { u := ⟨7, 8, 9, 1⟩, cl := [⟨7, 8, 9, 1⟩, ⟨7, 9, 8, 1⟩, ⟨8, 7, 9, 1⟩, ⟨8, 9, 7, 1⟩, ⟨9, 7, 8, 1⟩, ⟨9, 8, 7, 1⟩], A := (-47467017682092550610653399029802598400), i := 0, f := 0, σ := ⟨7, 8, 9, 1⟩ }
theorem ok_o303 : feChk cert o303 = true := by decide +kernel

noncomputable def E37 : List FE := [o296, o297, o298, o299, o300, o301, o302, o303]

theorem ok_E37 : E37.all (feChk cert) = true := by
  simp only [E37, List.all_cons, List.all_nil, ok_o296, ok_o297, ok_o298, ok_o299, ok_o300, ok_o301, ok_o302, ok_o303, Bool.and_true]

end TripleSum.A27
