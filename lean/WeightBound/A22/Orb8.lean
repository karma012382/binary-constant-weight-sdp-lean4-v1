import WeightBound.A22.Rows
/-! Orbit values, chunk 8 (A22). -/
namespace TripleSum.A22
open TripleSum
set_option maxRecDepth 100000

noncomputable def o64 : FE := { u := ⟨4, 4, 5, 2⟩, cl := [⟨4, 4, 5, 2⟩, ⟨4, 5, 4, 2⟩, ⟨5, 4, 4, 2⟩], A := (-4427952220310911460815005602855847128191327716307885460369933598720), i := 0, f := 0, σ := ⟨4, 4, 5, 2⟩ }
theorem ok_o64 : feChk2 cert2 o64 = true := by decide +kernel

noncomputable def o65 : FE := { u := ⟨4, 4, 5, 3⟩, cl := [⟨4, 4, 5, 3⟩, ⟨4, 5, 4, 3⟩, ⟨5, 4, 4, 3⟩], A := (-2074109870456470198246499709706175074583305414840714069610657218560), i := 0, f := 0, σ := ⟨4, 4, 5, 3⟩ }
theorem ok_o65 : feChk2 cert2 o65 = true := by decide +kernel

noncomputable def o66 : FE := { u := ⟨4, 4, 5, 4⟩, cl := [⟨4, 4, 5, 4⟩, ⟨4, 5, 4, 4⟩, ⟨5, 4, 4, 4⟩], A := (-13182698877762599712953333958423135621317850696668234955614060544000), i := 0, f := 0, σ := ⟨4, 4, 5, 4⟩ }
theorem ok_o66 : feChk2 cert2 o66 = true := by decide +kernel

noncomputable def o67 : FE := { u := ⟨4, 4, 6, 1⟩, cl := [⟨4, 4, 6, 1⟩, ⟨4, 6, 4, 1⟩, ⟨6, 4, 4, 1⟩], A := (-27134455902940455952383224738562732802403962126340222020626551930880), i := 0, f := 0, σ := ⟨4, 4, 6, 1⟩ }
theorem ok_o67 : feChk2 cert2 o67 = true := by decide +kernel

noncomputable def o68 : FE := { u := ⟨4, 4, 6, 2⟩, cl := [⟨4, 4, 6, 2⟩, ⟨4, 6, 4, 2⟩, ⟨6, 4, 4, 2⟩], A := (-2495886353479298900633021386921094532294445238674524409871927869440), i := 0, f := 0, σ := ⟨4, 4, 6, 2⟩ }
theorem ok_o68 : feChk2 cert2 o68 = true := by decide +kernel

noncomputable def o69 : FE := { u := ⟨4, 4, 6, 3⟩, cl := [⟨4, 4, 6, 3⟩, ⟨4, 6, 4, 3⟩, ⟨6, 4, 4, 3⟩], A := (-4548172391198906445588635418031455820696346014135124722702929100800), i := 0, f := 0, σ := ⟨4, 4, 6, 3⟩ }
theorem ok_o69 : feChk2 cert2 o69 = true := by decide +kernel

noncomputable def o70 : FE := { u := ⟨4, 4, 7, 1⟩, cl := [⟨4, 4, 7, 1⟩, ⟨4, 7, 4, 1⟩, ⟨7, 4, 4, 1⟩], A := (-18135791214406966715755087141243413610894681874456874698478735851520), i := 0, f := 0, σ := ⟨4, 4, 7, 1⟩ }
theorem ok_o70 : feChk2 cert2 o70 = true := by decide +kernel

noncomputable def o71 : FE := { u := ⟨4, 4, 7, 2⟩, cl := [⟨4, 4, 7, 2⟩, ⟨4, 7, 4, 2⟩, ⟨7, 4, 4, 2⟩], A := (-6241983191776596944857314172322963234785538770705373201820800778240), i := 0, f := 0, σ := ⟨4, 4, 7, 2⟩ }
theorem ok_o71 : feChk2 cert2 o71 = true := by decide +kernel

noncomputable def E8 : List FE := [o64, o65, o66, o67, o68, o69, o70, o71]

theorem ok_E8 : E8.all (feChk2 cert2) = true := by
  simp only [E8, List.all_cons, List.all_nil, ok_o64, ok_o65, ok_o66, ok_o67, ok_o68, ok_o69, ok_o70, ok_o71, Bool.and_true]

end TripleSum.A22
