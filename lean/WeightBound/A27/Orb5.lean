import WeightBound.A27.Rows
/-! Orbit values, chunk 5 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o40 : FE := { u := ⟨4, 6, 6, 2⟩, cl := [⟨4, 6, 6, 2⟩, ⟨6, 4, 6, 2⟩, ⟨6, 6, 4, 2⟩], A := (-131895514757194711478679921381141066547200), i := 0, f := 0, σ := ⟨4, 6, 6, 2⟩ }
theorem ok_o40 : feChk cert o40 = true := by decide +kernel

noncomputable def o41 : FE := { u := ⟨4, 6, 6, 3⟩, cl := [⟨4, 6, 6, 3⟩, ⟨6, 4, 6, 3⟩, ⟨6, 6, 4, 3⟩], A := (-1310996987501634675332240110358888448000), i := 0, f := 0, σ := ⟨4, 6, 6, 3⟩ }
theorem ok_o41 : feChk cert o41 = true := by decide +kernel

noncomputable def o42 : FE := { u := ⟨4, 6, 6, 4⟩, cl := [⟨4, 6, 6, 4⟩, ⟨6, 4, 6, 4⟩, ⟨6, 6, 4, 4⟩], A := 157035443016672342444058875078377472000, i := 6, f := 121500, σ := ⟨6, 4, 6, 4⟩ }
theorem ok_o42 : feChk cert o42 = true := by decide +kernel

noncomputable def o43 : FE := { u := ⟨4, 6, 6, 5⟩, cl := [⟨4, 6, 6, 5⟩, ⟨6, 4, 6, 5⟩, ⟨6, 6, 4, 5⟩], A := 189744310692057158366755374803976192000, i := 6, f := 60480, σ := ⟨6, 4, 6, 5⟩ }
theorem ok_o43 : feChk cert o43 = true := by decide +kernel

noncomputable def o44 : FE := { u := ⟨4, 6, 6, 6⟩, cl := [⟨4, 6, 6, 6⟩, ⟨6, 4, 6, 6⟩, ⟨6, 6, 4, 6⟩], A := 2833849679853841051524190168135237632000, i := 6, f := 1890, σ := ⟨6, 4, 6, 6⟩ }
theorem ok_o44 : feChk cert o44 = true := by decide +kernel

noncomputable def o45 : FE := { u := ⟨4, 6, 7, 2⟩, cl := [⟨4, 6, 7, 2⟩, ⟨4, 7, 6, 2⟩, ⟨6, 4, 7, 2⟩, ⟨6, 7, 4, 2⟩, ⟨7, 4, 6, 2⟩, ⟨7, 6, 4, 2⟩], A := 858613392877991304027170054041554124800, i := 7, f := 2450, σ := ⟨7, 4, 6, 2⟩ }
theorem ok_o45 : feChk cert o45 = true := by decide +kernel

noncomputable def o46 : FE := { u := ⟨4, 6, 7, 3⟩, cl := [⟨4, 6, 7, 3⟩, ⟨4, 7, 6, 3⟩, ⟨6, 4, 7, 3⟩, ⟨6, 7, 4, 3⟩, ⟨7, 4, 6, 3⟩, ⟨7, 6, 4, 3⟩], A := (-438902115352900689786874847094531686400), i := 0, f := 0, σ := ⟨4, 6, 7, 3⟩ }
theorem ok_o46 : feChk cert o46 = true := by decide +kernel

noncomputable def o47 : FE := { u := ⟨4, 6, 7, 4⟩, cl := [⟨4, 6, 7, 4⟩, ⟨4, 7, 6, 4⟩, ⟨6, 4, 7, 4⟩, ⟨6, 7, 4, 4⟩, ⟨7, 4, 6, 4⟩, ⟨7, 6, 4, 4⟩], A := 312743003735351922009115020017585356800, i := 7, f := 102900, σ := ⟨7, 4, 6, 4⟩ }
theorem ok_o47 : feChk cert o47 = true := by decide +kernel

noncomputable def E5 : List FE := [o40, o41, o42, o43, o44, o45, o46, o47]

theorem ok_E5 : E5.all (feChk cert) = true := by
  simp only [E5, List.all_cons, List.all_nil, ok_o40, ok_o41, ok_o42, ok_o43, ok_o44, ok_o45, ok_o46, ok_o47, Bool.and_true]

end TripleSum.A27
