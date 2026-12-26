import WeightBound.A22.Rows
/-! Orbit values, chunk 13 (A22). -/
namespace TripleSum.A22
open TripleSum
set_option maxRecDepth 100000

noncomputable def o104 : FE := { u := ⟨4, 8, 8, 0⟩, cl := [⟨4, 8, 8, 0⟩, ⟨8, 4, 8, 0⟩, ⟨8, 8, 4, 0⟩], A := (-54055875000868691797569681999090178009937379276805423648100214374400), i := 0, f := 0, σ := ⟨4, 8, 8, 0⟩ }
theorem ok_o104 : feChk2 cert2 o104 = true := by decide +kernel

noncomputable def o105 : FE := { u := ⟨4, 8, 8, 1⟩, cl := [⟨4, 8, 8, 1⟩, ⟨8, 4, 8, 1⟩, ⟨8, 8, 4, 1⟩], A := (-493000829857970257549846497844962160418802608604371135421081075056640), i := 0, f := 0, σ := ⟨4, 8, 8, 1⟩ }
theorem ok_o105 : feChk2 cert2 o105 = true := by decide +kernel

noncomputable def o106 : FE := { u := ⟨4, 8, 9, 0⟩, cl := [⟨4, 8, 9, 0⟩, ⟨4, 9, 8, 0⟩, ⟨8, 4, 9, 0⟩, ⟨8, 9, 4, 0⟩, ⟨9, 4, 8, 0⟩, ⟨9, 8, 4, 0⟩], A := (-897060767420629664453291765264880988531530103076850678865491237273600), i := 0, f := 0, σ := ⟨4, 8, 9, 0⟩ }
theorem ok_o106 : feChk2 cert2 o106 = true := by decide +kernel

noncomputable def o107 : FE := { u := ⟨4, 9, 9, 0⟩, cl := [⟨4, 9, 9, 0⟩, ⟨9, 4, 9, 0⟩, ⟨9, 9, 4, 0⟩], A := (-9855452940237036382485673850978110557950394442295178960139876879564800), i := 0, f := 0, σ := ⟨4, 9, 9, 0⟩ }
theorem ok_o107 : feChk2 cert2 o107 = true := by decide +kernel

noncomputable def o108 : FE := { u := ⟨5, 5, 5, 0⟩, cl := [⟨5, 5, 5, 0⟩], A := (-41430332423967022279365541110929315922777838713123732949654610903040), i := 0, f := 0, σ := ⟨5, 5, 5, 0⟩ }
theorem ok_o108 : feChk2 cert2 o108 = true := by decide +kernel

noncomputable def o109 : FE := { u := ⟨5, 5, 5, 1⟩, cl := [⟨5, 5, 5, 1⟩], A := (-677150676296837187719098827230722962884363140705500637800620359680), i := 0, f := 0, σ := ⟨5, 5, 5, 1⟩ }
theorem ok_o109 : feChk2 cert2 o109 = true := by decide +kernel

noncomputable def o110 : FE := { u := ⟨5, 5, 5, 2⟩, cl := [⟨5, 5, 5, 2⟩], A := (-301902824550599685065431757710870754613633386737690084534281830400), i := 0, f := 0, σ := ⟨5, 5, 5, 2⟩ }
theorem ok_o110 : feChk2 cert2 o110 = true := by decide +kernel

noncomputable def o111 : FE := { u := ⟨5, 5, 5, 3⟩, cl := [⟨5, 5, 5, 3⟩], A := (-931360461961170213578799116268930275818490148442693332524983123968), i := 0, f := 0, σ := ⟨5, 5, 5, 3⟩ }
theorem ok_o111 : feChk2 cert2 o111 = true := by decide +kernel

noncomputable def E13 : List FE := [o104, o105, o106, o107, o108, o109, o110, o111]

theorem ok_E13 : E13.all (feChk2 cert2) = true := by
  simp only [E13, List.all_cons, List.all_nil, ok_o104, ok_o105, ok_o106, ok_o107, ok_o108, ok_o109, ok_o110, ok_o111, Bool.and_true]

end TripleSum.A22
