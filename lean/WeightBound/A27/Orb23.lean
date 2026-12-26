import WeightBound.A27.Rows
/-! Orbit values, chunk 23 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o184 : FE := { u := ⟨5, 9, 9, 2⟩, cl := [⟨5, 9, 9, 2⟩, ⟨9, 5, 9, 2⟩, ⟨9, 9, 5, 2⟩], A := (-22447172696781127750925091312075433574400), i := 0, f := 0, σ := ⟨5, 9, 9, 2⟩ }
theorem ok_o184 : feChk cert o184 = true := by decide +kernel

noncomputable def o185 : FE := { u := ⟨5, 9, 9, 3⟩, cl := [⟨5, 9, 9, 3⟩, ⟨9, 5, 9, 3⟩, ⟨9, 9, 5, 3⟩], A := 1017330105042565124990426168667634925568000, i := 5, f := 350, σ := ⟨5, 9, 9, 3⟩ }
theorem ok_o185 : feChk cert o185 = true := by decide +kernel

noncomputable def o186 : FE := { u := ⟨5, 9, 10, 0⟩, cl := [⟨5, 9, 10, 0⟩, ⟨5, 10, 9, 0⟩, ⟨9, 5, 10, 0⟩, ⟨9, 10, 5, 0⟩, ⟨10, 5, 9, 0⟩, ⟨10, 9, 5, 0⟩], A := 7629335203364589370034573153805533184000, i := 5, f := 12000, σ := ⟨5, 9, 10, 0⟩ }
theorem ok_o186 : feChk cert o186 = true := by decide +kernel

noncomputable def o187 : FE := { u := ⟨5, 9, 10, 1⟩, cl := [⟨5, 9, 10, 1⟩, ⟨5, 10, 9, 1⟩, ⟨9, 5, 10, 1⟩, ⟨9, 10, 5, 1⟩, ⟨10, 5, 9, 1⟩, ⟨10, 9, 5, 1⟩], A := (-14450513763132495625831111375607719526400), i := 0, f := 0, σ := ⟨5, 9, 10, 1⟩ }
theorem ok_o187 : feChk cert o187 = true := by decide +kernel

noncomputable def o188 : FE := { u := ⟨5, 9, 10, 2⟩, cl := [⟨5, 9, 10, 2⟩, ⟨5, 10, 9, 2⟩, ⟨9, 5, 10, 2⟩, ⟨9, 10, 5, 2⟩, ⟨10, 5, 9, 2⟩, ⟨10, 9, 5, 2⟩], A := (-4350560222189516567481826855026859966464000), i := 0, f := 0, σ := ⟨5, 9, 10, 2⟩ }
theorem ok_o188 : feChk cert o188 = true := by decide +kernel

noncomputable def o189 : FE := { u := ⟨5, 9, 11, 0⟩, cl := [⟨5, 9, 11, 0⟩, ⟨5, 11, 9, 0⟩, ⟨9, 5, 11, 0⟩, ⟨9, 11, 5, 0⟩, ⟨11, 5, 9, 0⟩, ⟨11, 9, 5, 0⟩], A := (-108348372186742136620192050310125138739200), i := 0, f := 0, σ := ⟨5, 9, 11, 0⟩ }
theorem ok_o189 : feChk cert o189 = true := by decide +kernel

noncomputable def o190 : FE := { u := ⟨5, 9, 11, 1⟩, cl := [⟨5, 9, 11, 1⟩, ⟨5, 11, 9, 1⟩, ⟨9, 5, 11, 1⟩, ⟨9, 11, 5, 1⟩, ⟨11, 5, 9, 1⟩, ⟨11, 9, 5, 1⟩], A := (-243118249088719127533870703614994939904000), i := 0, f := 0, σ := ⟨5, 9, 11, 1⟩ }
theorem ok_o190 : feChk cert o190 = true := by decide +kernel

noncomputable def o191 : FE := { u := ⟨5, 9, 12, 0⟩, cl := [⟨5, 9, 12, 0⟩, ⟨5, 12, 9, 0⟩, ⟨9, 5, 12, 0⟩, ⟨9, 12, 5, 0⟩, ⟨12, 5, 9, 0⟩, ⟨12, 9, 5, 0⟩], A := (-1966848649463067379631275659925665129431040000), i := 0, f := 0, σ := ⟨5, 9, 12, 0⟩ }
theorem ok_o191 : feChk cert o191 = true := by decide +kernel

noncomputable def E23 : List FE := [o184, o185, o186, o187, o188, o189, o190, o191]

theorem ok_E23 : E23.all (feChk cert) = true := by
  simp only [E23, List.all_cons, List.all_nil, ok_o184, ok_o185, ok_o186, ok_o187, ok_o188, ok_o189, ok_o190, ok_o191, Bool.and_true]

end TripleSum.A27
