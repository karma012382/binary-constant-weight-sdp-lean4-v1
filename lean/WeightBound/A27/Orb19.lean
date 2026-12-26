import WeightBound.A27.Rows
/-! Orbit values, chunk 19 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o152 : FE := { u := ⟨5, 7, 8, 0⟩, cl := [⟨5, 7, 8, 0⟩, ⟨5, 8, 7, 0⟩, ⟨7, 5, 8, 0⟩, ⟨7, 8, 5, 0⟩, ⟨8, 5, 7, 0⟩, ⟨8, 7, 5, 0⟩], A := (-895642344586896414089500110751335023407792128000), i := 0, f := 0, σ := ⟨5, 7, 8, 0⟩ }
theorem ok_o152 : feChk cert o152 = true := by decide +kernel

noncomputable def o153 : FE := { u := ⟨5, 7, 8, 1⟩, cl := [⟨5, 7, 8, 1⟩, ⟨5, 8, 7, 1⟩, ⟨7, 5, 8, 1⟩, ⟨7, 8, 5, 1⟩, ⟨8, 5, 7, 1⟩, ⟨8, 7, 5, 1⟩], A := (-21608944490090278888623421191106854912000), i := 0, f := 0, σ := ⟨5, 7, 8, 1⟩ }
theorem ok_o153 : feChk cert o153 = true := by decide +kernel

noncomputable def o154 : FE := { u := ⟨5, 7, 8, 2⟩, cl := [⟨5, 7, 8, 2⟩, ⟨5, 8, 7, 2⟩, ⟨7, 5, 8, 2⟩, ⟨7, 8, 5, 2⟩, ⟨8, 5, 7, 2⟩, ⟨8, 7, 5, 2⟩], A := (-1232608517497742132953049402538196992000), i := 0, f := 0, σ := ⟨5, 7, 8, 2⟩ }
theorem ok_o154 : feChk cert o154 = true := by decide +kernel

noncomputable def o155 : FE := { u := ⟨5, 7, 8, 3⟩, cl := [⟨5, 7, 8, 3⟩, ⟨5, 8, 7, 3⟩, ⟨7, 5, 8, 3⟩, ⟨7, 8, 5, 3⟩, ⟨8, 5, 7, 3⟩, ⟨8, 7, 5, 3⟩], A := (-2637362834670847758878801590033097687040), i := 0, f := 0, σ := ⟨5, 7, 8, 3⟩ }
theorem ok_o155 : feChk cert o155 = true := by decide +kernel

noncomputable def o156 : FE := { u := ⟨5, 7, 8, 4⟩, cl := [⟨5, 7, 8, 4⟩, ⟨5, 8, 7, 4⟩, ⟨7, 5, 8, 4⟩, ⟨7, 8, 5, 4⟩, ⟨8, 5, 7, 4⟩, ⟨8, 7, 5, 4⟩], A := (-303449313170997881866218755303316180172800), i := 0, f := 0, σ := ⟨5, 7, 8, 4⟩ }
theorem ok_o156 : feChk cert o156 = true := by decide +kernel

noncomputable def o157 : FE := { u := ⟨5, 7, 9, 0⟩, cl := [⟨5, 7, 9, 0⟩, ⟨5, 9, 7, 0⟩, ⟨7, 5, 9, 0⟩, ⟨7, 9, 5, 0⟩, ⟨9, 5, 7, 0⟩, ⟨9, 7, 5, 0⟩], A := 5301502425344761120954034514152128512000, i := 7, f := 980, σ := ⟨7, 5, 9, 0⟩ }
theorem ok_o157 : feChk cert o157 = true := by decide +kernel

noncomputable def o158 : FE := { u := ⟨5, 7, 9, 1⟩, cl := [⟨5, 7, 9, 1⟩, ⟨5, 9, 7, 1⟩, ⟨7, 5, 9, 1⟩, ⟨7, 9, 5, 1⟩, ⟨9, 5, 7, 1⟩, ⟨9, 7, 5, 1⟩], A := (-2612261129066211487931046337512996864000), i := 0, f := 0, σ := ⟨5, 7, 9, 1⟩ }
theorem ok_o158 : feChk cert o158 = true := by decide +kernel

noncomputable def o159 : FE := { u := ⟨5, 7, 9, 2⟩, cl := [⟨5, 7, 9, 2⟩, ⟨5, 9, 7, 2⟩, ⟨7, 5, 9, 2⟩, ⟨7, 9, 5, 2⟩, ⟨9, 5, 7, 2⟩, ⟨9, 7, 5, 2⟩], A := (-200846807211053075472009519029865676800), i := 0, f := 0, σ := ⟨5, 7, 9, 2⟩ }
theorem ok_o159 : feChk cert o159 = true := by decide +kernel

noncomputable def E19 : List FE := [o152, o153, o154, o155, o156, o157, o158, o159]

theorem ok_E19 : E19.all (feChk cert) = true := by
  simp only [E19, List.all_cons, List.all_nil, ok_o152, ok_o153, ok_o154, ok_o155, ok_o156, ok_o157, ok_o158, ok_o159, Bool.and_true]

end TripleSum.A27
