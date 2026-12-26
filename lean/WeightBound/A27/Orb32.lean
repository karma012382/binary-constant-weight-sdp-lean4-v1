import WeightBound.A27.Rows
/-! Orbit values, chunk 32 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o256 : FE := { u := ⟨6, 8, 9, 3⟩, cl := [⟨6, 8, 9, 3⟩, ⟨6, 9, 8, 3⟩, ⟨8, 6, 9, 3⟩, ⟨8, 9, 6, 3⟩, ⟨9, 6, 8, 3⟩, ⟨9, 8, 6, 3⟩], A := (-11579261851807342502285785531938766848000), i := 0, f := 0, σ := ⟨6, 8, 9, 3⟩ }
theorem ok_o256 : feChk cert o256 = true := by decide +kernel

noncomputable def o257 : FE := { u := ⟨6, 8, 10, 0⟩, cl := [⟨6, 8, 10, 0⟩, ⟨6, 10, 8, 0⟩, ⟨8, 6, 10, 0⟩, ⟨8, 10, 6, 0⟩, ⟨10, 6, 8, 0⟩, ⟨10, 8, 6, 0⟩], A := (-1807468111340364828608155930022903808000), i := 0, f := 0, σ := ⟨6, 8, 10, 0⟩ }
theorem ok_o257 : feChk cert o257 = true := by decide +kernel

noncomputable def o258 : FE := { u := ⟨6, 8, 10, 1⟩, cl := [⟨6, 8, 10, 1⟩, ⟨6, 10, 8, 1⟩, ⟨8, 6, 10, 1⟩, ⟨8, 10, 6, 1⟩, ⟨10, 6, 8, 1⟩, ⟨10, 8, 6, 1⟩], A := (-2253452316236741940878860328839938048000), i := 0, f := 0, σ := ⟨6, 8, 10, 1⟩ }
theorem ok_o258 : feChk cert o258 = true := by decide +kernel

noncomputable def o259 : FE := { u := ⟨6, 8, 10, 2⟩, cl := [⟨6, 8, 10, 2⟩, ⟨6, 10, 8, 2⟩, ⟨8, 6, 10, 2⟩, ⟨8, 10, 6, 2⟩, ⟨10, 6, 8, 2⟩, ⟨10, 8, 6, 2⟩], A := (-97637854168588784455402278960722293555200), i := 0, f := 0, σ := ⟨6, 8, 10, 2⟩ }
theorem ok_o259 : feChk cert o259 = true := by decide +kernel

noncomputable def o260 : FE := { u := ⟨6, 8, 11, 0⟩, cl := [⟨6, 8, 11, 0⟩, ⟨6, 11, 8, 0⟩, ⟨8, 6, 11, 0⟩, ⟨8, 11, 6, 0⟩, ⟨11, 6, 8, 0⟩, ⟨11, 8, 6, 0⟩], A := (-15452655811421051103141068129163018240000), i := 0, f := 0, σ := ⟨6, 8, 11, 0⟩ }
theorem ok_o260 : feChk cert o260 = true := by decide +kernel

noncomputable def o261 : FE := { u := ⟨6, 8, 11, 1⟩, cl := [⟨6, 8, 11, 1⟩, ⟨6, 11, 8, 1⟩, ⟨8, 6, 11, 1⟩, ⟨8, 11, 6, 1⟩, ⟨11, 6, 8, 1⟩, ⟨11, 8, 6, 1⟩], A := (-101093745654516377838783277930653941760000), i := 0, f := 0, σ := ⟨6, 8, 11, 1⟩ }
theorem ok_o261 : feChk cert o261 = true := by decide +kernel

noncomputable def o262 : FE := { u := ⟨6, 8, 12, 0⟩, cl := [⟨6, 8, 12, 0⟩, ⟨6, 12, 8, 0⟩, ⟨8, 6, 12, 0⟩, ⟨8, 12, 6, 0⟩, ⟨12, 6, 8, 0⟩, ⟨12, 8, 6, 0⟩], A := (-288880143159840792602590921851094161162240000), i := 0, f := 0, σ := ⟨6, 8, 12, 0⟩ }
theorem ok_o262 : feChk cert o262 = true := by decide +kernel

noncomputable def o263 : FE := { u := ⟨6, 9, 9, 0⟩, cl := [⟨6, 9, 9, 0⟩, ⟨9, 6, 9, 0⟩, ⟨9, 9, 6, 0⟩], A := (-2878777051157365880292318149868729139200), i := 0, f := 0, σ := ⟨6, 9, 9, 0⟩ }
theorem ok_o263 : feChk cert o263 = true := by decide +kernel

noncomputable def E32 : List FE := [o256, o257, o258, o259, o260, o261, o262, o263]

theorem ok_E32 : E32.all (feChk cert) = true := by
  simp only [E32, List.all_cons, List.all_nil, ok_o256, ok_o257, ok_o258, ok_o259, ok_o260, ok_o261, ok_o262, ok_o263, Bool.and_true]

end TripleSum.A27
