import WeightBound.A28.Rows
/-! Orbit values, chunk 11 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o88 : FE := { u := ⟨4, 9, 9, 2⟩, cl := [⟨4, 9, 9, 2⟩, ⟨9, 4, 9, 2⟩, ⟨9, 9, 4, 2⟩], A := (-463006688955472492105453988619671883460616466916349186428119731569704069316057497600), i := 0, f := 0, σ := ⟨4, 9, 9, 2⟩ }
theorem ok_o88 : feChk2 cert2 o88 = true := by decide +kernel

noncomputable def o89 : FE := { u := ⟨4, 9, 9, 3⟩, cl := [⟨4, 9, 9, 3⟩, ⟨9, 4, 9, 3⟩, ⟨9, 9, 4, 3⟩], A := (-134505536457538756428803949616856630503779314935604807632465629933652274952378777600), i := 0, f := 0, σ := ⟨4, 9, 9, 3⟩ }
theorem ok_o89 : feChk2 cert2 o89 = true := by decide +kernel

noncomputable def o90 : FE := { u := ⟨4, 9, 9, 4⟩, cl := [⟨4, 9, 9, 4⟩, ⟨9, 4, 9, 4⟩, ⟨9, 9, 4, 4⟩], A := (-463007203170339814460143061176185243581567420140340240856350059134606685425893376000), i := 0, f := 0, σ := ⟨4, 9, 9, 4⟩ }
theorem ok_o90 : feChk2 cert2 o90 = true := by decide +kernel

noncomputable def o91 : FE := { u := ⟨4, 9, 9, 5⟩, cl := [⟨4, 9, 9, 5⟩, ⟨9, 4, 9, 5⟩, ⟨9, 9, 4, 5⟩], A := (-45891680657062888903590793647906103956578928032816293551943843557449558564983013376000), i := 0, f := 0, σ := ⟨4, 9, 9, 5⟩ }
theorem ok_o91 : feChk2 cert2 o91 = true := by decide +kernel

noncomputable def o92 : FE := { u := ⟨4, 9, 10, 1⟩, cl := [⟨4, 9, 10, 1⟩, ⟨4, 10, 9, 1⟩, ⟨9, 4, 10, 1⟩, ⟨9, 10, 4, 1⟩, ⟨10, 4, 9, 1⟩, ⟨10, 9, 4, 1⟩], A := (-9349516217759817005584372631968832579535276692651293135853486454697339147909280563200), i := 0, f := 0, σ := ⟨4, 9, 10, 1⟩ }
theorem ok_o92 : feChk2 cert2 o92 = true := by decide +kernel

noncomputable def o93 : FE := { u := ⟨4, 9, 10, 2⟩, cl := [⟨4, 9, 10, 2⟩, ⟨4, 10, 9, 2⟩, ⟨9, 4, 10, 2⟩, ⟨9, 10, 4, 2⟩, ⟨10, 4, 9, 2⟩, ⟨10, 9, 4, 2⟩], A := (-637997197630277434258182698605085719760100454354038748659919154415208974101407334400), i := 0, f := 0, σ := ⟨4, 9, 10, 2⟩ }
theorem ok_o93 : feChk2 cert2 o93 = true := by decide +kernel

noncomputable def o94 : FE := { u := ⟨4, 9, 10, 3⟩, cl := [⟨4, 9, 10, 3⟩, ⟨4, 10, 9, 3⟩, ⟨9, 4, 10, 3⟩, ⟨9, 10, 4, 3⟩, ⟨10, 4, 9, 3⟩, ⟨10, 9, 4, 3⟩], A := (-637998861480864941583015036210655914001322212056172862119195984273955160653719142400), i := 0, f := 0, σ := ⟨4, 9, 10, 3⟩ }
theorem ok_o94 : feChk2 cert2 o94 = true := by decide +kernel

noncomputable def o95 : FE := { u := ⟨4, 9, 10, 4⟩, cl := [⟨4, 9, 10, 4⟩, ⟨4, 10, 9, 4⟩, ⟨9, 4, 10, 4⟩, ⟨9, 10, 4, 4⟩, ⟨10, 4, 9, 4⟩, ⟨10, 9, 4, 4⟩], A := (-9349484962608738035254971521984799189796751957912857549925986972105358951382515712000), i := 0, f := 0, σ := ⟨4, 9, 10, 4⟩ }
theorem ok_o95 : feChk2 cert2 o95 = true := by decide +kernel

noncomputable def E11 : List FE := [o88, o89, o90, o91, o92, o93, o94, o95]

theorem ok_E11 : E11.all (feChk2 cert2) = true := by
  simp only [E11, List.all_cons, List.all_nil, ok_o88, ok_o89, ok_o90, ok_o91, ok_o92, ok_o93, ok_o94, ok_o95, Bool.and_true]

end TripleSum.A28
