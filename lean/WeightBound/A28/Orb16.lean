import WeightBound.A28.Rows
/-! Orbit values, chunk 16 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o128 : FE := { u := ⟨5, 5, 5, 8⟩, cl := [⟨5, 5, 5, 8⟩], A := (-17063799549211868305838169296414961790126060868603537205838901744608055280477300326400), i := 0, f := 0, σ := ⟨5, 5, 5, 8⟩ }
theorem ok_o128 : feChk2 cert2 o128 = true := by decide +kernel

noncomputable def o129 : FE := { u := ⟨5, 5, 5, 9⟩, cl := [⟨5, 5, 5, 9⟩], A := (-178795928922052582670278819139995494655772978802862568080385606747187218723666657280000), i := 0, f := 0, σ := ⟨5, 5, 5, 9⟩ }
theorem ok_o129 : feChk2 cert2 o129 = true := by decide +kernel

noncomputable def o130 : FE := { u := ⟨5, 5, 6, 4⟩, cl := [⟨5, 5, 6, 4⟩, ⟨5, 6, 5, 4⟩, ⟨6, 5, 5, 4⟩], A := (-41008603079936757901257899319742302710439778414127798762782740960705719471947382784000), i := 0, f := 0, σ := ⟨5, 5, 6, 4⟩ }
theorem ok_o130 : feChk2 cert2 o130 = true := by decide +kernel

noncomputable def o131 : FE := { u := ⟨5, 5, 6, 5⟩, cl := [⟨5, 5, 6, 5⟩, ⟨5, 6, 5, 5⟩, ⟨6, 5, 5, 5⟩], A := (-388602147310280970728112275024967676505240468391666984749032090364570137722145996800), i := 0, f := 0, σ := ⟨5, 5, 6, 5⟩ }
theorem ok_o131 : feChk2 cert2 o131 = true := by decide +kernel

noncomputable def o132 : FE := { u := ⟨5, 5, 6, 6⟩, cl := [⟨5, 5, 6, 6⟩, ⟨5, 6, 5, 6⟩, ⟨6, 5, 5, 6⟩], A := (-129947634909468903681200323438022579126250796506578352961126612995922607697454694400), i := 0, f := 0, σ := ⟨5, 5, 6, 6⟩ }
theorem ok_o132 : feChk2 cert2 o132 = true := by decide +kernel

noncomputable def o133 : FE := { u := ⟨5, 5, 6, 7⟩, cl := [⟨5, 5, 6, 7⟩, ⟨5, 6, 5, 7⟩, ⟨6, 5, 5, 7⟩], A := (-388617784809484924491826339505752834243186373967875434476161524431938291978836377600), i := 0, f := 0, σ := ⟨5, 5, 6, 7⟩ }
theorem ok_o133 : feChk2 cert2 o133 = true := by decide +kernel

noncomputable def o134 : FE := { u := ⟨5, 5, 6, 8⟩, cl := [⟨5, 5, 6, 8⟩, ⟨5, 6, 5, 8⟩, ⟨6, 5, 5, 8⟩], A := (-41011758792201115001168080126373094759652866551200138696930724154191718490570752000000), i := 0, f := 0, σ := ⟨5, 5, 6, 8⟩ }
theorem ok_o134 : feChk2 cert2 o134 = true := by decide +kernel

noncomputable def o135 : FE := { u := ⟨5, 5, 7, 4⟩, cl := [⟨5, 5, 7, 4⟩, ⟨5, 7, 5, 4⟩, ⟨7, 5, 5, 4⟩], A := (-2033872791991456471680956742004608938718188400268454171343355030777820464866656256000), i := 0, f := 0, σ := ⟨5, 5, 7, 4⟩ }
theorem ok_o135 : feChk2 cert2 o135 = true := by decide +kernel

noncomputable def E16 : List FE := [o128, o129, o130, o131, o132, o133, o134, o135]

theorem ok_E16 : E16.all (feChk2 cert2) = true := by
  simp only [E16, List.all_cons, List.all_nil, ok_o128, ok_o129, ok_o130, ok_o131, ok_o132, ok_o133, ok_o134, ok_o135, Bool.and_true]

end TripleSum.A28
