import WeightBound.A28.Rows
/-! Orbit values, chunk 0 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o0 : FE := { u := ⟨0, 0, 0, 14⟩, cl := [⟨0, 0, 0, 14⟩], A := (-182714578939353144461834546189942247395294954792060185618651339861015276955935703040000), i := 0, f := 1, σ := ⟨0, 0, 0, 14⟩ }
theorem ok_o0 : feChk2 cert2 o0 = true := by decide +kernel

noncomputable def o1 : FE := { u := ⟨0, 4, 4, 10⟩, cl := [⟨0, 4, 4, 10⟩, ⟨4, 0, 4, 10⟩, ⟨4, 4, 0, 10⟩], A := (-40028602345764119639680235522627872385126806183587205501127739340373216216355962880000), i := 4, f := 1, σ := ⟨0, 4, 4, 10⟩ }
theorem ok_o1 : feChk2 cert2 o1 = true := by decide +kernel

noncomputable def o2 : FE := { u := ⟨0, 5, 5, 9⟩, cl := [⟨0, 5, 5, 9⟩, ⟨5, 0, 5, 9⟩, ⟨5, 5, 0, 9⟩], A := (-33168508445140600982693015427286987512590018749548612637067667943005048647901511680000), i := 5, f := 1, σ := ⟨0, 5, 5, 9⟩ }
theorem ok_o2 : feChk2 cert2 o2 = true := by decide +kernel

noncomputable def o3 : FE := { u := ⟨0, 6, 6, 8⟩, cl := [⟨0, 6, 6, 8⟩, ⟨6, 0, 6, 8⟩, ⟨6, 6, 0, 8⟩], A := (-6263817706251623140894389078449479743842237429807223265049060220151755489285242880000), i := 6, f := 1, σ := ⟨0, 6, 6, 8⟩ }
theorem ok_o3 : feChk2 cert2 o3 = true := by decide +kernel

noncomputable def o4 : FE := { u := ⟨0, 7, 7, 7⟩, cl := [⟨0, 7, 7, 7⟩, ⟨7, 0, 7, 7⟩, ⟨7, 7, 0, 7⟩], A := (-7081999845057912066104634918615323032164242136613615512321450232568479836945776640000), i := 7, f := 1, σ := ⟨0, 7, 7, 7⟩ }
theorem ok_o4 : feChk2 cert2 o4 = true := by decide +kernel

noncomputable def o5 : FE := { u := ⟨0, 8, 8, 6⟩, cl := [⟨0, 8, 8, 6⟩, ⟨8, 0, 8, 6⟩, ⟨8, 8, 0, 6⟩], A := (-7502950179400090465933441663452058774541253542568280721947139506627193444090511360000), i := 8, f := 1, σ := ⟨0, 8, 8, 6⟩ }
theorem ok_o5 : feChk2 cert2 o5 = true := by decide +kernel

noncomputable def o6 : FE := { u := ⟨0, 9, 9, 5⟩, cl := [⟨0, 9, 9, 5⟩, ⟨9, 0, 9, 5⟩, ⟨9, 9, 0, 5⟩], A := (-17143406624087938023595052314221875354537203329112179122033903226823176382096343040000), i := 9, f := 1, σ := ⟨0, 9, 9, 5⟩ }
theorem ok_o6 : feChk2 cert2 o6 = true := by decide +kernel

noncomputable def o7 : FE := { u := ⟨0, 10, 10, 4⟩, cl := [⟨0, 10, 10, 4⟩, ⟨10, 0, 10, 4⟩, ⟨10, 10, 0, 4⟩], A := (-86873402388335115828648849554081088044879558523212409522217695703596998122631331840000), i := 10, f := 1, σ := ⟨0, 10, 10, 4⟩ }
theorem ok_o7 : feChk2 cert2 o7 = true := by decide +kernel

noncomputable def E0 : List FE := [o0, o1, o2, o3, o4, o5, o6, o7]

theorem ok_E0 : E0.all (feChk2 cert2) = true := by
  simp only [E0, List.all_cons, List.all_nil, ok_o0, ok_o1, ok_o2, ok_o3, ok_o4, ok_o5, ok_o6, ok_o7, Bool.and_true]

end TripleSum.A28
