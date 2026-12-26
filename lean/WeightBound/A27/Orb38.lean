import WeightBound.A27.Rows
/-! Orbit values, chunk 38 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o304 : FE := { u := ⟨7, 8, 9, 2⟩, cl := [⟨7, 8, 9, 2⟩, ⟨7, 9, 8, 2⟩, ⟨8, 7, 9, 2⟩, ⟨8, 9, 7, 2⟩, ⟨9, 7, 8, 2⟩, ⟨9, 8, 7, 2⟩], A := (-6788238415692344820627925381549129728000), i := 0, f := 0, σ := ⟨7, 8, 9, 2⟩ }
theorem ok_o304 : feChk cert o304 = true := by decide +kernel

noncomputable def o305 : FE := { u := ⟨7, 8, 9, 3⟩, cl := [⟨7, 8, 9, 3⟩, ⟨7, 9, 8, 3⟩, ⟨8, 7, 9, 3⟩, ⟨8, 9, 7, 3⟩, ⟨9, 7, 8, 3⟩, ⟨9, 8, 7, 3⟩], A := 152817561904736427545818299438358069248000, i := 7, f := 70, σ := ⟨7, 8, 9, 3⟩ }
theorem ok_o305 : feChk cert o305 = true := by decide +kernel

noncomputable def o306 : FE := { u := ⟨7, 8, 10, 0⟩, cl := [⟨7, 8, 10, 0⟩, ⟨7, 10, 8, 0⟩, ⟨8, 7, 10, 0⟩, ⟨8, 10, 7, 0⟩, ⟨10, 7, 8, 0⟩, ⟨10, 8, 7, 0⟩], A := (-3134893537818773652773631577873711104000), i := 0, f := 0, σ := ⟨7, 8, 10, 0⟩ }
theorem ok_o306 : feChk cert o306 = true := by decide +kernel

noncomputable def o307 : FE := { u := ⟨7, 8, 10, 1⟩, cl := [⟨7, 8, 10, 1⟩, ⟨7, 10, 8, 1⟩, ⟨8, 7, 10, 1⟩, ⟨8, 10, 7, 1⟩, ⟨10, 7, 8, 1⟩, ⟨10, 8, 7, 1⟩], A := (-9516424238728233054659513000421595545600), i := 0, f := 0, σ := ⟨7, 8, 10, 1⟩ }
theorem ok_o307 : feChk cert o307 = true := by decide +kernel

noncomputable def o308 : FE := { u := ⟨7, 8, 10, 2⟩, cl := [⟨7, 8, 10, 2⟩, ⟨7, 10, 8, 2⟩, ⟨8, 7, 10, 2⟩, ⟨8, 10, 7, 2⟩, ⟨10, 7, 8, 2⟩, ⟨10, 8, 7, 2⟩], A := (-405308029124654640701626548189086613504000), i := 0, f := 0, σ := ⟨7, 8, 10, 2⟩ }
theorem ok_o308 : feChk cert o308 = true := by decide +kernel

noncomputable def o309 : FE := { u := ⟨7, 8, 11, 0⟩, cl := [⟨7, 8, 11, 0⟩, ⟨7, 11, 8, 0⟩, ⟨8, 7, 11, 0⟩, ⟨8, 11, 7, 0⟩, ⟨11, 7, 8, 0⟩, ⟨11, 8, 7, 0⟩], A := (-9784634402814301020482859661566935040000), i := 0, f := 0, σ := ⟨7, 8, 11, 0⟩ }
theorem ok_o309 : feChk cert o309 = true := by decide +kernel

noncomputable def o310 : FE := { u := ⟨7, 8, 11, 1⟩, cl := [⟨7, 8, 11, 1⟩, ⟨7, 11, 8, 1⟩, ⟨8, 7, 11, 1⟩, ⟨8, 11, 7, 1⟩, ⟨11, 7, 8, 1⟩, ⟨11, 8, 7, 1⟩], A := (-1103641056280355941847405831670423827251200), i := 0, f := 0, σ := ⟨7, 8, 11, 1⟩ }
theorem ok_o310 : feChk cert o310 = true := by decide +kernel

noncomputable def o311 : FE := { u := ⟨7, 8, 12, 0⟩, cl := [⟨7, 8, 12, 0⟩, ⟨7, 12, 8, 0⟩, ⟨8, 7, 12, 0⟩, ⟨8, 12, 7, 0⟩, ⟨12, 7, 8, 0⟩, ⟨12, 8, 7, 0⟩], A := (-864300113937127034527709478981892741005312000), i := 0, f := 0, σ := ⟨7, 8, 12, 0⟩ }
theorem ok_o311 : feChk cert o311 = true := by decide +kernel

noncomputable def E38 : List FE := [o304, o305, o306, o307, o308, o309, o310, o311]

theorem ok_E38 : E38.all (feChk cert) = true := by
  simp only [E38, List.all_cons, List.all_nil, ok_o304, ok_o305, ok_o306, ok_o307, ok_o308, ok_o309, ok_o310, ok_o311, Bool.and_true]

end TripleSum.A27
