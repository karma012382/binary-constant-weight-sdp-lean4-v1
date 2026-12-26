import WeightBound.A27.Rows
/-! Orbit values, chunk 25 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o200 : FE := { u := ⟨6, 6, 6, 1⟩, cl := [⟨6, 6, 6, 1⟩], A := (-35652422004311051634722966533696389120000), i := 0, f := 0, σ := ⟨6, 6, 6, 1⟩ }
theorem ok_o200 : feChk cert o200 = true := by decide +kernel

noncomputable def o201 : FE := { u := ⟨6, 6, 6, 2⟩, cl := [⟨6, 6, 6, 2⟩], A := 48595280961322281556365663773172695040, i := 6, f := 121500, σ := ⟨6, 6, 6, 2⟩ }
theorem ok_o201 : feChk cert o201 = true := by decide +kernel

noncomputable def o202 : FE := { u := ⟨6, 6, 6, 3⟩, cl := [⟨6, 6, 6, 3⟩], A := (-144233861529941511804146543646128209920), i := 0, f := 0, σ := ⟨6, 6, 6, 3⟩ }
theorem ok_o202 : feChk cert o202 = true := by decide +kernel

noncomputable def o203 : FE := { u := ⟨6, 6, 6, 4⟩, cl := [⟨6, 6, 6, 4⟩], A := (-425475948010908705172595088705516994560), i := 0, f := 0, σ := ⟨6, 6, 6, 4⟩ }
theorem ok_o203 : feChk cert o203 = true := by decide +kernel

noncomputable def o204 : FE := { u := ⟨6, 6, 6, 5⟩, cl := [⟨6, 6, 6, 5⟩], A := (-1532643280526173925774379268083548160000), i := 0, f := 0, σ := ⟨6, 6, 6, 5⟩ }
theorem ok_o204 : feChk cert o204 = true := by decide +kernel

noncomputable def o205 : FE := { u := ⟨6, 6, 6, 6⟩, cl := [⟨6, 6, 6, 6⟩], A := (-657239220132866505407764980445269196800000), i := 0, f := 0, σ := ⟨6, 6, 6, 6⟩ }
theorem ok_o205 : feChk cert o205 = true := by decide +kernel

noncomputable def o206 : FE := { u := ⟨6, 6, 7, 0⟩, cl := [⟨6, 6, 7, 0⟩, ⟨6, 7, 6, 0⟩, ⟨7, 6, 6, 0⟩], A := 4525279063331786196438246261403649310720000, i := 7, f := 49, σ := ⟨7, 6, 6, 0⟩ }
theorem ok_o206 : feChk cert o206 = true := by decide +kernel

noncomputable def o207 : FE := { u := ⟨6, 6, 7, 1⟩, cl := [⟨6, 6, 7, 1⟩, ⟨6, 7, 6, 1⟩, ⟨7, 6, 6, 1⟩], A := 1249517084495955223667849624807276544000, i := 7, f := 17640, σ := ⟨7, 6, 6, 1⟩ }
theorem ok_o207 : feChk cert o207 = true := by decide +kernel

noncomputable def E25 : List FE := [o200, o201, o202, o203, o204, o205, o206, o207]

theorem ok_E25 : E25.all (feChk cert) = true := by
  simp only [E25, List.all_cons, List.all_nil, ok_o200, ok_o201, ok_o202, ok_o203, ok_o204, ok_o205, ok_o206, ok_o207, Bool.and_true]

end TripleSum.A27
