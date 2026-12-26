import WeightBound.A28.Rows
/-! Orbit values, chunk 23 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o184 : FE := { u := ⟨5, 7, 11, 2⟩, cl := [⟨5, 7, 11, 2⟩, ⟨5, 11, 7, 2⟩, ⟨7, 5, 11, 2⟩, ⟨7, 11, 5, 2⟩, ⟨11, 5, 7, 2⟩, ⟨11, 7, 5, 2⟩], A := (-3689110078013912840015158154490188861779500834045769267297480113214566325561589760000), i := 0, f := 0, σ := ⟨5, 7, 11, 2⟩ }
theorem ok_o184 : feChk2 cert2 o184 = true := by decide +kernel

noncomputable def o185 : FE := { u := ⟨5, 7, 11, 3⟩, cl := [⟨5, 7, 11, 3⟩, ⟨5, 11, 7, 3⟩, ⟨7, 5, 11, 3⟩, ⟨7, 11, 5, 3⟩, ⟨11, 5, 7, 3⟩, ⟨11, 7, 5, 3⟩], A := (-3689143463160466563368825840075259059188540718615898511414379108630254138926563328000), i := 0, f := 0, σ := ⟨5, 7, 11, 3⟩ }
theorem ok_o185 : feChk2 cert2 o185 = true := by decide +kernel

noncomputable def o186 : FE := { u := ⟨5, 7, 12, 2⟩, cl := [⟨5, 7, 12, 2⟩, ⟨5, 12, 7, 2⟩, ⟨7, 5, 12, 2⟩, ⟨7, 12, 5, 2⟩, ⟨12, 5, 7, 2⟩, ⟨12, 7, 5, 2⟩], A := (-143436787239228879924795026256492703589117549878342854557905080245109132553994895360000), i := 0, f := 0, σ := ⟨5, 7, 12, 2⟩ }
theorem ok_o186 : feChk2 cert2 o186 = true := by decide +kernel

noncomputable def o187 : FE := { u := ⟨5, 8, 8, 1⟩, cl := [⟨5, 8, 8, 1⟩, ⟨8, 5, 8, 1⟩, ⟨8, 8, 5, 1⟩], A := (-19408503946035314668160660313808264052972966633504905783121089569625498900506869760000), i := 0, f := 0, σ := ⟨5, 8, 8, 1⟩ }
theorem ok_o187 : feChk2 cert2 o187 = true := by decide +kernel

noncomputable def o188 : FE := { u := ⟨5, 8, 8, 2⟩, cl := [⟨5, 8, 8, 2⟩, ⟨8, 5, 8, 2⟩, ⟨8, 8, 5, 2⟩], A := (-384413320641486956123018539914925862572501727471214063076612162621665184608524697600), i := 0, f := 0, σ := ⟨5, 8, 8, 2⟩ }
theorem ok_o188 : feChk2 cert2 o188 = true := by decide +kernel

noncomputable def o189 : FE := { u := ⟨5, 8, 8, 3⟩, cl := [⟨5, 8, 8, 3⟩, ⟨8, 5, 8, 3⟩, ⟨8, 8, 5, 3⟩], A := (-46239929172910688705635472567124482170201103803860633635292275860227603632121446400), i := 0, f := 0, σ := ⟨5, 8, 8, 3⟩ }
theorem ok_o189 : feChk2 cert2 o189 = true := by decide +kernel

noncomputable def o190 : FE := { u := ⟨5, 8, 8, 4⟩, cl := [⟨5, 8, 8, 4⟩, ⟨8, 5, 8, 4⟩, ⟨8, 8, 5, 4⟩], A := (-46239971732173333954226548005451748349520080061096633966149870777247173907474022400), i := 0, f := 0, σ := ⟨5, 8, 8, 4⟩ }
theorem ok_o190 : feChk2 cert2 o190 = true := by decide +kernel

noncomputable def o191 : FE := { u := ⟨5, 8, 8, 5⟩, cl := [⟨5, 8, 8, 5⟩, ⟨8, 5, 8, 5⟩, ⟨8, 8, 5, 5⟩], A := (-384416158679305592838262570513260904585730395662295892248153634555415562446018969600), i := 0, f := 0, σ := ⟨5, 8, 8, 5⟩ }
theorem ok_o191 : feChk2 cert2 o191 = true := by decide +kernel

noncomputable def E23 : List FE := [o184, o185, o186, o187, o188, o189, o190, o191]

theorem ok_E23 : E23.all (feChk2 cert2) = true := by
  simp only [E23, List.all_cons, List.all_nil, ok_o184, ok_o185, ok_o186, ok_o187, ok_o188, ok_o189, ok_o190, ok_o191, Bool.and_true]

end TripleSum.A28
