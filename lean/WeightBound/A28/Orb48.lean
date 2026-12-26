import WeightBound.A28.Rows
/-! Orbit values, chunk 48 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o384 : FE := { u := ⟨7, 8, 8, 0⟩, cl := [⟨7, 8, 8, 0⟩, ⟨8, 7, 8, 0⟩, ⟨8, 8, 7, 0⟩], A := (-3525320207030042553224008989834658508640865308369921619538321705837611606477380318658560000), i := 0, f := 0, σ := ⟨7, 8, 8, 0⟩ }
theorem ok_o384 : feChk2 cert2 o384 = true := by decide +kernel

noncomputable def o385 : FE := { u := ⟨7, 8, 8, 1⟩, cl := [⟨7, 8, 8, 1⟩, ⟨8, 7, 8, 1⟩, ⟨8, 8, 7, 1⟩], A := (-110134086119447424334395075612274949069322740150201381541491654258598183929118720000), i := 0, f := 0, σ := ⟨7, 8, 8, 1⟩ }
theorem ok_o385 : feChk2 cert2 o385 = true := by decide +kernel

noncomputable def o386 : FE := { u := ⟨7, 8, 8, 2⟩, cl := [⟨7, 8, 8, 2⟩, ⟨8, 7, 8, 2⟩, ⟨8, 8, 7, 2⟩], A := (-12491374886986157055757788038643018818090157180759641646747784205391816615096483840), i := 0, f := 0, σ := ⟨7, 8, 8, 2⟩ }
theorem ok_o386 : feChk2 cert2 o386 = true := by decide +kernel

noncomputable def o387 : FE := { u := ⟨7, 8, 8, 3⟩, cl := [⟨7, 8, 8, 3⟩, ⟨8, 7, 8, 3⟩, ⟨8, 8, 7, 3⟩], A := (-12491374377932379728922132582225527375780761148715844268030778957375723446709780480), i := 0, f := 0, σ := ⟨7, 8, 8, 3⟩ }
theorem ok_o387 : feChk2 cert2 o387 = true := by decide +kernel

noncomputable def o388 : FE := { u := ⟨7, 8, 8, 4⟩, cl := [⟨7, 8, 8, 4⟩, ⟨8, 7, 8, 4⟩, ⟨8, 8, 7, 4⟩], A := (-110134635276822977952192739344883135447941923177878776425924170736528626896863232000), i := 0, f := 0, σ := ⟨7, 8, 8, 4⟩ }
theorem ok_o388 : feChk2 cert2 o388 = true := by decide +kernel

noncomputable def o389 : FE := { u := ⟨7, 8, 8, 5⟩, cl := [⟨7, 8, 8, 5⟩, ⟨8, 7, 8, 5⟩, ⟨8, 8, 7, 5⟩], A := (-3525848057373192797814636313273105372743495269889442048721625168950493007213192198225920000), i := 0, f := 0, σ := ⟨7, 8, 8, 5⟩ }
theorem ok_o389 : feChk2 cert2 o389 = true := by decide +kernel

noncomputable def o390 : FE := { u := ⟨7, 8, 9, 0⟩, cl := [⟨7, 8, 9, 0⟩, ⟨7, 9, 8, 0⟩, ⟨8, 7, 9, 0⟩, ⟨8, 9, 7, 0⟩, ⟨9, 7, 8, 0⟩, ⟨9, 8, 7, 0⟩], A := (-2073294387800463253479345523515138919951537118195097998370620047312119094698835968000), i := 0, f := 0, σ := ⟨7, 8, 9, 0⟩ }
theorem ok_o390 : feChk2 cert2 o390 = true := by decide +kernel

noncomputable def o391 : FE := { u := ⟨7, 8, 9, 1⟩, cl := [⟨7, 8, 9, 1⟩, ⟨7, 9, 8, 1⟩, ⟨8, 7, 9, 1⟩, ⟨8, 9, 7, 1⟩, ⟨9, 7, 8, 1⟩, ⟨9, 8, 7, 1⟩], A := (-65442956966408039997803532546343452371319388263526632369929861456605086633846374400), i := 0, f := 0, σ := ⟨7, 8, 9, 1⟩ }
theorem ok_o391 : feChk2 cert2 o391 = true := by decide +kernel

noncomputable def E48 : List FE := [o384, o385, o386, o387, o388, o389, o390, o391]

theorem ok_E48 : E48.all (feChk2 cert2) = true := by
  simp only [E48, List.all_cons, List.all_nil, ok_o384, ok_o385, ok_o386, ok_o387, ok_o388, ok_o389, ok_o390, ok_o391, Bool.and_true]

end TripleSum.A28
