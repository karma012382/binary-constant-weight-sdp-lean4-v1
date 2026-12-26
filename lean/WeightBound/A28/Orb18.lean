import WeightBound.A28.Rows
/-! Orbit values, chunk 18 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o144 : FE := { u := ⟨5, 5, 10, 4⟩, cl := [⟨5, 5, 10, 4⟩, ⟨5, 10, 5, 4⟩, ⟨10, 5, 5, 4⟩], A := (-1739221103543252588721146224320370897534439753133629896474296044597658180068106609623040000), i := 0, f := 0, σ := ⟨5, 5, 10, 4⟩ }
theorem ok_o144 : feChk2 cert2 o144 = true := by decide +kernel

noncomputable def o145 : FE := { u := ⟨5, 6, 6, 3⟩, cl := [⟨5, 6, 6, 3⟩, ⟨6, 5, 6, 3⟩, ⟨6, 6, 5, 3⟩], A := (-26548748603876975059233494618937946693627993095341611391402266164841372971755616652492800000), i := 0, f := 0, σ := ⟨5, 6, 6, 3⟩ }
theorem ok_o145 : feChk2 cert2 o145 = true := by decide +kernel

noncomputable def o146 : FE := { u := ⟨5, 6, 6, 4⟩, cl := [⟨5, 6, 6, 4⟩, ⟨6, 5, 6, 4⟩, ⟨6, 6, 5, 4⟩], A := (-290756907058885598441508779550161360568388888742932466589157960307599644493558579200), i := 0, f := 0, σ := ⟨5, 6, 6, 4⟩ }
theorem ok_o146 : feChk2 cert2 o146 = true := by decide +kernel

noncomputable def o147 : FE := { u := ⟨5, 6, 6, 5⟩, cl := [⟨5, 6, 6, 5⟩, ⟨6, 5, 6, 5⟩, ⟨6, 6, 5, 5⟩], A := (-35620940163031961515962458758392488271976821922310544994491848815169459309248512000), i := 0, f := 0, σ := ⟨5, 6, 6, 5⟩ }
theorem ok_o147 : feChk2 cert2 o147 = true := by decide +kernel

noncomputable def o148 : FE := { u := ⟨5, 6, 6, 6⟩, cl := [⟨5, 6, 6, 6⟩, ⟨6, 5, 6, 6⟩, ⟨6, 6, 5, 6⟩], A := (-35620861873890557670107221798531123301058911566075961715375546699762825868974489600), i := 0, f := 0, σ := ⟨5, 6, 6, 6⟩ }
theorem ok_o148 : feChk2 cert2 o148 = true := by decide +kernel

noncomputable def o149 : FE := { u := ⟨5, 6, 6, 7⟩, cl := [⟨5, 6, 6, 7⟩, ⟨6, 5, 6, 7⟩, ⟨6, 6, 5, 7⟩], A := (-290758210862322838043114273044777379079677402538595945879660066346781471105299251200), i := 0, f := 0, σ := ⟨5, 6, 6, 7⟩ }
theorem ok_o149 : feChk2 cert2 o149 = true := by decide +kernel

noncomputable def o150 : FE := { u := ⟨5, 6, 6, 8⟩, cl := [⟨5, 6, 6, 8⟩, ⟨6, 5, 6, 8⟩, ⟨6, 6, 5, 8⟩], A := (-26548898389146465972945138457900411636114179232088261644963587882898051234907478042869760000), i := 0, f := 0, σ := ⟨5, 6, 6, 8⟩ }
theorem ok_o150 : feChk2 cert2 o150 = true := by decide +kernel

noncomputable def o151 : FE := { u := ⟨5, 6, 7, 3⟩, cl := [⟨5, 6, 7, 3⟩, ⟨5, 7, 6, 3⟩, ⟨6, 5, 7, 3⟩, ⟨6, 7, 5, 3⟩, ⟨7, 5, 6, 3⟩, ⟨7, 6, 5, 3⟩], A := (-3756458946663990815706899374017887755358275700964733410080883758862050240508198912000), i := 0, f := 0, σ := ⟨5, 6, 7, 3⟩ }
theorem ok_o151 : feChk2 cert2 o151 = true := by decide +kernel

noncomputable def E18 : List FE := [o144, o145, o146, o147, o148, o149, o150, o151]

theorem ok_E18 : E18.all (feChk2 cert2) = true := by
  simp only [E18, List.all_cons, List.all_nil, ok_o144, ok_o145, ok_o146, ok_o147, ok_o148, ok_o149, ok_o150, ok_o151, Bool.and_true]

end TripleSum.A28
