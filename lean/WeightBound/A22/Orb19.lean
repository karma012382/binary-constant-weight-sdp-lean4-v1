import WeightBound.A22.Rows
/-! Orbit values, chunk 19 (A22). -/
namespace TripleSum.A22
open TripleSum
set_option maxRecDepth 100000

noncomputable def o152 : FE := { u := ⟨6, 7, 7, 0⟩, cl := [⟨6, 7, 7, 0⟩, ⟨7, 6, 7, 0⟩, ⟨7, 7, 6, 0⟩], A := (-2240379575748954216628972247039792324439215174133707715844767744000), i := 0, f := 0, σ := ⟨6, 7, 7, 0⟩ }
theorem ok_o152 : feChk2 cert2 o152 = true := by decide +kernel

noncomputable def o153 : FE := { u := ⟨6, 7, 7, 1⟩, cl := [⟨6, 7, 7, 1⟩, ⟨7, 6, 7, 1⟩, ⟨7, 7, 6, 1⟩], A := (-16950830832371723318624537348437453985837525968437067727002140672000), i := 0, f := 0, σ := ⟨6, 7, 7, 1⟩ }
theorem ok_o153 : feChk2 cert2 o153 = true := by decide +kernel

noncomputable def o154 : FE := { u := ⟨6, 7, 7, 2⟩, cl := [⟨6, 7, 7, 2⟩, ⟨7, 6, 7, 2⟩, ⟨7, 7, 6, 2⟩], A := (-1340713787219748326054814769456166482720368351255344984226841755648000), i := 0, f := 0, σ := ⟨6, 7, 7, 2⟩ }
theorem ok_o154 : feChk2 cert2 o154 = true := by decide +kernel

noncomputable def o155 : FE := { u := ⟨6, 7, 8, 0⟩, cl := [⟨6, 7, 8, 0⟩, ⟨6, 8, 7, 0⟩, ⟨7, 6, 8, 0⟩, ⟨7, 8, 6, 0⟩, ⟨8, 6, 7, 0⟩, ⟨8, 7, 6, 0⟩], A := (-31746854991929972465482910473673622679474615349005354616612506828800), i := 0, f := 0, σ := ⟨6, 7, 8, 0⟩ }
theorem ok_o155 : feChk2 cert2 o155 = true := by decide +kernel

noncomputable def o156 : FE := { u := ⟨6, 7, 8, 1⟩, cl := [⟨6, 7, 8, 1⟩, ⟨6, 8, 7, 1⟩, ⟨7, 6, 8, 1⟩, ⟨7, 8, 6, 1⟩, ⟨8, 6, 7, 1⟩, ⟨8, 7, 6, 1⟩], A := (-1012210143703039596762997547860632249321349363012605823097939951616000), i := 0, f := 0, σ := ⟨6, 7, 8, 1⟩ }
theorem ok_o156 : feChk2 cert2 o156 = true := by decide +kernel

noncomputable def o157 : FE := { u := ⟨6, 7, 9, 0⟩, cl := [⟨6, 7, 9, 0⟩, ⟨6, 9, 7, 0⟩, ⟨7, 6, 9, 0⟩, ⟨7, 9, 6, 0⟩, ⟨9, 6, 7, 0⟩, ⟨9, 7, 6, 0⟩], A := (-935813382339215203718551787220846917210058474297390261776248995840000), i := 0, f := 0, σ := ⟨6, 7, 9, 0⟩ }
theorem ok_o157 : feChk2 cert2 o157 = true := by decide +kernel

noncomputable def o158 : FE := { u := ⟨6, 8, 8, 0⟩, cl := [⟨6, 8, 8, 0⟩, ⟨8, 6, 8, 0⟩, ⟨8, 8, 6, 0⟩], A := (-478850594585208642067189526946971082234494448385308280230204407808000), i := 0, f := 0, σ := ⟨6, 8, 8, 0⟩ }
theorem ok_o158 : feChk2 cert2 o158 = true := by decide +kernel

noncomputable def o159 : FE := { u := ⟨7, 7, 7, 0⟩, cl := [⟨7, 7, 7, 0⟩], A := (-8250862466416413010817218394841363018152203051654238329934708736000), i := 0, f := 0, σ := ⟨7, 7, 7, 0⟩ }
theorem ok_o159 : feChk2 cert2 o159 = true := by decide +kernel

noncomputable def E19 : List FE := [o152, o153, o154, o155, o156, o157, o158, o159]

theorem ok_E19 : E19.all (feChk2 cert2) = true := by
  simp only [E19, List.all_cons, List.all_nil, ok_o152, ok_o153, ok_o154, ok_o155, ok_o156, ok_o157, ok_o158, ok_o159, Bool.and_true]

end TripleSum.A22
