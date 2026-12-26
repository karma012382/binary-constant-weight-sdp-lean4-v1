import WeightBound.A22.Rows
/-! Orbit values, chunk 11 (A22). -/
namespace TripleSum.A22
open TripleSum
set_option maxRecDepth 100000

noncomputable def o88 : FE := { u := ⟨4, 6, 6, 0⟩, cl := [⟨4, 6, 6, 0⟩, ⟨6, 4, 6, 0⟩, ⟨6, 6, 4, 0⟩], A := (-20587452644242126367172175116021760893165839047828714132172124979200), i := 0, f := 0, σ := ⟨4, 6, 6, 0⟩ }
theorem ok_o88 : feChk2 cert2 o88 = true := by decide +kernel

noncomputable def o89 : FE := { u := ⟨4, 6, 6, 1⟩, cl := [⟨4, 6, 6, 1⟩, ⟨6, 4, 6, 1⟩, ⟨6, 6, 4, 1⟩], A := (-1619322798454128127372618146475587302806034380636214315356331704320), i := 0, f := 0, σ := ⟨4, 6, 6, 1⟩ }
theorem ok_o89 : feChk2 cert2 o89 = true := by decide +kernel

noncomputable def o90 : FE := { u := ⟨4, 6, 6, 2⟩, cl := [⟨4, 6, 6, 2⟩, ⟨6, 4, 6, 2⟩, ⟨6, 6, 4, 2⟩], A := (-1866862081283402283976341814561928974085870632845897173077894103040), i := 0, f := 0, σ := ⟨4, 6, 6, 2⟩ }
theorem ok_o90 : feChk2 cert2 o90 = true := by decide +kernel

noncomputable def o91 : FE := { u := ⟨4, 6, 6, 3⟩, cl := [⟨4, 6, 6, 3⟩, ⟨6, 4, 6, 3⟩, ⟨6, 6, 4, 3⟩], A := (-40075672276363053151478839786716051907881283467476202077066687938560), i := 0, f := 0, σ := ⟨4, 6, 6, 3⟩ }
theorem ok_o91 : feChk2 cert2 o91 = true := by decide +kernel

noncomputable def o92 : FE := { u := ⟨4, 6, 7, 0⟩, cl := [⟨4, 6, 7, 0⟩, ⟨4, 7, 6, 0⟩, ⟨6, 4, 7, 0⟩, ⟨6, 7, 4, 0⟩, ⟨7, 4, 6, 0⟩, ⟨7, 6, 4, 0⟩], A := (-12331240490251856010168695709024036706646251273662304363853591347200), i := 0, f := 0, σ := ⟨4, 6, 7, 0⟩ }
theorem ok_o92 : feChk2 cert2 o92 = true := by decide +kernel

noncomputable def o93 : FE := { u := ⟨4, 6, 7, 1⟩, cl := [⟨4, 6, 7, 1⟩, ⟨4, 7, 6, 1⟩, ⟨6, 4, 7, 1⟩, ⟨6, 7, 4, 1⟩, ⟨7, 4, 6, 1⟩, ⟨7, 6, 4, 1⟩], A := (-3079473801089598381833926320395501162136634499459617116120101683200), i := 0, f := 0, σ := ⟨4, 6, 7, 1⟩ }
theorem ok_o93 : feChk2 cert2 o93 = true := by decide +kernel

noncomputable def o94 : FE := { u := ⟨4, 6, 7, 2⟩, cl := [⟨4, 6, 7, 2⟩, ⟨4, 7, 6, 2⟩, ⟨6, 4, 7, 2⟩, ⟨6, 7, 4, 2⟩, ⟨7, 4, 6, 2⟩, ⟨7, 6, 4, 2⟩], A := (-10546662257367740586327142556468479399498108845623790725747819151360), i := 0, f := 0, σ := ⟨4, 6, 7, 2⟩ }
theorem ok_o94 : feChk2 cert2 o94 = true := by decide +kernel

noncomputable def o95 : FE := { u := ⟨4, 6, 8, 0⟩, cl := [⟨4, 6, 8, 0⟩, ⟨4, 8, 6, 0⟩, ⟨6, 4, 8, 0⟩, ⟨6, 8, 4, 0⟩, ⟨8, 4, 6, 0⟩, ⟨8, 6, 4, 0⟩], A := (-19062671589684078703239591611234864555512536519986723909475395174400), i := 0, f := 0, σ := ⟨4, 6, 8, 0⟩ }
theorem ok_o95 : feChk2 cert2 o95 = true := by decide +kernel

noncomputable def E11 : List FE := [o88, o89, o90, o91, o92, o93, o94, o95]

theorem ok_E11 : E11.all (feChk2 cert2) = true := by
  simp only [E11, List.all_cons, List.all_nil, ok_o88, ok_o89, ok_o90, ok_o91, ok_o92, ok_o93, ok_o94, ok_o95, Bool.and_true]

end TripleSum.A22
