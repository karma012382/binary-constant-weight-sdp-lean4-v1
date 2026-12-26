import WeightBound.A28.Rows
/-! Orbit values, chunk 1 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o8 : FE := { u := ⟨0, 11, 11, 3⟩, cl := [⟨0, 11, 11, 3⟩, ⟨11, 0, 11, 3⟩, ⟨11, 11, 0, 3⟩], A := (-382774884570771960982756022260438874221023154040428249065990247991630760294859407360000), i := 11, f := 1, σ := ⟨0, 11, 11, 3⟩ }
theorem ok_o8 : feChk2 cert2 o8 = true := by decide +kernel

noncomputable def o9 : FE := { u := ⟨0, 12, 12, 2⟩, cl := [⟨0, 12, 12, 2⟩, ⟨12, 0, 12, 2⟩, ⟨12, 12, 0, 2⟩], A := (-21569161768335878687755499508038088928355223202395189223910988816603333093084679372800000), i := 12, f := 1, σ := ⟨0, 12, 12, 2⟩ }
theorem ok_o9 : feChk2 cert2 o9 = true := by decide +kernel

noncomputable def o10 : FE := { u := ⟨0, 13, 13, 1⟩, cl := [⟨0, 13, 13, 1⟩, ⟨13, 0, 13, 1⟩, ⟨13, 13, 0, 1⟩], A := (-754910552202790134596467193023288539123847095676274843074323059466829370376984994240266240000), i := 13, f := 1, σ := ⟨0, 13, 13, 1⟩ }
theorem ok_o10 : feChk2 cert2 o10 = true := by decide +kernel

noncomputable def o11 : FE := { u := ⟨0, 14, 14, 0⟩, cl := [⟨0, 14, 14, 0⟩, ⟨14, 0, 14, 0⟩, ⟨14, 14, 0, 0⟩], A := (-18348639469919648679656872798706067876819268498734686802058886374085765273440334758878904320000), i := 14, f := 1, σ := ⟨0, 14, 14, 0⟩ }
theorem ok_o11 : feChk2 cert2 o11 = true := by decide +kernel

noncomputable def o12 : FE := { u := ⟨4, 4, 4, 6⟩, cl := [⟨4, 4, 4, 6⟩], A := (-1816919414261471815893005344737318189002382501702549217061651416571374245797538299904000), i := 0, f := 0, σ := ⟨4, 4, 4, 6⟩ }
theorem ok_o12 : feChk2 cert2 o12 = true := by decide +kernel

noncomputable def o13 : FE := { u := ⟨4, 4, 4, 7⟩, cl := [⟨4, 4, 4, 7⟩], A := (-1085351901848111236322096241184189461977198629939625169034726153725236796017816371200), i := 0, f := 0, σ := ⟨4, 4, 4, 7⟩ }
theorem ok_o13 : feChk2 cert2 o13 = true := by decide +kernel

noncomputable def o14 : FE := { u := ⟨4, 4, 4, 8⟩, cl := [⟨4, 4, 4, 8⟩], A := (-316142059222995414136640781124291534495279757936556520511439560047679122776155750400), i := 0, f := 0, σ := ⟨4, 4, 4, 8⟩ }
theorem ok_o14 : feChk2 cert2 o14 = true := by decide +kernel

noncomputable def o15 : FE := { u := ⟨4, 4, 4, 9⟩, cl := [⟨4, 4, 4, 9⟩], A := (-1085327748235695783127595071907903863650786436436541501158370226572888484612984012800), i := 0, f := 0, σ := ⟨4, 4, 4, 9⟩ }
theorem ok_o15 : feChk2 cert2 o15 = true := by decide +kernel

noncomputable def E1 : List FE := [o8, o9, o10, o11, o12, o13, o14, o15]

theorem ok_E1 : E1.all (feChk2 cert2) = true := by
  simp only [E1, List.all_cons, List.all_nil, ok_o8, ok_o9, ok_o10, ok_o11, ok_o12, ok_o13, ok_o14, ok_o15, Bool.and_true]

end TripleSum.A28
