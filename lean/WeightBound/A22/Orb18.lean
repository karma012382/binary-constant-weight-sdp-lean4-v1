import WeightBound.A22.Rows
/-! Orbit values, chunk 18 (A22). -/
namespace TripleSum.A22
open TripleSum
set_option maxRecDepth 100000

noncomputable def o144 : FE := { u := ⟨6, 6, 6, 2⟩, cl := [⟨6, 6, 6, 2⟩], A := (-6739875713883199889379889823974459666486811920961906606000308224000), i := 0, f := 0, σ := ⟨6, 6, 6, 2⟩ }
theorem ok_o144 : feChk2 cert2 o144 = true := by decide +kernel

noncomputable def o145 : FE := { u := ⟨6, 6, 6, 3⟩, cl := [⟨6, 6, 6, 3⟩], A := (-56628622299166084733211455402853018036449681030099798726383633628399665152000), i := 0, f := 0, σ := ⟨6, 6, 6, 3⟩ }
theorem ok_o145 : feChk2 cert2 o145 = true := by decide +kernel

noncomputable def o146 : FE := { u := ⟨6, 6, 7, 0⟩, cl := [⟨6, 6, 7, 0⟩, ⟨6, 7, 6, 0⟩, ⟨7, 6, 6, 0⟩], A := (-1263714468728997246682941314689219303531619650209228308245798453248), i := 0, f := 0, σ := ⟨6, 6, 7, 0⟩ }
theorem ok_o146 : feChk2 cert2 o146 = true := by decide +kernel

noncomputable def o147 : FE := { u := ⟨6, 6, 7, 1⟩, cl := [⟨6, 6, 7, 1⟩, ⟨6, 7, 6, 1⟩, ⟨7, 6, 6, 1⟩], A := (-1879027551974510348905587099702346971656057870671347009484278988800), i := 0, f := 0, σ := ⟨6, 6, 7, 1⟩ }
theorem ok_o147 : feChk2 cert2 o147 = true := by decide +kernel

noncomputable def o148 : FE := { u := ⟨6, 6, 7, 2⟩, cl := [⟨6, 6, 7, 2⟩, ⟨6, 7, 6, 2⟩, ⟨7, 6, 6, 2⟩], A := (-140067515395789340575686676467670589161508540201235626876561522688000), i := 0, f := 0, σ := ⟨6, 6, 7, 2⟩ }
theorem ok_o148 : feChk2 cert2 o148 = true := by decide +kernel

noncomputable def o149 : FE := { u := ⟨6, 6, 8, 0⟩, cl := [⟨6, 6, 8, 0⟩, ⟨6, 8, 6, 0⟩, ⟨8, 6, 6, 0⟩], A := (-6541319107286698629832800579520373518994972247025890923548508160000), i := 0, f := 0, σ := ⟨6, 6, 8, 0⟩ }
theorem ok_o149 : feChk2 cert2 o149 = true := by decide +kernel

noncomputable def o150 : FE := { u := ⟨6, 6, 8, 1⟩, cl := [⟨6, 6, 8, 1⟩, ⟨6, 8, 6, 1⟩, ⟨8, 6, 6, 1⟩], A := (-51178892311429162751084888862221636291916947877941241118358450995200), i := 0, f := 0, σ := ⟨6, 6, 8, 1⟩ }
theorem ok_o150 : feChk2 cert2 o150 = true := by decide +kernel

noncomputable def o151 : FE := { u := ⟨6, 6, 9, 0⟩, cl := [⟨6, 6, 9, 0⟩, ⟨6, 9, 6, 0⟩, ⟨9, 6, 6, 0⟩], A := (-118770941238470233646166435110098853006128540040144485695397193318400), i := 0, f := 0, σ := ⟨6, 6, 9, 0⟩ }
theorem ok_o151 : feChk2 cert2 o151 = true := by decide +kernel

noncomputable def E18 : List FE := [o144, o145, o146, o147, o148, o149, o150, o151]

theorem ok_E18 : E18.all (feChk2 cert2) = true := by
  simp only [E18, List.all_cons, List.all_nil, ok_o144, ok_o145, ok_o146, ok_o147, ok_o148, ok_o149, ok_o150, ok_o151, Bool.and_true]

end TripleSum.A22
