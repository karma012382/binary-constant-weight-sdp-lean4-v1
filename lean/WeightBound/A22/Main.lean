import WeightBound.A22.Static
import WeightBound.A22.Orb0
import WeightBound.A22.Orb1
import WeightBound.A22.Orb2
import WeightBound.A22.Orb3
import WeightBound.A22.Orb4
import WeightBound.A22.Orb5
import WeightBound.A22.Orb6
import WeightBound.A22.Orb7
import WeightBound.A22.Orb8
import WeightBound.A22.Orb9
import WeightBound.A22.Orb10
import WeightBound.A22.Orb11
import WeightBound.A22.Orb12
import WeightBound.A22.Orb13
import WeightBound.A22.Orb14
import WeightBound.A22.Orb15
import WeightBound.A22.Orb16
import WeightBound.A22.Orb17
import WeightBound.A22.Orb18
import WeightBound.A22.Orb19
import WeightBound.A22.Orb20
/-! The certificate closes: no code of size 3669 (A22). -/
namespace TripleSum.A22
open TripleSum

noncomputable def E : List FE := E0 ++ E1 ++ E2 ++ E3 ++ E4 ++ E5 ++ E6 ++ E7 ++ E8 ++ E9 ++ E10 ++ E11 ++ E12 ++ E13 ++ E14 ++ E15 ++ E16 ++ E17 ++ E18 ++ E19 ++ E20

theorem ok_E : E.all (feChk2 cert2) = true := by
  simp only [E, List.all_append, ok_E0, ok_E1, ok_E2, ok_E3, ok_E4, ok_E5, ok_E6, ok_E7, ok_E8, ok_E9, ok_E10, ok_E11, ok_E12, ok_E13, ok_E14, ok_E15, ok_E16, ok_E17, ok_E18, ok_E19, ok_E20, Bool.and_true]

theorem ok_orbs : orbsOK E = true := by decide +kernel

theorem ok_cl : clChk 22 9 3 (E.map FE.u) = true := by decide +kernel

theorem ok_fin : finChk cert E [3,4,5,6,7,8,9] = true := by decide +kernel

theorem no_code {χ : Word → Bool} (hC : IsCode 22 9 3 χ) (hT : card 22 χ = 3669) : False :=
  cert2_contra cert2 E [3,4,5,6,7,8,9] static_ok2 ok_E ok_orbs ok_cl ok_fin hC hT

end TripleSum.A22
