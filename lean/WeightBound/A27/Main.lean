import WeightBound.A27.Static
import WeightBound.A27.Orb0
import WeightBound.A27.Orb1
import WeightBound.A27.Orb2
import WeightBound.A27.Orb3
import WeightBound.A27.Orb4
import WeightBound.A27.Orb5
import WeightBound.A27.Orb6
import WeightBound.A27.Orb7
import WeightBound.A27.Orb8
import WeightBound.A27.Orb9
import WeightBound.A27.Orb10
import WeightBound.A27.Orb11
import WeightBound.A27.Orb12
import WeightBound.A27.Orb13
import WeightBound.A27.Orb14
import WeightBound.A27.Orb15
import WeightBound.A27.Orb16
import WeightBound.A27.Orb17
import WeightBound.A27.Orb18
import WeightBound.A27.Orb19
import WeightBound.A27.Orb20
import WeightBound.A27.Orb21
import WeightBound.A27.Orb22
import WeightBound.A27.Orb23
import WeightBound.A27.Orb24
import WeightBound.A27.Orb25
import WeightBound.A27.Orb26
import WeightBound.A27.Orb27
import WeightBound.A27.Orb28
import WeightBound.A27.Orb29
import WeightBound.A27.Orb30
import WeightBound.A27.Orb31
import WeightBound.A27.Orb32
import WeightBound.A27.Orb33
import WeightBound.A27.Orb34
import WeightBound.A27.Orb35
import WeightBound.A27.Orb36
import WeightBound.A27.Orb37
import WeightBound.A27.Orb38
import WeightBound.A27.Orb39
import WeightBound.A27.Orb40
import WeightBound.A27.Orb41
/-! The certificate closes: no code of size 10349 (A27). -/
namespace TripleSum.A27
open TripleSum

noncomputable def E : List FE := E0 ++ E1 ++ E2 ++ E3 ++ E4 ++ E5 ++ E6 ++ E7 ++ E8 ++ E9 ++ E10 ++ E11 ++ E12 ++ E13 ++ E14 ++ E15 ++ E16 ++ E17 ++ E18 ++ E19 ++ E20 ++ E21 ++ E22 ++ E23 ++ E24 ++ E25 ++ E26 ++ E27 ++ E28 ++ E29 ++ E30 ++ E31 ++ E32 ++ E33 ++ E34 ++ E35 ++ E36 ++ E37 ++ E38 ++ E39 ++ E40 ++ E41

theorem ok_E : E.all (feChk cert) = true := by
  simp only [E, List.all_append, ok_E0, ok_E1, ok_E2, ok_E3, ok_E4, ok_E5, ok_E6, ok_E7, ok_E8, ok_E9, ok_E10, ok_E11, ok_E12, ok_E13, ok_E14, ok_E15, ok_E16, ok_E17, ok_E18, ok_E19, ok_E20, ok_E21, ok_E22, ok_E23, ok_E24, ok_E25, ok_E26, ok_E27, ok_E28, ok_E29, ok_E30, ok_E31, ok_E32, ok_E33, ok_E34, ok_E35, ok_E36, ok_E37, ok_E38, ok_E39, ok_E40, ok_E41, Bool.and_true]

theorem ok_orbs : orbsOK E = true := by decide +kernel

theorem ok_cl : clChk 27 12 4 (E.map FE.u) = true := by decide +kernel

theorem ok_fin : finChk cert E [4,5,6,7,8,9,10,11,12] = true := by decide +kernel

theorem no_code {χ : Word → Bool} (hC : IsCode 27 12 4 χ) (hT : card 27 χ = 10349) : False :=
  cert_contra cert E [4,5,6,7,8,9,10,11,12] static_ok ok_E ok_orbs ok_cl ok_fin hC hT

end TripleSum.A27
