import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ExistsPrime
import P.EffectiveAbelianVarieties.ThetaCharacteristics.XMemRange
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SurjectiveIffValuation2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.RingAut
import P.EffectiveAbelianVarieties.ThetaCharacteristics.InlIdentity
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsRat

namespace ComplexTori.T

open Complex Matrix ThetaCharacteristics.K

abbrev Vright := V (Fin 2)

abbrev AlgebraicNumbersIsCMCondition := Matrix (Fin 2) (Fin 2) ℂ

def primrecSucc : Fin 6 → toLexInProof (Fin 2) 2 := ![(![1, 0], ![1, 0]), (![1, 0], ![1, 1]), (![0, 1], ![0, 1]),
  (![0, 1], ![1, 1]), (![1, 1], ![1, 0]), (![1, 1], ![0, 1])]

noncomputable def prodMemF (i : Fin 6) : Vright := mvPolynomialEqAeval (primrecSucc i)

noncomputable def sNeMass (Ω : AlgebraicNumbersIsCMCondition) (i : Fin 6) (a : Vright) : ℂ := intermediateFieldInProof Ω (a + prodMemF i) * intermediateFieldInProof Ω (a - prodMemF i)

end ComplexTori.T
