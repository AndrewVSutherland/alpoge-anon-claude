import P.ThetaNullHeights.SizedThetaPresentations.ComputableConst
import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.HGGIndepHspanHsize
import P.EffectiveVojtaInequality.FunctionFieldDerivations.GateEtale
import P.EffectiveVojtaInequality.SizeCalculusRules.HGGPowLePowRight
import P.EffectiveVojtaInequality.SizeCalculusRules.ArithmeticBoundedDegree
import P.ArithmeticVariants.EtaleCoordinateSystems.HGGHc
import P.EffectiveVojtaInequality.SizeCalculusRules.LinearIndependentIff
import P.EffectiveVojtaInequality.SizeCalculusRules.LiftCondition2
import P.EffectiveVojtaInequality.SizeCalculusRules.ElimHchain
import P.EffectiveVojtaInequality.SizeCalculusRules.HcardCardPosIff
import P.EffectiveVojtaInequality.SizeCalculusRules.HGGHspan2
import P.EffectiveVojtaInequality.SizeCalculusRules.PolynomialMvPolynomial
import P.EffectiveVojtaInequality.SizeCalculusRules.MvPolynomialAeval
import P.EffectiveVojtaInequality.SizeCalculusRules.HspanHsize
import P.EffectiveVojtaInequality.SizeCalculusRules.AevalOptionEquivLeft
import P.EffectiveVojtaInequality.SizeCalculusRules.HGGHcard
import P.EffectiveVojtaInequality.SizeCalculusRules.LiftCondition
import P.EffectiveVojtaInequality.SizeCalculusRules.Specialize
import P.EffectiveVojtaInequality.SizeCalculusRules.HmonoHG
import P.EffectiveVojtaInequality.SizeCalculusRules.HGGIndep
import P.EffectiveVojtaInequality.SizeCalculusRules.LeSelfPowNatAbs
import P.EffectiveVojtaInequality.SizeArithmetic.AevalIdentity
import P.EffectiveVojtaInequality.SizeCalculusRules.HGGLeAddRight
import P.EffectiveVojtaInequality.SizeCalculusRules.HGGHspan
import P.EffectiveFunctionFields.BirationalPresentations.CardUniv
import P.EffectiveFunctionFields.BirationalPresentations.LeadingCoeff
import P.EffectiveFunctionFields.BirationalPresentations.HGGErase
import P.EffectiveFunctionFields.BirationalPresentations.MinMinLeRight
import P.EffectiveFunctionFields.BirationalPresentations.MvPolynomialAeval
import P.EffectiveFunctionFields.BirationalPresentations.HGGHmaps
import P.EffectiveFunctionFields.BirationalPresentations.BoundedDegreeLeadingCoeff
import P.EffectiveFunctionFields.BirationalPresentations.StrongInductionEqEmptyOrNonempty

namespace Arithmetic.AckermannBounds.relationsInProof_4

open Arithmetic.V.EffectiveForm

theorem hGGIndep (G G' : ℕ → ℕ) (h : ClosedConditionDimCondition 3 G G') : SizeCalculus.ModelCondition G' :=
  countDependent SizeCalculus.hGGPowLePowRight SizeCalculus.leSelfPowNatAbs SizeCalculus.arithmeticBoundedDegree SizeCalculus.linearIndependentIff_2 SizeCalculus.liftCondition_26 SizeCalculus.liftCondition_25
    SizeCalculus.hmonoHG SizeCalculus.hGGHc SizeCalculus.hGGLeAddRight SizeCalculus.hGGIndep_2 SizeCalculus.hGGHspan SizeCalculus.aevalIdentityInjective SizeCalculus.elimHchain
    SizeCalculus.aevalOptionEquivLeft SizeCalculus.hGGHcard_2 SizeCalculus.polynomialMvPolynomial_13 SizeCalculus.hcardCardPosIff SizeCalculus.hspanHsize SizeCalculus.mvPolynomialAeval_7
    SizeCalculus.hGGHspan_2 SizeCalculus.liftCondition_35 G G' h

open Arithmetic.EffectiveAlgebra in
theorem hGGIndepHspanHsize : BallEtaleSizedIteratesData := EffectiveAlgebra.hGGIndepHspanHsize hGGIndep SizeCalculus.hspanHsize MatrixConditionSubmonoidSingleData.computableConst

open Arithmetic.CurveReduction.EffectiveFormImpl in
theorem dualInProof_10 {G : ℕ → ℕ} (h : ValuationCondition G) : ChainLiftValidData (jump (jump G)) ArithmeticConditionCondition_2 := by
  have de := h.liftInProof_3 0 fun _ k => minMinLeRight boundedDegreeLeadingCoeff _ _ k
  have no := h.liftInProof_3 0 fun _ k => mvPolynomialAeval_27 _ _ k
  have ringHomEqMatrix := h.liftInProof_3 0 fun _ k => hGGHmaps _ _ k
  have tr := h.liftInProof_3 1 fun _ k => hGGErase _ _ k (de.at h 1) (no.at h 1)
  have st := h.liftInProof_3 1 fun _ k => leadingCoeffInProof _ _ k (de.at h 1) (no.at h 1) (ringHomEqMatrix.at h 1)
  exact h.jumpImpl.effectiveFormJump fun _ k =>
    cardUniv_2 strongInductionEqEmptyOrNonempty _ _ k ((tr.next h).at h.jumpImpl 0) ((st.next h).at h.jumpImpl 0)

end Arithmetic.AckermannBounds.relationsInProof_4
