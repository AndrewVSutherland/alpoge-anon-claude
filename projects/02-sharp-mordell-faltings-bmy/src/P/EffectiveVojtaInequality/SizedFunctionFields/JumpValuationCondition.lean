module
public import P.EffectiveVojtaInequality.UltrafilterFrames.Local
public import P.EffectiveVojtaInequality.SizeCalculusRules.LiftConditionHmonoHG
public import P.EffectiveVojtaInequality.SizedFunctionFields.FinrankFinrankPos
public import P.EffectiveVojtaInequality.SizedFunctionFields.HcardAeval
public import P.EffectiveVojtaInequality.SizedFunctionFields.AlgOfSizePowBound
public import P.EffectiveVojtaInequality.SizedFunctionFields.LiftHeightDualCondition

@[expose] public section

namespace Arithmetic.V.EffectiveLogDerivatives
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.EffectiveForm.HeightBounds Arithmetic.Variants.LogDerivativeLemmas.Field

theorem jumpValuationCondition (gate : CardConditionCondition_3) : CardConditionCondition_18 := by
  intro G G' hG hc
  have g₀ := hG.1
  have g₁ := g₀.jumpImpl
  have h₀ : ValuationCondition (jump (jump (jump G))) := g₁.jumpImpl.jumpImpl
  have la : ChainLiftValidData (jump (jump (jump G)))^[99 ^ 0] SizeCalculus.ModelCondition := fun _ h => liftConditionHmonoHG _ _ ⟨g₀, h⟩
  have lamBinEntropy : ChainLiftValidData (jump (jump (jump G)))^[99 ^ 0] ModelIdealCondition_2 := fun _ h => gate _ _ ⟨g₀, h⟩ hc
  have am := g₀.liftInProof_3 0 fun _ h => SizeCalculus.hGGPowLePowRight _ _ h
  have aevalMemSubmodule := g₁.effectiveFormJump fun _ h => SizeCalculus.leSelfPowNatAbs _ _ h ((am.next g₀).at g₁ 0)
  have am := ((am.next g₀).next g₁).next g₁.jumpImpl
  have aevalMemSubmodule := aevalMemSubmodule.next g₁.jumpImpl
  have cr := h₀.liftInProof_3 0 fun _ h => SizeCalculus.hGGHc _ _ h (am.at h₀ 0) (aevalMemSubmodule.at h₀ 0)
  have he := h₀.liftInProof_3 0 fun _ h => finrankFinrankPos_3 _ _ h
  have ta := h₀.liftInProof_3 0 fun _ h => hcardAeval _ _ h
  have evalIdentity_4 := h₀.liftInProof_3 0 fun _ h => liftCondition_2 _ _ h (la.at h₀ 0)
  have comapInProof_2 := h₀.liftInProof_3 1 fun _ h => liftCondition _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have de := h₀.liftInProof_3 0 fun _ h => liftCondition_10 _ _ h (la.at h₀ 0)
  have ge := h₀.liftInProof_3 0 fun _ h => liftCondition_3 _ _ h (la.at h₀ 0)
  have ex := h₀.liftInProof_3 0 fun _ h => liftCondition_8 _ _ h (la.at h₀ 0)
  have finsuppAntidiagIffDegree := h₀.liftInProof_3 1 fun _ h =>
    liftCondition_11 MvPolynomialPolynomialRootClsData.unfoldMvPolynomial MvPolynomialPolynomialRootClsData.unfoldHunit MvPolynomialPolynomialRootClsData.mvPolynomialAeval_6
      (liftCondition_12 MvPolynomialPolynomialRootClsData.leRflMatrix) _ _ h (la.at h₀ 1) (de.at h₀ 1) (ge.at h₀ 1) (ex.at h₀ 1)
  have ga := h₀.liftInProof_3 2 fun _ h => hGGBGt _ _ h (la.at h₀ 2) (finsuppAntidiagIffDegree.at h₀ 2) (lamBinEntropy.at h₀ 2)
  have toPArithmeticAction := h₀.liftInProof_3 0 fun _ h => liftCondition_5 _ _ h (la.at h₀ 0)
  have co := h₀.liftInProof_3 1 fun _ h =>
    liftCondition_7 (liftCondition_6 DerivationCharZeroTheory.mvPolynomialAeval DerivationCharZeroTheory.intermediateFieldAdjoin)
      (DerivationCharZeroTheory.placeMatrix (DerivationCharZeroTheory.dualLoc DerivationCharZeroTheory.mvPolynomialAeval DerivationCharZeroTheory.hunitNotLt
        DerivationCharZeroTheory.finiteDimensionalIffFg DerivationCharZeroTheory.injectiveAeval))
      DerivationCharZeroTheory.matrixElim_2 DerivationCharZeroTheory.intermediateFieldAdjoin _ _ h (la.at h₀ 1) (de.at h₀ 1) (toPArithmeticAction.at h₀ 1)
  have toAffinePoint := h₀.liftInProof_3 0 fun _ h => algOfSizePowBound _ _ h (la.at h₀ 0)
  exact ⟨(la.next h₀) _ hG.2, (cr.next h₀) _ hG.2, (he.next h₀) _ hG.2, (ta.next h₀) _ hG.2, (ga.next h₀) _ hG.2,
    (co.next h₀) _ hG.2, (toPArithmeticAction.next h₀) _ hG.2, (evalIdentity_4.next h₀) _ hG.2, (comapInProof_2.next h₀) _ hG.2, (toAffinePoint.next h₀) _ hG.2⟩

end Arithmetic.V.EffectiveLogDerivatives
