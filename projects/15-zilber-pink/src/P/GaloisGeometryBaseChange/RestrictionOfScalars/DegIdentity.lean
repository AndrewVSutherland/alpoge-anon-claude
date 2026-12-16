module
public import P.GaloisReductionEstimates.LiftingModels.Height
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.NumberFieldIsGaloisCondition
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.DegIdentity2
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.ToFInertiaDeg
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.AppEqLogIdeal

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

theorem degIdentity_7 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : ArithmeticGaussianGeometry) (deg : ArakelovDegree A)
    (bGt : deg.NumberFieldAlgebraMapCondition 2000) (exact : PreservesStepJoinsAtPrimes A) (frob : IsFrobeniusRankInvariant A) (input : NumberFieldIsGaloisCondition_4) :
    ∃ h : SubmoduleMaskElimMaskData L, h.A = A ∧ HEq h.deg deg := by
  classical
  obtain ⟨E, hA, hdegImpl⟩ := Ext.degIdentity_4 L A deg bGt exact frob input
  refine ⟨{ toExt := E
            detEqFromCols := E.pairCondition
            res := E.pairConditionRes
            finrankBoundEqPolynomialIdentity := ?_
            aevalEqValuationSubring := fun p => (E.haveIIsPrime p).a
            actIdentity_2 := ?_
            appEqLogIdeal := ?_
            hGrpOverIdentity_6 := ?_
            matrixIdentity_85 := fun P s hs {_ _} _ _ t S => E.sumBound_53 P s hs t S }, hA, hdegImpl⟩
  · intro p κ _ _ S
    exact E.letIInProof_10 p.1.ι _ _ S
  · intro p g κ _ S
    exact E.appEqLogIdeal_2 p (E.haveIIsPrime p).logIdeal_4 (E.haveIIsPrime p).ε (E.haveIIsPrime p).hε (E.haveIIsPrime p).hSubMemPow (E.haveIIsPrime p).hε0
      (E.haveIIsPrime p).hu (E.haveIIsPrime p).hu' (E.haveIIsPrime p).hcard (E.haveIIsPrime p).a (E.haveIIsPrime p).ha g S
  · intro p g κ κ' _ _ t S hS
    exact ClosedBasisPrimesIsoData.appEqLogIdeal (E.haveIIsPrime p).logIdeal_4 (E.A.localAct p.1.P) (E.haveIIsPrime p).a (E.haveIIsPrime p).ha g t S hS
  · intro p U hU U' hU'
    exact E.logIdealIdentity_3 p (E.haveIIsPrime p).logIdeal_4 (E.haveIIsPrime p).ε (E.haveIIsPrime p).hε (E.haveIIsPrime p).hSubMemPow (E.haveIIsPrime p).hε0
      (E.haveIIsPrime p).hu (E.haveIIsPrime p).hu' (E.haveIIsPrime p).hcard U U' hU hU'

end ZeroFreeHalfPlane.Field
