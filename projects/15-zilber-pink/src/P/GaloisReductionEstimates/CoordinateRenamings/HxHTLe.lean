module
public import P.GaloisReductionEstimates.LiftingModels.HuMove
public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound2
public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L}

theorem valueEqZero_806 (p : valuationSubringInProof L) {u x : h.W.M.F} (hu : QuantitativeCondition h u) (hx : QuantitativeCondition h x) :
    polynomialMvPolynomial_2 (h.surjectiveIffValuation p) u x = 0 := by
  have hu0 := hu.valueEqZero_6
  have hx0 := hx.valueEqZero_6
  have hiso := hu.topEqAlg (hxDistIdentity h) p hx
  have hb := ((h.surjectiveIffValuation p).matrixEqDist u x).2 ((h.surjectiveIffValuation p).isUnitIffEval x) ((h.surjectiveIffValuation p).integralIdentityIdentity x x).2.1
  rw [(h.surjectiveIffValuation p).distIdentity_5, xIdentity_3 hu0, xIdentity_3 hx0, dist_comm, hiso, RadialMetricAction.integrableOnEqIoi] at hb
  have hnn := valueNonneg_28 (h.surjectiveIffValuation p) hu0 hx0
  unfold polynomialMvPolynomial_2 at hnn ⊢
  linarith

theorem hxHTLe (p : valuationSubringInProof L) {x x' T T' Λ : h.W.M.F} (hx : QuantitativeCondition h x) (hx' : QuantitativeCondition h x')
    (hT : QuantitativeCondition h T) (hT' : QuantitativeCondition h T') (ihInProof_2 : L2Filtration.IsOpposite T T') (he : x ⊞₂ T = x' ⊞₂ T)
    (hkx : L2Filtration.PairingsCancelOnSteps T T' x') (hTInProof : L2Filtration.PairingsCancelOnSteps T T' Λ) (hΛ : Λ.firstMoment = 0) :
    (h.surjectiveIffValuation p).b Λ ((h.surjectiveIffValuation p).isUnitIffEval x) ≤ (h.surjectiveIffValuation p).b Λ ((h.surjectiveIffValuation p).isUnitIffEval x') := by
  have hx0 := hx.valueEqZero_6
  have hMulNeZeroDistinct := hx'.valueEqZero_6
  have hT0Impl := hT.valueEqZero_6
  have hValueNeZero_25 := hT'.valueEqZero_6
  have hd := valueEqZero_806 p hT hx
  have h1 := matrixBound_12 (h.surjectiveIffValuation p) hΛ hx0 hT0Impl
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero, he] at h1
  have hk : L2Filtration.PairingsCancelOnSteps T T' (x' ⊞₂ T) := ihInProof_2.stepInProof hkx ihInProof_2.constSmul
  have hip : conePairing (x' ⊞₂ T) T' + conePairing (x' ⊞₂ T) T = 0 := by
    have := (ihInProof_2.sEqStep (x' ⊞₂ T)).1 hk
    linarith
  have hm : (x' ⊞₂ T).firstMoment = 0 := by rw [L2Filtration.addIdentity, hMulNeZeroDistinct, hT0Impl, add_zero]
  have hsum : T' ⊞₂ T = 0 := ihInProof_2.symm
  have h2 := matrixBound_7 (h.surjectiveIffValuation p) hm hValueNeZero_25 hT0Impl hΛ hsum (hT'.distIdentity_36 (hxDistIdentity h) p hT) hip
  rw [ihInProof_2.xIdentity_4 hkx] at h2
  have hSubmoduleMatrixIdentity_9 := (ihInProof_2.sEqStep Λ).1 hTInProof
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
