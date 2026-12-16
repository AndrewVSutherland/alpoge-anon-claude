module

public import P.RationalPointApproximation.PlaceApproximation.IndepCondition
public import P.RationalPointApproximation.PlaceApproximation.MvPolynomialDistNonneg
public import P.RationalPointApproximation.PlaceApproximation.ZModIdentity

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {p : valuationSubringInProof L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace IndepCondition

theorem drop (U : IndepCondition h p ℓ A ρ o) {γ : ℝ}
    (hγ : 2 * (U.r' + 1) * √(U.e + 2 * U.κ) + U.κ + U.r' * √(2 * (U.e + U.κ)) +
      A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ SingleLieSubalgebraCases h.toExt ℓ o → ∀ z w : h.W.M.F, MatrixDerivationCondition h.toExt ρ z →
      MatrixDerivationCondition h.toExt ρ w → OrderDualCondition h.toExt {u} {z, w} →
        |U.s.toExtInProof_2.b z (U.s.toExtInProof_2.isUnitIffEval (A • (u ⊞₂ w))) - U.s.toExtInProof_2.b z (U.s.toExtInProof_2.isUnitIffEval (A • w))| ≤ A * γ := by
  intro y u hyuImpl z w hz hw hap
  obtain ⟨i, u₁, z₁, w₁, J, hJImpl, hzJ, hwJ, hu₁, hz₁, hw₁, hnz, hLe_49, hdu, hnuImpl, heq⟩ :=
    DistTriangleDistCommTheory.zModIdentity_3 U hyuImpl hz hw hap
  obtain ⟨z₂, hGamIdentity_11, hDistBoundToExt_16, hDistBoundToExt_11, hDistStrictBound⟩ := distBound_29 h.toExt hz₁ hzJ U.hValuePos_15
  obtain ⟨w₂, hDistBoundToExt_17, hDistBoundToExt_10, hDistBoundToExt_15, hDistBound_9⟩ := distBound_29 h.toExt hw₁ hwJ U.hValuePos_15
  have hρ : 0 ≤ ρ := (RadialMetricAction.valueNonneg _).trans hnz
  have hθ : 0 ≤ U.θ := U.hValuePos_15.le
  have hA : (1 : ℝ) ≤ A := by exact_mod_cast U.rBound_4
  have hAle := U.powBoundInProof_5
  have hmono : ρ + U.θ ≤ A * (ρ + U.θ) := le_mul_of_one_le_left (by linarith) hA
  have hAddEqBy_91 : radius z₂ ≤ ρ + U.θ := by
    have := dist_triangle z₂ z₁ 0
    rw [dist_comm] at hDistStrictBound
    change dist z₁ 0 ≤ ρ at hnz
    change dist z₂ 0 ≤ ρ + U.θ
    linarith
  have hAddEqBy_124 : radius w₂ ≤ ρ + U.θ := by
    have := dist_triangle w₂ w₁ 0
    rw [dist_comm] at hDistBound_9
    change dist w₁ 0 ≤ ρ at hLe_49
    change dist w₂ 0 ≤ ρ + U.θ
    linarith
  have hToExtIdentity_8 : z₂ ∈ artinLSeries_12 h.toExt U.r' := ⟨hGamIdentity_11, hDistBoundToExt_16, by linarith, J, hJImpl, hDistBoundToExt_11⟩
  have hToExtEqBy_7 : A • w₂ ∈ artinLSeries_12 h.toExt U.r' := by
    obtain ⟨a, ha⟩ := hDistBoundToExt_10
    refine ⟨MetricSpaceStepConditionConcaveOn.unfoldMulIdentity hDistBoundToExt_17 A, ⟨A * a, ha.smul A⟩, ?_, J, hJImpl, DistTriangleDistCommTheory.toExtInProof_8 A hDistBoundToExt_15⟩
    rw [RadialMetricAction.valuationIdentity_3]
    exact (mul_le_mul_of_nonneg_left hAddEqBy_124 A.2).trans hAle
  have minimalPeriodInProof : CardFilterCondition ((inlInProof_7 h.toExt).φ (U.hMap_8 i).2) := by
    obtain ⟨hLocGt, -⟩ := U.polynomialMvPolynomial_10
    have h0 : CardFilterCondition (A • (inlInProof_7 h.toExt).φ (U.hMap_8 i).2) := (hLocGt _ (U.mem i).2.1).1
    unfold CardFilterCondition at h0 ⊢
    rw [L2Filtration.mulIdentity_2] at h0
    exact (mul_eq_zero.1 h0).resolve_left (ne_of_gt (show (0 : ℝ) < A by linarith))
  have key := DistTriangleDistCommTheory.mvPolynomialDistNonneg (PairCondition.subInProof_54 (h.detEqFromCols p)) U.s.elimMemRange U.intermediateFieldAlgebraicNumbers U.polynomialMvPolynomial_10 U.adm
    (U.mem i).2.1 minimalPeriodInProof hu₁ hz₁ hw₁ hToExtIdentity_8 hDistBoundToExt_17 hToExtEqBy_7 hdu hDistStrictBound hDistBound_9 hnuImpl hnz hLe_49 U.addLeLog U.hValueNonneg_3
  rw [heq]
  have fIdentity : A * U.θ * (6 * ρ + 4 * U.θ) ≤ A * U.θ * (10 * ρ + 5 * U.θ) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg A.2 hθ)
  linarith

end IndepCondition

end ArtinLSeries.PlaceApproximation
