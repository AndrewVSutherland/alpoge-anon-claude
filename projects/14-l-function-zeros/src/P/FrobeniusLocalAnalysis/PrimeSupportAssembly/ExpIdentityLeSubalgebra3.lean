module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.Vright
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraBound8
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraBound
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.InlGt

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IsGaloisScTheory

theorem expIdentityLeSubalgebra_4 (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'), R.HaveISubalgebraCondition X Xb →
    ∃ y : subalgebraInProof.w.W.M.F, subalgebraInProof.w.IsRat y R.Z subalgebraInProof.D ∧
      dist y (subalgebraInProof_102 R X) ≤ 2 * subalgebraInProof.x ^ (-12 : ℝ) * Real.sqrt (subalgebraInProof.x * subalgebraInProof.I) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := ScMulDivCancelRightTheory.subalgebraBound_15 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := ScMulDivCancelRightTheory.subalgebraBound_12 (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun gamPrimitiveElementConstant_8 hc gam_2 primitiveElementConstantImpl c B => ?_⟩
  obtain ⟨x₁, k₁⟩ := h₁ gamPrimitiveElementConstant_8 (le_trans (le_max_left _ _) hc) gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₂, k₂⟩ := h₂ gamPrimitiveElementConstant_8 (le_trans (le_max_right _ _) hc) gam_2 primitiveElementConstantImpl c B
  refine ⟨max x₁ x₂, fun subalgebraInProof R hx X Xb hJU => ?_⟩
  haveI := subalgebraInProof.neZeroInProof
  have hU : IsUniformLocal fun o (ν : Fin subalgebraInProof.N) => X (.inl ν) o :=
    ScMulDivCancelRightTheory.inlGt_11 (fun o => ((fun k => X k o), fun b => Xb b o)) hJU
  obtain ⟨y, hy, hdy⟩ := subalgebraInProof.hNeZeroGt (fun ν => X (.inl ν)) hU
  obtain ⟨hZImpl, hnum⟩ := k₂ subalgebraInProof R (le_trans (le_max_right _ _) hx)
  have valuationAlgebraMap_5 := k₁ subalgebraInProof R (le_trans (le_max_left _ _) hx) (fun ν => X (.inl ν)) hU
  refine ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hZImpl, hy.ht⟩, ?_⟩
  have prodMulDistribHprod : dist (subalgebraInProof.w.spanUniv_8 subalgebraInProof.J fun ν => X (.inl ν)) (subalgebraInProof_102 R X) ≤
      subalgebraInProof.N * (R.sc'.e * R.sc'.T ^ 2) := by
    calc dist (subalgebraInProof.w.spanUniv_8 subalgebraInProof.J fun ν => X (.inl ν)) (subalgebraInProof_102 R X)
        ≤ ∑ ν : Fin subalgebraInProof.N, dist (subalgebraInProof.w.pderivIdentity (subalgebraInProof.J ν) (X (.inl ν)))
            (R.ℛ.fractionRingAlgebraMap (logInProof_24 subalgebraInProof.a₀ (R.S (.inl ν))) subalgebraInProof.q (X (.inl ν))) :=
          ScMulDivCancelRightTheory.distBound_28 _ _ _
      _ ≤ ∑ realInProof_124 : Fin subalgebraInProof.N, R.sc'.e * R.sc'.T ^ 2 := Finset.sum_le_sum fun ν _ => valuationAlgebraMap_5 ν
      _ = subalgebraInProof.N * (R.sc'.e * R.sc'.T ^ 2) := by simp
  have hcard : Real.sqrt (Fintype.card (Fin subalgebraInProof.N)) = Real.sqrt subalgebraInProof.N := by simp
  calc dist y (subalgebraInProof_102 R X)
      ≤ dist y (subalgebraInProof.w.spanUniv_8 subalgebraInProof.J fun ν => X (.inl ν)) + dist (subalgebraInProof.w.spanUniv_8 subalgebraInProof.J fun ν => X (.inl ν)) (subalgebraInProof_102 R X) :=
        dist_triangle _ _ _
    _ ≤ subalgebraInProof.x ^ (-A) * Real.sqrt subalgebraInProof.N + subalgebraInProof.N * (R.sc'.e * R.sc'.T ^ 2) :=
        add_le_add (by rw [← hcard]; exact hdy) prodMulDistribHprod
    _ ≤ 2 * subalgebraInProof.x ^ (-12 : ℝ) * Real.sqrt (subalgebraInProof.x * subalgebraInProof.I) := hnum

end IsGaloisScTheory

end ArtinLSeries
