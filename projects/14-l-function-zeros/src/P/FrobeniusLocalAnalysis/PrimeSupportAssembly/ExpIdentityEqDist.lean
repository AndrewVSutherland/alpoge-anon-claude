module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ExpIdentityLeSubalgebra2
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IPosFlatTheory.SInfEmptyIPosTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem expIdentityEqDist :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ p ∈ R.suppInProof_2, ∀ (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'), R.HaveISubalgebraCondition X Xb →
      (R.valuationSubringSubalgebra p.1).integralIdentity ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)) = 0 ∧
        dist ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)) L2Point.o ≤ subalgebraInProof.a₀ * Real.sqrt subalgebraInProof.I * subalgebraInProof.x ^ 4 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := ArtinLSeries.N'EqMemSuppTheory.expIdentityLeSubalgebra_3 (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun gamPrimitiveElementConstant_8 hOneBound_41 gam_2 primitiveElementConstantImpl c B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hc₀ gamPrimitiveElementConstant_8 hOneBound_41 gam_2 primitiveElementConstantImpl c B
  refine ⟨x₀, fun subalgebraInProof R hx p _ X Xb hJU => ⟨?_, ?_⟩⟩
  · exact ((R.valuationSubringSubalgebra p.1).surjectiveIffValuation.integralIdentityIdentity (R.subalgebraInProof_21 X Xb) (R.subalgebraInProof_21 X Xb)).2.1
  · calc dist ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)) L2Point.o
          = dist ((R.valuationSubringSubalgebra p.1).surjectiveIffValuation.isUnitIffEval (R.subalgebraInProof_21 X Xb)) ((R.valuationSubringSubalgebra p.1).surjectiveIffValuation.isUnitIffEval 0) :=
            congrArg (dist ((R.valuationSubringSubalgebra p.1).surjectiveIffValuation.isUnitIffEval (R.subalgebraInProof_21 X Xb))) (R.valuationSubringSubalgebra p.1).surjectiveIffValuation.integralIdentityEq.symm
      _ ≤ dist (R.subalgebraInProof_21 X Xb) 0 :=
          ((R.valuationSubringSubalgebra p.1).surjectiveIffValuation.integralIdentityIdentity _ _).1.trans
            (L2Filtration.distBound_2 (R.valuationSubringSubalgebra p.1).surjectiveIffValuation.totalRank_eq_one _ _)
      _ = radius (R.subalgebraInProof_21 X Xb) := rfl
      _ ≤ subalgebraInProof.a₀ * Real.sqrt subalgebraInProof.I * subalgebraInProof.x ^ 4 := hx₀ subalgebraInProof R hx X Xb hJU

end ArtinLSeries.IPosFlatTheory.SInfEmptyIPosTheory
