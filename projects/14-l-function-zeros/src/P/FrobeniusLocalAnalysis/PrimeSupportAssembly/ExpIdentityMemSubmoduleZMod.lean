module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ExpIdentityMemSubmoduleZMod2
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ExpIdentityBound

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem SubalgebraGamPrimitiveElementData.expIdentityMemSubmoduleZMod (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ v : R.supp → Fin subalgebraInProof.I → LocalResolutionData.PrimesResLargeErrData L, (∀ p b, (R.L' p).SubringLocalResolutionDataCondition subalgebraInProof.mvPolynomialInProof_5 (subalgebraInProof.bMembership p.1) (v p b)) →
    ∀ (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'), R.HaveISubalgebraCondition X Xb →
      (∀ p ∈ R.logLeFinrank,
        (R.valuationSubringSubalgebra p.1).b (R.submoduleZMod_17 X ⊞₂ R.subalgebraInProof_13 X Xb) ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 (v p) X Xb)) ≤
            ∑ b, ((R.L' p).A : ℝ) * rangeIoi_6 subalgebraInProof.mvPolynomialInProof_5 ((R.L' p).coneAckMembershipNe (v p b)) + subalgebraInProof.bMembership p.1 * R.cardSubalgebra +
              (subalgebraInProof.I + 1) * subalgebraInProof.bMembership p.1 * subalgebraInProof.x ^ (-8 : ℝ) ∧
          subalgebraInProof.bMembership p.1 * R.cardSubalgebra - (subalgebraInProof.I + 1) * subalgebraInProof.bMembership p.1 * subalgebraInProof.x ^ (-8 : ℝ) ≤
            (R.valuationSubringSubalgebra p.1).b (R.subalgebraInProof_13 X Xb) ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 (v p) X Xb))) ∧
      ∀ p ∈ R.suppInProof_2, subalgebraInProof.spanInsert_2 * R.cardSubalgebra - subalgebraInProof.spanInsert_2 * subalgebraInProof.x ^ (-8 : ℝ) ≤
        (R.valuationSubringSubalgebra p.1).b (R.subalgebraInProof_13 X Xb) ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := SuppRpowNonnegTheory.expIdentityMemSubmoduleZMod_2 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := SuppRpowNonnegTheory.expIdentityBound_4 hH β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun gamPrimitiveElementConstant_8 hc gam_2 primitiveElementConstantImpl c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ gamPrimitiveElementConstant_8 (le_trans (le_max_left _ _) hc) gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₂, hx₂⟩ := h₂ gamPrimitiveElementConstant_8 (le_trans (le_max_right _ _) hc) gam_2 primitiveElementConstantImpl c B
  refine ⟨max x₁ x₂, fun subalgebraInProof R hx v hvImpl X Xb hU => ⟨?_, ?_⟩⟩
  · exact hx₁ subalgebraInProof R (le_trans (le_max_left _ _) hx) v hvImpl X Xb hU
  · exact hx₂ subalgebraInProof R (le_trans (le_max_right _ _) hx) v hvImpl X Xb hU

end ArtinLSeries
