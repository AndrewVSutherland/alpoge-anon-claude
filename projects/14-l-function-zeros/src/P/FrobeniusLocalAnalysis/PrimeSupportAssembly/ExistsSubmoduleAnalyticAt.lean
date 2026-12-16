module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.RangeLeSubalgebra

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.NEqNumLeTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existsSubmoduleAnalyticAt :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
      (∀ (p : R.supp) (b : Fin subalgebraInProof.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).intermediateFieldAlgebraicClosure + 1), ∑ k ∈ Finset.univ.filter (fun k => R.subalgebraInProof_18 k = b),
          R.S k ((R.L' p).frameInProof ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ (subalgebraInProof.mvPolynomialInProof_5 : ℝ) / 2) ∧
      (∀ (p : R.supp), (p.1.1.P : ℕ) = R.q₀ → ∀ (b : Fin subalgebraInProof.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).intermediateFieldAlgebraicClosure + 1), ∑ k ∈ Finset.univ.filter (fun k => R.subalgebraInProof_18 k = b),
          R.S k ((R.L' p).frameInProof ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ subalgebraInProof.sc.n) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun gamPrimitiveElementConstant_8 _ gam_2 primitiveElementConstantImpl c B => ⟨Real.exp (12 + 4 * ((|a| + 12) * cH + 10 * (|a| + 8))), ?_⟩⟩
  intro subalgebraInProof R hx
  exact ⟨fun p b τ u => IccCardCondition.rangeLeSubalgebra R hx p b τ u,
    fun p hp b τ u => IccCardCondition.rangeLeSubalgebra_2 R hx p hp b τ u⟩

end ArtinLSeries.NEqNumLeTheory
