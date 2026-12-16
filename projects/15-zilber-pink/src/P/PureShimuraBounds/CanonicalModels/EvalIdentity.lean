import P.InvariantKernelsAndNorms.TraceFormEmbeddings.OfRealHasDerivAt

set_option autoImplicit false
namespace PureShimuraBounds.CanonicalModels.DerivationMvPowerSeriesCondition
open PureShimura PureShimura.Dt Matrix PureShimura.L PureShimura.FixedLocusForms.MatrixPosDefCondition
variable {H D : Dt} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
theorem evalIdentity_40 (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (x : MatrixMvPolynomialCondition H.n ℝ) : ad D.L ℝ (matrixInProof_4 φ *ᵥ x) * matrixInProof_4 φ = matrixInProof_4 φ * ad H.L ℝ x := by
  induction (yMemSubmodule : x ∈ _) using Submodule.span_induction with
  | mem x b =>
    obtain ⟨x, -, rfl⟩ := b
    rw [matrixIdentity_8, matrixIdentity_12, matrixIdentity_12, ← mulIdentity_4, ← a, mulIdentity_4]
  | zero => simp [valueEqZero]
  | add x z _ _ a b => rw [mulVec_add, addIdentity_2, addIdentity_2, addIdentity_74 a b]
  | smul c x _ a => rw [mulVec_smul, matrixMapSmulEq, matrixMapSmulEq, mulIdentity_90 c a]
end PureShimuraBounds.CanonicalModels.DerivationMvPowerSeriesCondition
