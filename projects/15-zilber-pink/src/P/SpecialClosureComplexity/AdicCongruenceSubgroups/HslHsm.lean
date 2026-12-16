import P.SpecialClosureComplexity.AdicRootDecompositions.ToFunTrace
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix
section hslInProof_5
variable {K : Type} [Field K] (v : Val K)
end hslInProof_5
section hslInProof_3
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] (v : Val K)
variable {c : ℕ} {b : ℝ}
end hslInProof_3
section hslInProof_4
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K] {T : Submodule K (MatrixMvPolynomialCondition n K)} (R : MemLineSpanInclData L T) (v : Val K)
end hslInProof_4
section hslInProof_2
variable {n n' : ℕ} {L : LieLattice n} {L' : LieLattice n'} {K : Type} [Field K] [CharZero K]
end hslInProof_2
section submonoidSubgroupSubalgebra
variable {n n' : ℕ} {L : LieLattice n} {L' : LieLattice n'} {K : Type} [Field K] [CharZero K] {T : Submodule K (MatrixMvPolynomialCondition n K)}
  (R : MemLineSpanInclData L T) (v : Val K)
end submonoidSubgroupSubalgebra
theorem hslHsm_2 [PureShimuraBounds.T.Sc] : PureShimura.AdicIndexBounds.T.ExpLieCondition := by
  intro n n'
  refine ⟨2 * n + 2, fun c hc => ⟨6, ?_⟩⟩
  intro L L' K _ _ T T' R R' v b e e' ψ hpd
  obtain ⟨⟨ok, amInProof⟩, ⟨hps, hslImpl, -⟩, ⟨hbe, hSubEqMvPolynomial, hπ, -, hgd, -⟩⟩ := hpd
  have hsl' := hslImpl
  obtain ⟨hT, -, -⟩ := hsl'
  have hHasFPowerSeriesAtIdentity := hps
  obtain ⟨hsmImpl, -, -, -, -⟩ := hHasFPowerSeriesAtIdentity
  have hsmImpl_2 := hsmImpl
  obtain ⟨he, -, hcomImpl, -, -⟩ := hsmImpl_2
  obtain ⟨hb, -⟩ := bBound_18 v ok
  have hb0Impl : (0 : ℝ) ≤ b := by linarith
  refine ⟨subgroupInProof_73 R v amInProof (by omega) hps hslImpl hSubEqMvPolynomial hgd,
    subgroupInProof_73 R v ok (by omega) ⟨hsmImpl, hsmImpl, he, rfl, fun a => ?_⟩ hslImpl hbe ?_, ?_⟩
  · exact (hcomImpl _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])).symm
  · intro j y s hs hy
    show subringInProof v (b * s) (e *ᵥ (R.π j *ᵥ y))
    rw [← mulVecSumMulVecAddEq R he hT j y]
    exact matrixInProof_25.inlIdentity (hπ j) hy hb0Impl hs
  · intro a ha hz
    exact subringInProof_258 v (subringInProof_252 R v ok hπ ha hz) (by nlinarith [pow_le_pow_right₀ hb (show 2 ≤ 6 by norm_num)])
end PureShimura.AdicIndexBounds
