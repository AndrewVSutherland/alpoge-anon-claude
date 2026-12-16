module
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.CastCharZeroIntegerData
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.PowEqRange

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.DivAddModMLeNTheory.ToNNRealOneDivEqOfLtTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : LocalResolutionData L}

theorem logIdentity_52 (x : (L ≃ₐ[ℚ] L) × ℕ) : E.logInProof_8 (E.logInProof_8 x) = E.logInProof_8 x := by
  have hm : 0 < E.m₁ := E.hOneBound_2
  have hq : (E.intermediateFieldAlgebraicClosure - 1 - (E.logInProof_8 x).2) / E.m₁ = 0 := by
    show (E.intermediateFieldAlgebraicClosure - 1 - (x.2 + (E.intermediateFieldAlgebraicClosure - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ = 0
    rw [← Nat.sub_sub]
    generalize E.intermediateFieldAlgebraicClosure - 1 - x.2 = a
    apply Nat.div_eq_of_lt
    have h1 := Nat.div_add_mod a E.m₁
    have h2 := Nat.mod_lt a hm
    rw [mul_comm] at h1
    generalize a / E.m₁ * E.m₁ = t at h1 ⊢
    omega
  rw [show E.logInProof_8 (E.logInProof_8 x) = (E.frameInProof⁻¹ ^ ((E.intermediateFieldAlgebraicClosure - 1 - (E.logInProof_8 x).2) / E.m₁) * (E.logInProof_8 x).1,
    (E.logInProof_8 x).2 + (E.intermediateFieldAlgebraicClosure - 1 - (E.logInProof_8 x).2) / E.m₁ * E.m₁) from rfl, hq]
  simp

theorem oneBound_146 (F : E.NeZeroSubmoduleExpIdentityMLeNData) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.toNNRealInProof_13 F.σ F.r F.V τ j k ≤ 1 := by
  unfold LocalResolutionData.toNNRealInProof_13
  split_ifs
  · have h1 : F.σ k / (E.A : ℝ) ≤ 1 := div_le_one_of_le₀ (F.hMulBound k) E.A.coe_nonneg
    exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
  · exact zero_le_one

theorem localResolutionDataIdealInclusionLe_2 (F : E.NeZeroSubmoduleExpIdentityMLeNData) : ∀ τ k μ, F.y τ k μ ≤ F.s τ k μ := by
  intro τ k μ
  simp only [NeZeroSubmoduleExpIdentityMLeNData.y, NeZeroSubmoduleExpIdentityMLeNData.s, LocalResolutionData.idealInclusion, Pi.add_apply]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso
    omega
  · exact zero_le
  · exact le_rfl

theorem localResolutionDataIdealInclusionLe (F : E.NeZeroSubmoduleExpIdentityMLeNData) : ∀ τ k μ, F.polynomialMvPolynomial τ k μ ≤ F.s τ k μ := by
  intro τ k μ
  simp only [NeZeroSubmoduleExpIdentityMLeNData.polynomialMvPolynomial, NeZeroSubmoduleExpIdentityMLeNData.s, LocalResolutionData.coneAckMembershipNe, LocalResolutionData.idealInclusion]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hc : (τ, j) = F.V ∧ k < F.r
  · have hMulNonneg := hc.2
    have hV : artinLSeriesLocalResolutionData F.V.1 F.V.2 F.r τ j = F.r := by
      unfold artinLSeriesLocalResolutionData
      rw [if_pos ⟨congrArg Prod.fst hc.1, congrArg Prod.snd hc.1⟩]
    have h1 := oneBound_146 F τ j k
    split_ifs with hk
    · calc E.toNNRealInProof_13 F.σ F.r F.V τ j k * (E.framePre_2 j).indicator 1 μ
          ≤ 1 * (E.framePre_2 j).indicator 1 μ := mul_le_mul_of_nonneg_right h1 (zero_le)
        _ = _ := one_mul _
    · exfalso
      apply hk
      simp only [Pi.add_apply, hV]
      omega
  · have h0 : E.toNNRealInProof_13 F.σ F.r F.V τ j k = 0 := by
      unfold LocalResolutionData.toNNRealInProof_13
      rw [if_neg hc]
    rw [h0, zero_mul]
    exact zero_le

theorem residueIdentityEqPow (F : E.NeZeroSubmoduleExpIdentityMLeNData) : F.residueIdentity = F.polynomialMvPolynomial + F.c := by
  funext τ k μ
  simp only [NeZeroSubmoduleExpIdentityMLeNData.residueIdentity, NeZeroSubmoduleExpIdentityMLeNData.polynomialMvPolynomial, NeZeroSubmoduleExpIdentityMLeNData.c, LocalResolutionData.coneAckMembershipNe, Pi.add_apply,
    ← Finset.sum_add_distrib, ← add_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  by_cases h : (τ, j) = F.V
  · have hj' := Finset.mem_range.mp hj
    have hV : E.logInProof_8 (τ, j) = (τ, j) := by
      rw [h]
      exact logIdentity_52 (F.τ, F.i)
    rw [if_pos h, add_zero, AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.logIdentity_31]
    simp only [LocalResolutionData.toNNRealInProof_13]
    by_cases hk : k < F.r
    · rw [if_pos ⟨hj', hV, hk⟩, if_pos ⟨h, hk⟩]
    · rw [if_neg (fun hc => hk hc.2.2), if_neg (fun hc => hk hc.2)]
  · have h0 : E.toNNRealInProof_13 F.σ F.r F.V τ j k = 0 := by
      simp only [LocalResolutionData.toNNRealInProof_13]
      rw [if_neg (fun hc => h hc.1)]
    rw [if_neg h, h0, zero_add]

theorem order (F : E.NeZeroSubmoduleExpIdentityMLeNData) :
    (∀ τ j μ, F.y τ j μ ≤ F.s τ j μ) ∧ (∀ τ j μ, F.polynomialMvPolynomial τ j μ ≤ F.s τ j μ) ∧ F.residueIdentity = F.polynomialMvPolynomial + F.c :=
  ⟨localResolutionDataIdealInclusionLe_2 F, localResolutionDataIdealInclusionLe F, residueIdentityEqPow F⟩

end ArtinLSeries.LocalResolutionData.DivAddModMLeNTheory.ToNNRealOneDivEqOfLtTheory

end
