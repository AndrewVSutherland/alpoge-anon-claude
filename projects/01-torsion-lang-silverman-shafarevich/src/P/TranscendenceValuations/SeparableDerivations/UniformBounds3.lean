import P.TranscendenceValuations.SeparableDerivations.PsiIsTranscendenceBasis
import P.TranscendenceValuations.SeparableDerivations.TransitionMap

set_option autoImplicit false
noncomputable section
namespace UniformBounds.InvZeroIsEmptyIffIsAlgebraicTheory
open Set
theorem uniformBounds_42 (aevalIdentity_6 : UniformBounds.AlgebrCondition) : UniformBounds.BoxConditionBoxCondition := by
  intro k F K _ _ _ _ _ _ _ _ _ _ _ fkImpl submoduleZMod_8 _ U N ⟨σ, i1Impl, i2Impl, z, D, τ, ω, γ₀, ty, hω, f, hf, a0, aevalEqZero⟩ β κ _ _ _ _ s y existsSubalgebraIsAlgebraic tb
  obtain ⟨Ω, L, S, letIResidueField_2, iL, algebraMapIdeal, hSubmoduleFiniteIndex_2, hSubmoduleFiniteIndex_7, hSubmoduleFiniteIndex_4, hSubmoduleFiniteIndex_5, hSubmoduleFiniteIndex, w1Impl, w2Impl, hSubmoduleFiniteIndex_3, hSubmoduleFiniteIndex_6, hSubmoduleFiniteIndex_8, submoduleExpSym, submoduleInProof_20, O, φ, t, ξ, finiteIndexInProof, j, h1, h2, h3, h4, h5, h6Impl, h7, h8Impl, h9Impl, h10Impl, h11Impl, h12, h13, depCondition_6, depInProof_131, expInProof_148, depInProof_132⟩ :=
    adjoinEqTrdeg_3 (intermediateFieldInProof_27 fkImpl ty.fg) submoduleZMod_8 ty.tb existsSubalgebraIsAlgebraic tb τ ty.const ((aevalIdentity_6.1 k F ty.fg σ z D ty.tosubringInProof_4).2 τ ty) ω fun i => (hω i).1
  refine ⟨Ω, L, S, σ, letIResidueField_2, iL, algebraMapIdeal, i1Impl, i2Impl, hSubmoduleFiniteIndex_2, hSubmoduleFiniteIndex_7, hSubmoduleFiniteIndex_4, hSubmoduleFiniteIndex_5, hSubmoduleFiniteIndex, w1Impl, w2Impl, hSubmoduleFiniteIndex_3, hSubmoduleFiniteIndex_6, hSubmoduleFiniteIndex_8, submoduleExpSym, submoduleInProof_20, O, φ, t, z, ξ, finiteIndexInProof, j, MvPowerSeries.coeff γ₀ f,
    h1, ty.tb, h2, h3, h4, ⟨h5, h7.2.1, h6Impl⟩, h7, h8Impl, h9Impl, h10Impl, h11Impl, h12, h13, depCondition_6, depInProof_131, expInProof_148, a0, fun γ l => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, γ₀ = Finsupp.equivFunOnFinite.symm γ + δ := exists_add_of_le fun i => (l i).trans_eq (hω i).2.symm
  obtain ⟨_, ⟨n, u, c, hU, rfl⟩, m⟩ := transitionMapImpl ω (MvPowerSeries.coeff γ₀ f) (mvPowerSeries_2 τ U) (by
    rintro _ ⟨n, u, c, hU, rfl⟩ i
    refine ⟨_, ⟨n, u, fun l => D i (c l), hU, rfl⟩, fun α => ?_⟩
    simp only [freeAlgebraLePow, map_sum, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, ty.aevalEqPolynomial, map_mul, map_add, map_natCast, map_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _) δ (Finsupp.equivFunOnFinite.symm γ) ⟨f, hf, by
      rw [← hδ]
      exact ⟨⟨1, one_ne_zero, by rw [Nat.cast_one, one_mul]⟩, aevalEqZero⟩⟩
  exact depInProof_132 U _ _ n u c hU m
end UniformBounds.InvZeroIsEmptyIffIsAlgebraicTheory
