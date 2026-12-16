import P.PureShimuraVarieties.ShimuraDatumOperations.Pull
import P.SiegelThetaBounds.ThetaMapImages.IsConnectedCondition
import P.PureShimuraVarieties.LieLattices.IMulIHconn

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.IsPrimeMvPolynomialCondition
open Matrix PureShimura.MonodromyFramework PureShimura.L

theorem hconnSubgroupSubalgebra (lv : F.CanonicalHeightsImpl) (dimInProof_2 : F.LieValuationPrimesCondition) (subringInProof_26 : BasisDifferentiableCondition) (keyHconn : MvPolynomialIsConnectedCondition_2) (subgroupZMod_3 : SubringSubmoduleConditionCondition) : MvPolynomialIsConnectedCondition_3 := by
  intro D g P d e _ _ h S Γ j hcov hconn
  obtain ⟨-, R, r1, r2⟩ := PureShimura.MonodromyBounds.FderivRestrictScalarsSubAddTheory.continuousOnIdentity subringInProof_26 subgroupZMod_3 P j
  have hX : ∀ x ∈ S, x.2.1 ∈ g.X := fun x hx => (hcov.mem x hx).2 1 (one_mem _)
  refine IsLeastCondition.existsMemPtsEnd dimInProof_2 D (fun γ : submoduleAddSubmonoid g => (P.ρ j γ).1) (hconn.1.image _)
    (Set.image_subset_iff.2 fun x hx => (P.mem j _ (hX x hx)).1) ?_ ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    refine ⟨(((lv D 3).1 _).1 (P.ρ j γ).2).1, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact ⟨γ * δ, mul_mem hγ hδ, congrArg Subtype.val (map_mul (P.ρ j) γ δ)⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hcov.intermediateFieldAlgebraicNumbers γ hγ x hx, (P.mem j _ (hX x hx)).2 γ⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    obtain ⟨s, t, b1Impl, b2Impl⟩ := keyHconn _ d e h S Γ hcov hconn _ R x hx x' hx'
    refine ⟨s, fun i => 2⁻¹ * t i, fun i hi => ⟨i, b1Impl i hi, rfl⟩, fun b => ?_⟩
    have := congrArg ((2 : ℝ)⁻¹ • ·) (b2Impl b)
    simp only [r1, r2 _ (hX x hx), r2 _ (hX x' hx'), ← smul_sub, ← subIdentity, smul_mul_assoc, mul_smul_comm,
      inv_smul_smul₀ (two_ne_zero' ℝ), Finset.smul_sum, map_inv (P.ρ j)] at this
    exact this.trans (Finset.sum_congr rfl fun i _ => smul_smul _ _ _)

end PureShimura.H.IsPrimeMvPolynomialCondition
