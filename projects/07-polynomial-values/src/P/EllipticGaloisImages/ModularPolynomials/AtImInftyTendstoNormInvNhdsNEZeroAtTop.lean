module

public import P.EllipticGaloisImages.ModularPolynomials.HasSumIdentity
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

open UpperHalfPlane Polynomial ModularForm Filter Topology EisensteinSeries

open scoped MatrixGroups

noncomputable section

namespace UpperHalfPlaneMatrixGroupsTheory_2

theorem tendstoDiscriminant :
    Tendsto (fun τ : ℍ ↦ ‖discriminantInProof_2 τ‖) atImInfty atTop := by
  have hE : Tendsto (fun τ : ℍ ↦ E₄ τ) atImInfty (𝓝 1) := by
    have h := ModularFormClass.tendsto_atImInfty E₄ one_pos one_mem_strictPeriods_SL
    rwa [E_qExpansion_coeff_zero _ ⟨2, rfl⟩] at h
  have hMap_3 : Tendsto (fun τ : ℍ ↦ ‖E₄ τ ^ 3‖) atImInfty (𝓝 1) := by
    simpa using ((hE.pow 3).norm)
  have hΔ : Tendsto (fun τ : ℍ ↦ discriminant τ) atImInfty (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ discriminant_isZeroAtImInfty
      (Eventually.of_forall discriminant_ne_zero)
  have hinv := (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ)).comp hΔ
  refine (hMap_3.pos_mul_atTop one_pos hinv).congr fun τ ↦ ?_
  simp [discriminantInProof_2, div_eq_mul_inv]

theorem rangeDiscriminant : (Set.range discriminantInProof_2).Infinite := by
  intro hfin
  obtain ⟨C, hC⟩ := hfin.isBounded.exists_norm_le
  obtain ⟨τ, hτ⟩ := (tendstoDiscriminant.eventually_gt_atTop C).exists
  exact (hC _ ⟨τ, rfl⟩).not_gt hτ

theorem pEqQ_4 {P Q : ℂ[X]}
    (h : ∀ τ : ℍ, P.eval (discriminantInProof_2 τ) = Q.eval (discriminantInProof_2 τ)) : P = Q := by
  refine sub_eq_zero.mp (eq_zero_of_infinite_isRoot _ (rangeDiscriminant.mono ?_))
  rintro _ ⟨τ, rfl⟩
  simp [IsRoot, h τ]

end UpperHalfPlaneMatrixGroupsTheory_2
