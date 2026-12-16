import P.MixedShimuraVarieties.DatumProducts.FrameCondition
import P.MixedShimuraVarieties.DatumProducts.CompOfEqSumDotProduct

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.all false
noncomputable section
namespace MixedShimura.ComapIdentityIsGaloisCondition
open Matrix Complex PureShimura PureShimura.L MixedShimura.S MixedShimura.ModelSequenceOfBlowupsCondition
open SiegelModularVarieties (idealMvPowerSeries_2 matrixSymplecticGroup Pt SubringIsHomogeneousOneData pNeEval ofRealIdentity coefficientNormImpl matrixInProof_36 matrixInProof_37)
open SiegelModularVarieties.SequenceOfBlowupsCondition (isTranscendenceBasisEqTrdeg sym)
open OptimalSubvarieties (analyticAtIdentity bkImpl SubringSubalgebraCondition MorGtIsSymmCondition DetMatrixCondition matrixInProof_12 rankLeMinpoly morGt ssImpl detEqUniv subringInProof_9 subalgebraInProof_3 e3Impl)
variable {n : ℕ} {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {χ χ' : MatrixMvPolynomialCondition n ℚ} {φ φ' : MatrixMvPolynomialCondition n ℂ → ℂ}
variable (auImpl : SubfieldCountableCondition) (h₀ : μ₀ ∈ pts D)
include auImpl h₀
variable {g r : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (e : RankMatrixCondition D μ₀ r B 𝔲) (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData)
include a x
omit h₀ in
theorem _root_.ModSpecTheory.valFderiv {infinitePlaceInProof : ℕ} : ModSpecTheory.AddSubgroupMatrixCondition_3 infinitePlaceInProof := fun g M _ r 𝔲 𝒟 _ B κ _ θ 𝒯 b n D μ₀ e Γ h₀ _ W ⟨T, s, eW⟩ => ⟨T, fun F m => by
  classical
  obtain ⟨k, P, hP, -, rfl⟩ := s m
  obtain ⟨χ, G, t⟩ : ∃ χ : Fin 𝒟.n × κ → MatrixMvPolynomialCondition n ℚ, (∀ i, TwoFamGenSymData D μ₀ (χ i) fun μ => SubmoduleFinAttributeCandData.intermediateFieldIdentity 𝒟.θ θ (e.σ μ) i) ∧
      ∀ y ∈ D.u, ∀ i j, χ i ⬝ᵥ y = χ j ⬝ᵥ y := by
    refine ⟨_, fun i => (TwoFamGenSymData.optionEquivLeftEqZero (comapDistinctGt auImpl h₀ e a x M) (𝒟.α i.1) _).mul (evalIdentityCoefficientNormGt auImpl h₀ e a x (b.differentiableAtGtTop i.2)), fun y m i j => ?_⟩
    obtain ⟨S, hS, q⟩ := ((a.l.extInProof_7 g r).2.2.1 𝔲 _).1 ((e.subIsSymm.2 _).2 ⟨y, m, rfl⟩)
    have := fun v => comapDistinctIdentity_3 e v y
    simp only [xIdentity_38, convRhsPiEqSumUnivEq, q, sIdentity_22] at this
    simp only [add_zero, sum_dotProduct, smul_dotProduct, this]
    simp only [nsmul_eq_mul, ← mul_div_assoc, mul_neg, ← Finset.sum_div, Finset.sum_neg_distrib]
    exact congrArg (-· / 2) ((𝒟.hom _ _).2 S hS)
  let ι := fun β : Fin 𝒟.n × κ →₀ ℕ => 0 + ∑ i ∈ β.support, β i • χ i
  choose f p q using fun c => (TwoFamGenSymData.mprInProof (χ := c) (P.support.filter (ι · = c))
    (φ := fun β μ => P.coeff β * ∏ i ∈ β.support, SubmoduleFinAttributeCandData.intermediateFieldIdentity 𝒟.θ θ (e.σ μ) i ^ β i) fun β m => by
      rw [← (Finset.mem_filter.1 m).2]; exact (TwoFamGenSymData.c _).mul (TwoFamGenSymData.optionEquivLeftEqZero G β β.support)).isIntegralIdeal auImpl h₀
  refine ⟨0, P.support.image ι, f, fun c m => ⟨p c, fun c' m' y u => ?_⟩, fun μ F h => ?_⟩
  · obtain ⟨τ, z⟩ : ∃ τ, ∀ i, χ i ⬝ᵥ y = τ := (isEmpty_or_nonempty _).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => t y u i j⟩
    suffices ∀ c ∈ P.support.image ι, c ⬝ᵥ y = k • τ from (this c m).trans (this c' m').symm
    refine Finset.forall_mem_image.2 fun β m => ?_
    simp only [ι, zero_add, sum_dotProduct, smul_dotProduct, z, ← Finset.sum_smul, ← hP.degree_eq_sum_deg_support m]
  · simp only [fun c => q c μ F h]
    rw [Finset.sum_fiberwise_of_maps_to fun β m => Finset.mem_image_of_mem ι m, MvPolynomial.eval_eq], eW⟩
end MixedShimura.ComapIdentityIsGaloisCondition
end
