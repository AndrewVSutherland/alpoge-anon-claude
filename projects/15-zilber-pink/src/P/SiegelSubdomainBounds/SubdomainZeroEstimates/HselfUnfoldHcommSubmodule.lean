import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.ToRIsCompact
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.Zmultiples
import P.SiegelSubdomainBounds.SiegelReductionTheory.HselfUnfold
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.IsUnitDet
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.FromBlocksHc
import P.SiegelSubdomainBounds.SiegelReductionTheory.HcommSubmodule

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem arithmeticActionMembership_4 (hL2 : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl γ.1 τ ∈ pNeEval g := by
  obtain ⟨h₁, h₂, -, h₄⟩ := hL2 g
  rw [h₁]
  exact ((h₄ _ (h₂ γ).1).2 τ hτ).1

private theorem arithmeticActionIdentity_43 (hL2 : TendstoFilterCondition) (δ γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl (δ * γ).1 τ = arithmeticActionImpl δ.1 (arithmeticActionImpl γ.1 τ) := by
  obtain ⟨h₁, h₂, -, h₄⟩ := hL2 g
  have hmul : derivationInProof (δ * γ).1 = derivationInProof δ.1 * derivationInProof γ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [h₁, h₁, h₁, hmul]
  exact ((h₄ _ (h₂ γ).1).2 τ hτ).2.2 _ (h₂ δ).1

private theorem invMemInvMulCancelEq (hL2 : TendstoFilterCondition) (δ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl δ⁻¹.1 (arithmeticActionImpl δ.1 τ) = τ := by
  obtain ⟨h₁, -, h₃, -⟩ := hL2 g
  rw [← arithmeticActionIdentity_43 hL2 _ _ hτ, inv_mul_cancel, h₁]
  have honeImpl : derivationInProof (1 : submoduleAddSubmonoid g).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [honeImpl]
  exact (h₃ τ).1

private theorem arithmeticActionEqSubmodule_2 (hL2 : TendstoFilterCondition) (frameInProof_20 : SymplecticGroupSubDepCondition) {𝔩 : Lie g} {τ₀ : Pt g} (hN : SubSubmoduleCondition 𝔩 τ₀)
    (γ : submoduleAddSubmonoid g) : ∃ lieInProof_138 : Lie g, SubSubmoduleCondition lieInProof_138 (arithmeticActionImpl γ.1 τ₀) ∧ arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ₀ = submoduleSubmodule lieInProof_138 (arithmeticActionImpl γ.1 τ₀) := by
  obtain ⟨h₁, h₂, -, -⟩ := hL2 g
  have hα := (h₂ γ).1
  obtain ⟨lieInProof_138, hC⟩ := (frameInProof_20 g _ hα).1 𝔩
  have h := ((frameInProof_20 g _ hα).2.2 𝔩 lieInProof_138 hC).2.2 τ₀ hN.1
  have hact : arithmeticActionImpl γ.1 = castToBlocks (derivationInProof γ.1) := funext (h₁ γ.1)
  exact ⟨lieInProof_138, hact ▸ h.1 hN, hact ▸ h.2.2.2.1⟩

private theorem relBoundSubmoduleSubmodule (hL2 : TendstoFilterCondition) (hsnInProof : SubmoduleCondition_9) (hW : RelBoundSubmoduleSubmoduleCondition) {𝔩 : Lie g} {τ₀ : Pt g}
    (hN : SubSubmoduleCondition 𝔩 τ₀) (K : Set (Pt g)) (hK : K ⊆ pNeEval g) (hKc : IsCompact K) :
    (relBound_6 (submoduleSubmodule 𝔩 τ₀) K).Finite := by
  obtain ⟨c, G, hc, hG⟩ := (hsnInProof g).2.2.2.1 K hK hKc
  have hF := hW g c 𝔩 τ₀ hc hN
  refine (G.finite_toSet.biUnion fun δ _ => hF.image fun Z => arithmeticActionImpl δ⁻¹.1 '' Z).subset ?_
  rintro Z ⟨⟨γ, rfl⟩, κ, imageCongr, realInProof_102⟩
  obtain ⟨δ, hPowEqInvMulCancel, hδ⟩ := hG κ realInProof_102
  have hcomp : arithmeticActionImpl δ.1 '' (arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ₀) = arithmeticActionImpl (δ * γ).1 '' submoduleSubmodule 𝔩 τ₀ := by
    rw [Set.image_image]
    exact Set.image_congr fun τ hτ => (arithmeticActionIdentity_43 hL2 δ γ hτ.1).symm
  have hred : arithmeticActionImpl δ.1 '' (arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ₀) ∈ relBound_6 (submoduleSubmodule 𝔩 τ₀) {τ | MatrixIsSymmHermiteHermiteData c τ} :=
    ⟨⟨δ * γ, hcomp⟩, arithmeticActionImpl δ.1 κ, Set.mem_image_of_mem _ imageCongr, hδ⟩
  have hback : arithmeticActionImpl δ⁻¹.1 '' (arithmeticActionImpl δ.1 '' (arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ₀)) = arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ₀ := by
    rw [Set.image_image]
    conv_rhs => rw [← Set.image_id (arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ₀)]
    refine Set.image_congr ?_
    rintro σ ⟨τ, hτ, rfl⟩
    exact invMemInvMulCancelEq hL2 δ (arithmeticActionMembership_4 hL2 γ hτ.1)
  exact Set.mem_biUnion (Finset.mem_coe.2 hPowEqInvMulCancel) ⟨_, hred, hback⟩

theorem hselfUnfoldHcommSubmodule : IsCompactRelBoundCondition := by
  have hL2 := zmultiplesInProof
  have frameInProof_13 := hselfUnfold
  have frameInProof_20 := isUnitDet_5
  have hsnInProof := fromBlocksHc
  have hW := hcommSubmodule
  intro g 𝔩 τ₀ hN
  refine ⟨relBoundSubmoduleSubmodule hL2 hsnInProof hW hN, fun Γ => ?_⟩
  have hfam : ∀ (O K : Set (Pt g)), IsCompact K → K ⊆ pNeEval g → O ∩ pNeEval g ⊆ K →
      ∃ 𝒳 : Set (Set (Pt g)), 𝒳.Finite ∧ (∀ Z ∈ 𝒳, ∃ γ ∈ Γ, Z = arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ₀) ∧
        O ∩ fixedFieldMemIcc Γ (submoduleSubmodule 𝔩 τ₀) ⊆ ⋃₀ 𝒳 := by
    intro O K hKc hKs hOSubsetK
    refine ⟨{Z ∈ relBound_6 (submoduleSubmodule 𝔩 τ₀) K | ∃ γ ∈ Γ, Z = arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ₀},
      (relBoundSubmoduleSubmodule hL2 hsnInProof hW hN K hKs hKc).subset fun Z hZImpl => hZImpl.1, fun Z hZImpl => hZImpl.2, ?_⟩
    rintro σ ⟨hValuationLeOneIffIdentity, γ, hγ, τ, hτ, rfl⟩
    have hs : arithmeticActionImpl γ.1 τ ∈ pNeEval g := arithmeticActionMembership_4 hL2 γ hτ.1
    exact ⟨arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ₀, ⟨⟨⟨γ, rfl⟩, arithmeticActionImpl γ.1 τ, Set.mem_image_of_mem _ hτ, hOSubsetK ⟨hValuationLeOneIffIdentity, hs⟩⟩,
      γ, hγ, rfl⟩, Set.mem_image_of_mem _ hτ⟩
  refine ⟨fun τ hτ hclImpl => ?_, fun lieInProof_138 τ' hN' hsub => ?_⟩
  · obtain ⟨O, K, hO, hnposInProof, hKc, hKs, hOSubsetK⟩ := (hsnInProof g).2.2.2.2 τ hτ
    obtain ⟨𝒳, hSubmoduleSubmoduleIdentity, hZImpl, hcov⟩ := hfam O K hKc hKs hOSubsetK
    have hcl' : τ ∈ closure (⋃₀ 𝒳) := closure_mono hcov (hO.inter_closure ⟨hnposInProof, hclImpl⟩)
    rw [hSubmoduleSubmoduleIdentity.closure_sUnion, Set.mem_iUnion₂] at hcl'
    obtain ⟨Z, hInter_66, hArithmeticActionIdentity⟩ := hcl'
    obtain ⟨γ, hγ, rfl⟩ := hZImpl Z hInter_66
    obtain ⟨hFrame_118, hNLeM, heq⟩ := arithmeticActionEqSubmodule_2 hL2 frameInProof_20 hN γ
    rw [heq] at hArithmeticActionIdentity
    have hmem := (frameInProof_13 g hFrame_118 _ hNLeM).2.2.1 τ hτ hArithmeticActionIdentity
    rw [← heq] at hmem
    obtain ⟨τ'', isSymmInProof_33, rfl⟩ := hmem
    exact ⟨γ, hγ, τ'', isSymmInProof_33, rfl⟩
  · obtain ⟨O, K, hO, hnposInProof, hKc, hKs, hOSubsetK⟩ := (hsnInProof g).2.2.2.2 τ' hN'.1
    obtain ⟨𝒳, hSubmoduleSubmoduleIdentity, hZImpl, hcov⟩ := hfam O K hKc hKs hOSubsetK
    have hws : ∀ Z ∈ 𝒳, ∃ hFrame_118 τ'', SubSubmoduleCondition hFrame_118 τ'' ∧ Z = submoduleSubmodule hFrame_118 τ'' := by
      intro Z hInter_66
      obtain ⟨γ, -, rfl⟩ := hZImpl Z hInter_66
      obtain ⟨hFrame_118, hNLeM, heq⟩ := arithmeticActionEqSubmodule_2 hL2 frameInProof_20 hN γ
      exact ⟨hFrame_118, _, hNLeM, heq⟩
    obtain ⟨Z, hInter_66, hsubZ⟩ := (frameInProof_13 g lieInProof_138 τ' hN').2.2.2.2 O 𝒳 hO hnposInProof hSubmoduleSubmoduleIdentity hws
      fun σ hσ => hcov ⟨hσ.1, hsub hσ.2⟩
    obtain ⟨γ, hγ, rfl⟩ := hZImpl Z hInter_66
    exact ⟨γ, hγ, hsubZ⟩

end SiegelModularVarieties
