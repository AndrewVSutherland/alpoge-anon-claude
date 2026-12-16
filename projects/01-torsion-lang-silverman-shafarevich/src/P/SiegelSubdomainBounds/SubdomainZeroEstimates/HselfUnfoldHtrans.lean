import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.ToRIsCompact
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.Zmultiples
import P.SiegelSubdomainBounds.SiegelReductionTheory.HselfUnfold
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.IsUnitDet
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.FromBlocksHc
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.HselfUnfoldHcommSubmodule

set_option autoImplicit false
namespace SiegelModularVarieties

variable {g : ℕ}

private lemma mulIdentity_12 (a b : matrixSymplecticGroup g ℤ) : derivationInProof (a * b) = derivationInProof a * derivationInProof b :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma oneIdentity_5 : derivationInProof (1 : matrixSymplecticGroup g ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma arithmeticActionIdentity (hL2 : TendstoFilterCondition) (γ δ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl γ.1 (arithmeticActionImpl δ.1 τ) = arithmeticActionImpl (γ * δ).1 τ := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  simp only [h1]
  rw [show ((γ * δ : submoduleAddSubmonoid g) : matrixSymplecticGroup g ℤ) = γ.1 * δ.1 from rfl, mulIdentity_12]
  exact (((h4 _ (h2 δ).1).2 τ hτ).2.2 _ (h2 γ).1).symm

private lemma arithmeticActionIdentity_162 (hL2 : TendstoFilterCondition) (τ : Pt g) : arithmeticActionImpl (1 : submoduleAddSubmonoid g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := hL2 g
  rw [h1, show ((1 : submoduleAddSubmonoid g) : matrixSymplecticGroup g ℤ) = 1 from rfl, oneIdentity_5]
  exact (h3 τ).1

private lemma invMemInvMulCancelEq (hL2 : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl (γ⁻¹).1 (arithmeticActionImpl γ.1 τ) = τ := by
  rw [arithmeticActionIdentity hL2 _ _ hτ, inv_mul_cancel, arithmeticActionIdentity_162 hL2]

private lemma arithmeticActionIdentity_50 (hL2 : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl γ.1 (arithmeticActionImpl (γ⁻¹).1 τ) = τ := by
  rw [arithmeticActionIdentity hL2 _ _ hτ, mul_inv_cancel, arithmeticActionIdentity_162 hL2]

theorem hselfUnfoldHtrans : IsOpenSubmoduleSubmoduleCondition := by
  intro g 𝔩 τ₀ O hN hO ⟨τ₁, hNInProof_23, hNInProof_19⟩
  have hL2 := zmultiplesInProof
  obtain ⟨hHselfUnfold, hHselfUnfold_2, -, hsub, -⟩ := hselfUnfold g 𝔩 τ₀ hN
  have htrans : ∀ γ : submoduleAddSubmonoid g, ∃ lieInProof_138 τ', SubSubmoduleCondition lieInProof_138 τ' ∧ arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ₀ = submoduleSubmodule lieInProof_138 τ' ∧
      minpolyIdentity lieInProof_138 τ' = minpolyIdentity 𝔩 τ₀ := by
    intro γ
    obtain ⟨h1, h2, -, -⟩ := hL2 g
    obtain ⟨hcj, -, hcon⟩ := isUnitDet_5 g _ (h2 γ).1
    obtain ⟨lieInProof_138, hOfReal_5⟩ := hcj 𝔩
    obtain ⟨-, -, hrestImpl⟩ := hcon 𝔩 lieInProof_138 hOfReal_5
    obtain ⟨hNormalIdentity, -, -, himgImpl, hmdImpl⟩ := hrestImpl τ₀ hN.1
    refine ⟨lieInProof_138, _, hNormalIdentity hN, ?_, hmdImpl⟩
    rw [← himgImpl]
    exact Set.image_congr fun τ _ => h1 _ _
  have hArithmeticActionEqSubmodule : ∀ γ : submoduleAddSubmonoid g, submoduleSubmodule 𝔩 τ₀ ⊆ arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ₀ → arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ₀ = submoduleSubmodule 𝔩 τ₀ := by
    intro γ hXZ
    obtain ⟨lieInProof_138, τ', hN', hZImpl, hmdImpl⟩ := htrans γ
    rw [hZImpl] at hXZ ⊢
    obtain ⟨-, hHselfUnfoldHN, -, -, -⟩ := hselfUnfold g lieInProof_138 τ' hN'
    obtain ⟨hHNInProof_7, hIsAdmissibleEqMemConsOfMem, hFinrankEqBy_4⟩ := hHselfUnfoldHN τ₀ (hXZ hHselfUnfold)
    rw [← hIsAdmissibleEqMemConsOfMem] at hXZ ⊢
    exact (((hsub lieInProof_138 hHNInProof_7).2 hXZ).2 (by rw [hFinrankEqBy_4, hmdImpl])).symm
  obtain ⟨O₁, K, withBoundary_2, hHNInProof_4, hK, hKs, hHNInProof_5⟩ := (fromBlocksHc g).2.2.2.2 τ₁ hNInProof_19.1
  have hfin : (relBound_6 (submoduleSubmodule 𝔩 τ₀) K).Finite := (hselfUnfoldHcommSubmodule g 𝔩 τ₀ hN).1 K hKs hK
  set 𝒳 : Set (Set (Pt g)) := {Z ∈ relBound_6 (submoduleSubmodule 𝔩 τ₀) K | Z ≠ submoduleSubmodule 𝔩 τ₀}
  have hSubsetIdentity_6 : 𝒳.Finite := hfin.subset fun Z hZImpl => hZImpl.1
  have hSubmoduleSubmoduleIdentity_8 : ∀ Z ∈ 𝒳, ∃ lieInProof_138 τ', SubSubmoduleCondition lieInProof_138 τ' ∧ Z = submoduleSubmodule lieInProof_138 τ' := by
    rintro Z ⟨⟨⟨γ, rfl⟩, -⟩, -⟩
    obtain ⟨lieInProof_138, τ', hN', hZImpl, -⟩ := htrans γ
    exact ⟨lieInProof_138, τ', hN', hZImpl⟩
  obtain ⟨hN₁, hSubmoduleSubmoduleIdentity_2, -⟩ := hHselfUnfold_2 τ₁ hNInProof_19
  have hτ₂ : ∃ τ₂ ∈ O ∩ O₁ ∩ submoduleSubmodule 𝔩 τ₀, τ₂ ∉ ⋃₀ 𝒳 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨-, -, -, -, hcov⟩ := hselfUnfold g 𝔩 τ₁ hN₁
    obtain ⟨Z, hInter_66, hXZ⟩ := hcov (O ∩ O₁) 𝒳 (hO.inter withBoundary_2) ⟨hNInProof_23, hHNInProof_4⟩ hSubsetIdentity_6 hSubmoduleSubmoduleIdentity_8
      (by rw [hSubmoduleSubmoduleIdentity_2]; exact hcon)
    rw [hSubmoduleSubmoduleIdentity_2] at hXZ
    obtain ⟨⟨⟨γ, rfl⟩, -⟩, hNeInProof⟩ := hInter_66
    exact hNeInProof (hArithmeticActionEqSubmodule γ hXZ)
  obtain ⟨τ₂, ⟨⟨hHNInProof, hHNInProof_8⟩, hHNInProof_6⟩, hHNInProof_12⟩ := hτ₂
  have hclosed : ∀ τ ∈ pNeEval g, τ ∈ closure (⋃₀ 𝒳) → τ ∈ ⋃₀ 𝒳 := by
    intro τ tendstoAtTop_25 hCardLeG
    rw [hSubsetIdentity_6.closure_sUnion, Set.mem_iUnion₂] at hCardLeG
    obtain ⟨Z, hZImpl, hArithmeticActionIdentity⟩ := hCardLeG
    obtain ⟨lieInProof_138, τ', hN', rfl⟩ := hSubmoduleSubmoduleIdentity_8 Z hZImpl
    exact ⟨_, hZImpl, (hselfUnfold g lieInProof_138 τ' hN').2.2.1 τ tendstoAtTop_25 hArithmeticActionIdentity⟩
  refine ⟨O ∩ O₁ ∩ (closure (⋃₀ 𝒳))ᶜ, fun τ h => h.1.1,
    (hO.inter withBoundary_2).inter isClosed_closure.isOpen_compl,
    ⟨τ₂, ⟨⟨hHNInProof, hHNInProof_8⟩, fun hc => hHNInProof_12 (hclosed τ₂ hHNInProof_6.1 hc)⟩, hHNInProof_6⟩, ?_⟩
  rintro τ ⟨⟨⟨-, hNInProof_15⟩, hCardLeG⟩, hXMembership_2⟩ γ hSiegelIdentity
  have tendstoAtTop_25 : τ ∈ pNeEval g := hXMembership_2.1
  have hinv : arithmeticActionImpl (γ⁻¹).1 '' submoduleSubmodule 𝔩 τ₀ = submoduleSubmodule 𝔩 τ₀ := by
    by_contra hNeInProof
    have hArithmeticActionIdentity : τ ∈ arithmeticActionImpl (γ⁻¹).1 '' submoduleSubmodule 𝔩 τ₀ := ⟨_, hSiegelIdentity, invMemInvMulCancelEq hL2 γ tendstoAtTop_25⟩
    exact hCardLeG (subset_closure ⟨_, ⟨⟨⟨γ⁻¹, rfl⟩, τ, hArithmeticActionIdentity, hHNInProof_5 ⟨hNInProof_15, tendstoAtTop_25⟩⟩, hNeInProof⟩, hArithmeticActionIdentity⟩)
  calc arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ₀ = arithmeticActionImpl γ.1 '' (arithmeticActionImpl (γ⁻¹).1 '' submoduleSubmodule 𝔩 τ₀) := by rw [hinv]
    _ = submoduleSubmodule 𝔩 τ₀ := by
      rw [Set.image_image]
      exact (Set.image_congr fun x hx => arithmeticActionIdentity_50 hL2 γ hx.1).trans                           (Set.image_id _)

end SiegelModularVarieties
