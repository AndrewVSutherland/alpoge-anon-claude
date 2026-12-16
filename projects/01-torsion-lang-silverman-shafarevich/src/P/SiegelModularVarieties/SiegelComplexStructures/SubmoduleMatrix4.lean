import Mathlib
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie
import P.SiegelModularVarieties.SiegelComplexStructures.ContainsSpecialLinearCardCondition
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.QuotientGroupMkOutEqMulTheory

variable {g : ℕ}

private theorem mulIdentity_12 (A B : matrixSymplecticGroup g ℤ) : derivationInProof (A * B) = derivationInProof A * derivationInProof B :=
  show (A * B).map (Int.castRingHom ℚ) = A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ) from
    Matrix.map_mul

private theorem arithmeticActionMembership (hL : TendstoFilterCondition) (δ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) : arithmeticActionImpl δ.1 τ ∈ pNeEval g := by
  rw [(hL g).1]
  exact (((hL g).2.2.2 _ ((hL g).2.1 δ).1).2 τ hτ).1

private theorem arithmeticActionIdentity_4 (hL : TendstoFilterCondition) (δ ε : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl ε.1 (arithmeticActionImpl δ.1 τ) = arithmeticActionImpl (ε * δ).1 τ := by
  rw [(hL g).1 δ.1, (hL g).1 ε.1, (hL g).1 (ε * δ).1,
    ← (((hL g).2.2.2 _ ((hL g).2.1 δ).1).2 τ hτ).2.2 _ ((hL g).2.1 ε).1]
  exact congrArg (fun α => castToBlocks α τ) (mulIdentity_12 ε.1 δ.1).symm

private theorem invMemInvMulCancelEq (hL : TendstoFilterCondition) (δ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl δ⁻¹.1 (arithmeticActionImpl δ.1 τ) = τ := by
  rw [arithmeticActionIdentity_4 hL δ δ⁻¹ hτ, inv_mul_cancel, (hL g).1]
  have h1 : derivationInProof ((1 : submoduleAddSubmonoid g).1) = 1 :=
    show (1 : matrixSymplecticGroup g ℤ).map (Int.castRingHom ℚ) = 1 from Matrix.map_one _ (map_zero _) (map_one _)
  rw [h1]
  exact ((hL g).2.2.1 τ).1

private theorem arithmeticActionIdentity_50 (hL : TendstoFilterCondition) (δ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl δ.1 (arithmeticActionImpl δ⁻¹.1 τ) = τ := by
  simpa using invMemInvMulCancelEq hL δ⁻¹ hτ

private theorem arithmeticActionInclusion_2 (hL : TendstoFilterCondition) (δ : submoduleAddSubmonoid g) {S : Set (Pt g)} (hS : S ⊆ pNeEval g) :
    arithmeticActionImpl δ.1 '' S ⊆ pNeEval g := by
  rintro _ ⟨σ, hσ, rfl⟩
  exact arithmeticActionMembership hL δ (hS hσ)

private theorem wIdentity_7 (hL : TendstoFilterCondition) (δ : submoduleAddSubmonoid g) {S : Set (Pt g)} (hS : S ⊆ pNeEval g) :
    arithmeticActionImpl δ⁻¹.1 '' (arithmeticActionImpl δ.1 '' S) = S := by
  ext τ
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    rwa [invMemInvMulCancelEq hL δ (hS hσ)]
  · intro hτ
    exact ⟨_, ⟨τ, hτ, rfl⟩, invMemInvMulCancelEq hL δ (hS hτ)⟩

private theorem arithmeticActionEqS (hL : TendstoFilterCondition) (δ : submoduleAddSubmonoid g) {S : Set (Pt g)} (hS : S ⊆ pNeEval g) :
    arithmeticActionImpl δ.1 '' (arithmeticActionImpl δ⁻¹.1 '' S) = S := by
  simpa using wIdentity_7 hL δ⁻¹ hS

private theorem wSubsetX {𝓕 : Set (Pt g → ℂ)} {W : Set (Pt g)} (h : ClosedImpl 𝓕 W) :
    W ⊆ pNeEval g := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun τ hτ => hτ.1

private theorem sInclusion_4 (hL : TendstoFilterCondition) {Γ : Subgroup (submoduleAddSubmonoid g)} {S : Set (Pt g)} (h : ArithmeticActionCondition Γ S) :
    S ⊆ pNeEval g := by
  obtain ⟨𝔥, -, rfl⟩ := h
  rintro _ ⟨γ, -, τ, hτ, rfl⟩
  exact arithmeticActionMembership hL γ hτ.1

section
variable {M : ℕ} (hL : TendstoFilterCondition)
  (hA : ∀ (γ : submoduleAddSubmonoid g) W, ClosedImpl (univSubgroup M) W → ClosedImpl (univSubgroup M) (arithmeticActionImpl γ.1 '' W))
include hL hA

private theorem closedCondition_2 (δ : submoduleAddSubmonoid g) {W : Set (Pt g)} (hW : ClosedCondition (univSubgroup M) W) :
    ClosedCondition (univSubgroup M) (arithmeticActionImpl δ.1 '' W) := by
  obtain ⟨hc, hNeInProof, hirr⟩ := hW
  refine ⟨hA δ W hc, hNeInProof.image _, fun A B hasCompactSupportInProof_5 hBc hsub => ?_⟩
  have hWs := wSubsetX hc
  have hcov : W ⊆ arithmeticActionImpl δ⁻¹.1 '' A ∪ arithmeticActionImpl δ⁻¹.1 '' B := by
    intro τ hτ
    rcases hsub ⟨τ, hτ, rfl⟩ with h | h
    · exact Or.inl ⟨_, h, invMemInvMulCancelEq hL δ (hWs hτ)⟩
    · exact Or.inr ⟨_, h, invMemInvMulCancelEq hL δ (hWs hτ)⟩
  rcases hirr _ _ (hA _ _ hasCompactSupportInProof_5) (hA _ _ hBc) hcov with h | h
  · left
    calc arithmeticActionImpl δ.1 '' W ⊆ arithmeticActionImpl δ.1 '' (arithmeticActionImpl δ⁻¹.1 '' A) := Set.image_mono h
      _ = A := arithmeticActionEqS hL δ (wSubsetX hasCompactSupportInProof_5)
  · right
    calc arithmeticActionImpl δ.1 '' W ⊆ arithmeticActionImpl δ.1 '' (arithmeticActionImpl δ⁻¹.1 '' B) := Set.image_mono h
      _ = B := arithmeticActionEqS hL δ (wSubsetX hBc)

private theorem monotoneInclusion_4 (δ : submoduleAddSubmonoid g) {W : Set (Pt g)} (hW : W ⊆ pNeEval g) :
    monotoneInProof_2 (univSubgroup M) W ⊆ monotoneInProof_2 (univSubgroup M) (arithmeticActionImpl δ.1 '' W) := by
  rintro n ⟨c, hc, hsub⟩
  refine ⟨fun i => arithmeticActionImpl δ.1 '' c i, fun i j hij => ?_,
    fun i => ⟨closedCondition_2 hL hA δ (hsub i).1, Set.image_mono (hsub i).2⟩⟩
  have h := hc hij
  have hs : ∀ k, c k ⊆ pNeEval g := fun k => (hsub k).2.trans hW
  show arithmeticActionImpl δ.1 '' c i < arithmeticActionImpl δ.1 '' c j
  refine lt_of_le_of_ne (Set.image_mono h.le) fun heq => h.ne ?_
  rw [← wIdentity_7 hL δ (hs i), heq, wIdentity_7 hL δ (hs j)]

private theorem dimIdentity_8 (δ : submoduleAddSubmonoid g) {W : Set (Pt g)} (hW : W ⊆ pNeEval g) :
    dim (univSubgroup M) (arithmeticActionImpl δ.1 '' W) = dim (univSubgroup M) W := by
  unfold dim
  congr 1
  refine Set.Subset.antisymm ?_ (monotoneInclusion_4 hL hA δ hW)
  calc monotoneInProof_2 (univSubgroup M) (arithmeticActionImpl δ.1 '' W)
      ⊆ monotoneInProof_2 (univSubgroup M) (arithmeticActionImpl δ⁻¹.1 '' (arithmeticActionImpl δ.1 '' W)) :=
        monotoneInclusion_4 hL hA δ⁻¹ (arithmeticActionInclusion_2 hL δ hW)
    _ = monotoneInProof_2 (univSubgroup M) W := by rw [wIdentity_7 hL δ hW]

private theorem dimIdentity_32
    (hs : ∀ S, ArithmeticActionCondition (adjoinLeSubmodule g M) S → ∀ γ : submoduleAddSubmonoid g, ArithmeticActionCondition (adjoinLeSubmodule g M) (arithmeticActionImpl γ.1 '' S))
    (hl : ∀ p ∈ pNeEval g, IsLeast {S | ArithmeticActionCondition (adjoinLeSubmodule g M) S ∧ p ∈ S} (lieMvPolynomial M p))
    (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    dim (univSubgroup M) (lieMvPolynomial M (arithmeticActionImpl γ.1 τ)) = dim (univSubgroup M) (lieMvPolynomial M τ) := by
  have h1 := hl τ hτ
  have h2 := hl _ (arithmeticActionMembership hL γ hτ)
  have heq : lieMvPolynomial M (arithmeticActionImpl γ.1 τ) = arithmeticActionImpl γ.1 '' lieMvPolynomial M τ := by
    refine Set.Subset.antisymm (h2.2 ⟨hs _ h1.1.1 γ, τ, h1.1.2, rfl⟩) ?_
    have hsub : lieMvPolynomial M τ ⊆ arithmeticActionImpl γ⁻¹.1 '' lieMvPolynomial M (arithmeticActionImpl γ.1 τ) :=
      h1.2 ⟨hs _ h2.1.1 γ⁻¹, _, h2.1.2, invMemInvMulCancelEq hL γ hτ⟩
    calc arithmeticActionImpl γ.1 '' lieMvPolynomial M τ ⊆ arithmeticActionImpl γ.1 '' (arithmeticActionImpl γ⁻¹.1 '' lieMvPolynomial M (arithmeticActionImpl γ.1 τ)) := Set.image_mono hsub
      _ = lieMvPolynomial M (arithmeticActionImpl γ.1 τ) := arithmeticActionEqS hL γ (sInclusion_4 hL h2.1.1)
  rw [heq, dimIdentity_8 hL hA γ (sInclusion_4 hL h1.1.1)]

end

end SiegelModularVarieties.QuotientGroupMkOutEqMulTheory

open SiegelModularVarieties SiegelModularVarieties.QuotientGroupMkOutEqMulTheory

theorem SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.submoduleMatrix_58 : SiegelModularVarieties.TendstoFilterCondition → SiegelModularVarieties.SymplecticGroupSubDepCondition → SiegelModularVarieties.submoduleMatrix_4 → SiegelModularVarieties.F.FlipClosedCondition → SiegelModularVarieties.LieArithmeticActionCondition → SiegelModularVarieties.SpanBoundArithmeticActionCondition := by
  intro hL _ hA _ hT g M 𝒯 hl γ V p hV hp hJImpl
  obtain ⟨-, -, -, -, hclImpl, -⟩ := hA g M 𝒯 hl
  obtain ⟨-, hs, hspImpl⟩ := hT g M 𝒯 hl
  have hIsLeastSubsetS := fun q hq => (hspImpl q hq).1
  obtain ⟨W', hW', hHW_15, hWInProof_6, hdim, lamTop⟩ := hJImpl
  have hAlgOfSizeEqBy_5 : W' ⊆ pNeEval g := wSubsetX hW'.1
  have hDimIdentity_4 : dim (univSubgroup M) (arithmeticActionImpl γ⁻¹.1 '' W') = dim (univSubgroup M) W' := dimIdentity_8 hL hclImpl γ⁻¹ hAlgOfSizeEqBy_5
  refine ⟨arithmeticActionImpl γ⁻¹.1 '' W', closedCondition_2 hL hclImpl γ⁻¹ hW', ⟨_, hHW_15, invMemInvMulCancelEq hL γ hp⟩, ?_,
    hdim.trans_eq hDimIdentity_4.symm, ?_⟩
  · rintro _ ⟨τ', hτ', rfl⟩
    obtain ⟨v, hvImpl, rfl⟩ := hWInProof_6 hτ'
    rwa [invMemInvMulCancelEq hL γ (hV hvImpl)]
  · rintro _ ⟨τ', hτ', rfl⟩
    have hτ := arithmeticActionMembership hL γ⁻¹ (hAlgOfSizeEqBy_5 hτ')
    calc dim (univSubgroup M) (lieMvPolynomial M (arithmeticActionImpl γ⁻¹.1 τ')) = dim (univSubgroup M) (lieMvPolynomial M τ') := by
          rw [← dimIdentity_32 hL hclImpl hs hIsLeastSubsetS γ hτ, arithmeticActionIdentity_50 hL γ (hAlgOfSizeEqBy_5 hτ')]
      _ ≤ dim (univSubgroup M) (lieMvPolynomial M (arithmeticActionImpl γ.1 p)) + dim (univSubgroup M) W' := lamTop τ' hτ'
      _ = dim (univSubgroup M) (lieMvPolynomial M p) + dim (univSubgroup M) (arithmeticActionImpl γ⁻¹.1 '' W') := by
          rw [dimIdentity_32 hL hclImpl hs hIsLeastSubsetS γ hp, hDimIdentity_4]
