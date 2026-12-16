import Mathlib
import P.SiegelModularVarieties.NoetherianClosedSets.BinaryPolynomial
set_option autoImplicit false

namespace SiegelModularVarieties.F

variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {R : A → A → Prop}

private theorem ClosedImpl.wSubsetX_6 {W : Set A} (hW : ClosedImpl X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private theorem evalDistinctInclusion {W W' : Set A} (h : W ⊆ W') : evalDistinct R W ⊆ evalDistinct R W' := by
  rintro τ' ⟨τ, hτ, hR⟩
  exact ⟨τ, h hτ, hR⟩

private theorem SubInfinitePlaceBasicTagCases.computableGtReverse (h : SubInfinitePlaceBasicTagCases X 𝓕 R) : SubInfinitePlaceBasicTagCases X 𝓕 (flip R) where
  mem τ τ' hR := (h.mem τ' τ hR).symm
  left τ hτ := by
    obtain ⟨τ', hR⟩ := h.right τ hτ
    exact ⟨τ', hR⟩
  right τ' hτ' := by
    obtain ⟨τ, hR⟩ := h.left τ' hτ'
    exact ⟨τ, hR⟩
  fwd f hf := by
    obtain ⟨f', hf', hiff⟩ := h.bwd f hf
    exact ⟨f', hf', fun τ τ' hR => (hiff τ' τ hR).symm⟩
  bwd f' hf' := by
    obtain ⟨f, hf, hiff⟩ := h.fwd f' hf'
    exact ⟨f, hf, fun τ τ' hR => (hiff τ' τ hR).symm⟩

private theorem SubInfinitePlaceBasicTagCases.wMembership_35 (h : SubInfinitePlaceBasicTagCases X 𝓕 R) {W : Set A} (hW : ClosedImpl X 𝓕 W) {τ τ' : A}
    (hR : R τ τ') (hτ' : τ' ∈ evalDistinct R W) : τ ∈ W := by
  obtain ⟨T, hT, rfl⟩ := hW
  obtain ⟨σ, hσ, hMatrixZModEqMapSub⟩ := hτ'
  refine ⟨(h.mem τ τ' hR).1, fun f hf => ?_⟩
  obtain ⟨f', -, hiff⟩ := h.fwd f (hT hf)
  exact (hiff τ τ' hR).2 ((hiff σ τ' hMatrixZModEqMapSub).1 (hσ.2 f hf))

private theorem SubInfinitePlaceBasicTagCases.closedEvalDistinct (h : SubInfinitePlaceBasicTagCases X 𝓕 R) {W : Set A} (hW : ClosedImpl X 𝓕 W) :
    ClosedImpl X 𝓕 (evalDistinct R W) := by
  obtain ⟨T, hT, rfl⟩ := hW
  refine ⟨{f' | f' ∈ 𝓕 ∧ ∃ f ∈ T, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)}, fun f' hf' => hf'.1, ?_⟩
  ext τ'
  constructor
  · rintro ⟨τ, hτ, hR⟩
    refine ⟨(h.mem τ τ' hR).2, ?_⟩
    rintro f' ⟨-, f, hf, hiff⟩
    exact (hiff τ τ' hR).1 (hτ.2 f hf)
  · rintro ⟨hτ', hvan⟩
    obtain ⟨τ, hR⟩ := h.right τ' hτ'
    refine ⟨τ, ⟨(h.mem τ τ' hR).1, fun f hf => ?_⟩, hR⟩
    obtain ⟨f', hf', hiff⟩ := h.fwd f (hT hf)
    exact (hiff τ τ' hR).2 (hvan f' ⟨hf', f, hf, hiff⟩)

private theorem SubInfinitePlaceBasicTagCases.evalDistinctEqW (h : SubInfinitePlaceBasicTagCases X 𝓕 R) {W : Set A} (hW : ClosedImpl X 𝓕 W) :
    evalDistinct (flip R) (evalDistinct R W) = W := by
  ext τ
  constructor
  · rintro ⟨τ', hτ', hR⟩
    exact h.wMembership_35 hW hR hτ'
  · intro hτ
    obtain ⟨τ', hR⟩ := h.left τ (hW.wSubsetX_6 hτ)
    exact ⟨τ', ⟨τ, hτ, hR⟩, hR⟩

private theorem SubInfinitePlaceBasicTagCases.closedConditionEvalDistinct (h : SubInfinitePlaceBasicTagCases X 𝓕 R) {W : Set A} (hW : Subvariety X 𝓕 W) :
    Subvariety X 𝓕 (evalDistinct R W) := by
  obtain ⟨hWcImpl, ⟨τ, hτ⟩, hirr⟩ := hW
  refine ⟨h.closedEvalDistinct hWcImpl, ?_, fun Y Z hY hZImpl algebraMapInProof_154 => ?_⟩
  · obtain ⟨τ', hR⟩ := h.left τ (hWcImpl.wSubsetX_6 hτ)
    exact ⟨τ', τ, hτ, hR⟩
  have hr := h.computableGtReverse
  have hcover : W ⊆ evalDistinct (flip R) Y ∪ evalDistinct (flip R) Z := by
    intro σ hσ
    obtain ⟨σ', hR⟩ := h.left σ (hWcImpl.wSubsetX_6 hσ)
    rcases algebraMapInProof_154 ⟨σ, hσ, hR⟩ with hY' | hZ'
    · exact Or.inl ⟨σ', hY', hR⟩
    · exact Or.inr ⟨σ', hZ', hR⟩
  rcases hirr _ _ (hr.closedEvalDistinct hY) (hr.closedEvalDistinct hZImpl) hcover with hW' | hW'
  · left
    exact (evalDistinctInclusion hW').trans (hr.evalDistinctEqW hY).subset
  · right
    exact (evalDistinctInclusion hW').trans (hr.evalDistinctEqW hZImpl).subset

private theorem SubInfinitePlaceBasicTagCases.monotoneInclusion_3 (h : SubInfinitePlaceBasicTagCases X 𝓕 R) (W : Set A) :
    chains X 𝓕 W ⊆ chains X 𝓕 (evalDistinct R W) := by
  rintro n ⟨c, hc, hsub⟩
  refine ⟨fun i => evalDistinct R (c i), fun i j hij => ?_, fun i => ⟨h.closedConditionEvalDistinct (hsub i).1,
    evalDistinctInclusion (hsub i).2⟩⟩
  have hlt : c i < c j := hc hij
  refine lt_of_le_of_ne (evalDistinctInclusion hlt.le) fun heq => hlt.ne ?_
  rw [← h.evalDistinctEqW (hsub i).1.1, ← h.evalDistinctEqW (hsub j).1.1]
  exact congrArg (evalDistinct (flip R)) heq

end SiegelModularVarieties.F

theorem SiegelModularVarieties.F.wMembershipLeAntisymm : SiegelModularVarieties.F.FlipClosedCondition := by
  intro A X 𝓕 R h
  refine ⟨h.computableGtReverse, fun W hW => ⟨h.closedEvalDistinct hW, fun τ τ' hR => ⟨fun hτ => ⟨τ, hτ, hR⟩,
    h.wMembership_35 hW hR⟩, h.evalDistinctEqW hW, h.closedConditionEvalDistinct, ?_⟩⟩
  refine le_antisymm ?_ (h.monotoneInclusion_3 W)
  have := h.computableGtReverse.monotoneInclusion_3 (evalDistinct R W)
  rwa [h.evalDistinctEqW hW] at this

