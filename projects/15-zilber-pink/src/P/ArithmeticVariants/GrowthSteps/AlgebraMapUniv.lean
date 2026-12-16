import P.ArithmeticVariants.GrowthSteps.ClsPrimesCondition

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_4
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open AbcStatement (ht)
open Fintype (card)

theorem algebraMapUniv : NumberFieldMvPolynomialCondition_102 := by
  intro hS F γ σ ι κ _ _ _ _ _ _ _ s r n M 𝒮 ρ c Y hι hY hW aevalElim_16
  obtain ⟨E, _, _, _, y, hdegImpl, hFinrankIdentity, hy⟩ := hS γ ι κ F M M Y c hι hY aevalElim_16
  obtain ⟨z, q, t₀, germInProof_16, hw, hz, hq⟩ := hW E (algebraMap F E ∘ c) y hy
  classical
  refine ⟨E, inferInstance, inferInstance, inferInstance, Finset.univ.image y, z, q, t₀, germInProof_16, hw, hdegImpl,
    Finset.card_image_le.trans (by simpa using hι), ?_, ?_, ?_⟩
  · simpa using hFinrankIdentity
  · intro b k
    obtain ⟨l, hl⟩ := hz b k
    exact Finset.mem_image.2 ⟨l, Finset.mem_univ l, hl⟩
  · intro b I l k α
    simpa using hq b I l k α

end Arithmetic.Variants.PointsImpl.HeightTransferCondition_4
