module
public import P.FaltingsHeightBounds.NeronModels.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron
open NumberField

private lemma regularOn_5 {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} {s t : Set K} (h : s ⊆ t)
    {ω : ⋀[K]^g Ω[K⁄L]} (hω : RegularOn L s ω) : RegularOn L t ω := by
  obtain ⟨n, a, f, hm, rfl⟩ := hω
  exact ⟨n, a, f, fun j => ⟨h (hm j).1, fun i => h ((hm j).2 i)⟩, rfl⟩

public theorem localRingToSubring : ProConditionLogConditionCondition := by
  intro hN hP hL hR L R _ _ _ _ _ _ S _ A 𝒩 subringInProof_503 g hg ω
  ext c
  constructor
  · intro hc O hO hAintInProof
    obtain ⟨z, hz⟩ : ∃ z, 𝒩.localRing z ⊆ O := by
      rcases subringInProof_503 with h | h
      · exact hN L R S A 𝒩 h O hO hAintInProof
      · exact hP L R S A 𝒩 h { O.toSubring with mem_or_inv_mem' := hO.1 } hAintInProof
    exact regularOn_5 hz (hc z)
  · intro hc z
    obtain ⟨O, hO, hzO, hAintInProof⟩ := hL L R S A 𝒩 z
    have h := hR L A.functionField g O (algebraMap L A.functionField c • ω) hg hO
      fun O' hO' hle => hc O' hO' fun r => hle (hAintInProof r)
    rw [← hzO] at h
    exact h

end Arithmetic.AbelianHeights.Neron
