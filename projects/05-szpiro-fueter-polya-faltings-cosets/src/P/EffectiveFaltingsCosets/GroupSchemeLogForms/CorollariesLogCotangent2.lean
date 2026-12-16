module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.Group
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.UnivSupGroupCover

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent

theorem corollariesLogCotangent_4 : CorollariesLogCotangentCondition_27 := by
  intro hF k _ r ι ρ hρ T hT t X
  obtain ⟨r₁, n₁, ρ₁, T₁, X₁, φ₁, hSizeLePow, hT₁, hφ₁, hX₁⟩ := X.mvPolynomialIdentity_182 hρ hT
  obtain ⟨r', n, ρ', T', φ, o, e, ω, h, hLamBound_4, hφ, h0, hΛ, hmo⟩ := X₁.univSupGroupCover hF hSizeLePow hT₁ hX₁
  refine ⟨r', n, ρ', T', fun R _ _ => (φ₁ R).trans (φ R), o, e, ω, h, hLamBound_4, ?_, h0, hΛ, hmo⟩
  intro R S _ _ _ _ f P
  simp only [AddEquiv.trans_apply, hφ₁, hφ]

end Corollaries.LogCotangent
