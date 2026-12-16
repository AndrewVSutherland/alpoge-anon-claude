import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.ToOverIsMonHom
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.AevalEqZero
set_option autoImplicit false

namespace CanonicalHeights.P.MatrixFilterCondition
open NumberField Arithmetic.AbelianHeights Arithmetic.AbelianHeights.Neron

theorem asIdealEqP {L K L' : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field L'] [NumberField L'] {g : ℕ} {m : TopFormModel L K g} {𝔞 : Set L'} {H H' : ℝ}
    (h : H ≤ H') : DegreeBelowInProof m 𝔞 H → DegreeBelowInProof m 𝔞 H' := fun ⟨I, a, b, c⟩ => ⟨I, a, b, c.trans h⟩

theorem uniformBoundsArtinLSeries {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} {m : TopFormModel L K g} {H H' : ℝ}
    (h : H ≤ H') : EventuallyDegreeBelowCondition m H → EventuallyDegreeBelowCondition m H' := fun ⟨L₁, i, j, a, k⟩ => ⟨L₁, i, j, a, fun L' K' _ _ _ _ _ b hb => asIdealEqP h (k L' K' b hb)⟩

theorem isDedekindDomainHeightOneSpectrum_5 (lb : NumberFieldTopFormModelCondition_5) (ssImpl : SmoothPlaces.IntermediateFieldAlgebraicClosure_13) (toAffinePoint : NumberFieldAbelianVarietyCondition_3) : GroundNumberFieldCondition_4 := by
  intro K _ A H H'
  have main : ∀ {H H' : ℝ} (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))), 1 ≤ H → (∀ w ∉ S, A.AlgebraicClosureIsInertiaAtCondition w) →
      ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ H → H' ≤ H →
      (∀ ω : TopFormModel K A.functionField A.dim, ω.Regular → EventuallyDegreeBelowCondition ω H') → Below A H := fun S h1 h2 h3 h4 h5 =>
    ⟨h1, ⟨S, h2, h3⟩, fun ω hω => ⟨uniformBoundsArtinLSeries h4 (h5 ω hω), lb _ _ _ ω _ (fun x hx => by
      obtain ⟨L, _, _, _, y, hy⟩ := aevalEqZero_59 hx
      obtain ⟨A', ψ, c⟩ := toAffinePoint K L (algebraMap K L) A
      exact nontrivialTensorProduct ψ hx hy c.1 c.2.1) hω (uniformBoundsArtinLSeries h4 (h5 ω hω)), fun 𝒩 h => (ssImpl K A ω 𝒩 hω h _).2 (uniformBoundsArtinLSeries h4 (h5 ω hω))⟩⟩
  exact ⟨fun h ⟨h1, ⟨S, h2, h3⟩, h5⟩ => main S (h1.trans h) h2 (h3.trans h) h fun ω hω => (h5 ω hω).1, main⟩

end CanonicalHeights.P.MatrixFilterCondition
