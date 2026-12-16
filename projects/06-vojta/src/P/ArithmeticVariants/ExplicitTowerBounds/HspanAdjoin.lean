import P.ArithmeticVariants.ExplicitTowerBounds.SubmoduleMatrixCoreCondition
import P.ArithmeticVariants.ExplicitTowerBounds.SubmoduleIdentity

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_3
open Arithmetic.V.GrowthSteps Arithmetic.V.GrowthSteps.VecMulInjectiveIffIsUnitCompEvalTheory
open Fintype (card)

theorem hspanAdjoin : ArithmeticVariantsCondition_68 := by
  intro hSpanGtWithLp F γ σ E _ _ _ _ _ _ _ _ _ s r 𝒮 c y z t₀ germInProof_16 Ω hz mvPowerSeriesPderiv hSubmoduleSpan_2 hspanImpl
  classical
  obtain ⟨β, hβ⟩ := hSpanGtWithLp F E γ (Algebra.adjoin F (y : Set E)) Ω mvPowerSeriesPderiv hSubmoduleSpan_2
  set c' : γ → E := algebraMap F E ∘ c
  let aevalMemSubmodule_2 : Ω × Fin (card σ) → γ → E := fun p k => algebraMap F E (Algebra.trace F E ((p.1 : E) * z p.2 k))
  let f : Ω × Fin (card σ) → σ → E := fun p i => 𝒮.valuationIdentity_9 c' t₀ germInProof_16 (Sum.elim (aevalMemSubmodule_2 p) 0) (.inl i)
  have equationInProof : ∀ b, (fun i => 𝒮.valuationIdentity_9 c' t₀ germInProof_16 (Sum.elim (z b) 0) (.inl i)) ∈
      Submodule.span E (Set.range f) := by
    intro b
    have hzb : z b = ∑ ω : Ω, β ω • aevalMemSubmodule_2 (ω, b) := by
      rw [hβ (z b) fun k => Algebra.subset_adjoin (hz b k)]
      exact (Finset.sum_coe_sort Ω fun ω => β ω • fun k => algebraMap F E (Algebra.trace F E (ω * z b k))).symm
    have hsum : (fun i => 𝒮.valuationIdentity_9 c' t₀ germInProof_16 (Sum.elim (z b) 0) (.inl i)) = ∑ ω : Ω, β ω • f (ω, b) := by
      funext i
      rw [hzb, valuationIdentityIdentity_31]
      simp [f, Finset.sum_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun ω _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(ω, b), rfl⟩)
  obtain ⟨hSubmoduleIdentityCard, hSubmoduleIdentityCard_2⟩ := submoduleIdentity_169 (S := E) (m := card σ) (by simp) f
  refine ⟨fun b => (hSubmoduleIdentityCard b).map fun p => ((p.1 : E), p.2), ?_, ?_⟩
  · intro b p hp
    obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact q.1.2
  · rw [submoduleMembership_25] at hspanImpl ⊢
    intro v
    refine SetLike.le_def.1 (sup_le_sup_left ?_ _) (hspanImpl v)
    refine (Submodule.span_le.2 ?_).trans (hSubmoduleIdentityCard_2.symm.trans ?_).le
    · rintro _ ⟨b, rfl⟩
      exact equationInProof b
    · congr 2
      funext b i
      dsimp only
      cases hSubmoduleIdentityCard b with
      | none =>
        simp only [Option.map_none, Option.elim_none, map_zero, Pi.zero_apply]
        exact (valuationIdentityEqZero_11 𝒮 c' t₀ germInProof_16 _).symm
      | some p => rfl

end Arithmetic.Variants.PointsImpl.HeightTransferCondition_3
