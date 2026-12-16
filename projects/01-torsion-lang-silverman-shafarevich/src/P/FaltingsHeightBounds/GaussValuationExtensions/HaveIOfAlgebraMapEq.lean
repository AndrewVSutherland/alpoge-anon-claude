module
public import P.FaltingsHeightBounds.GoodReduction.HuHcardIdentity
public import P.FaltingsHeightBounds.GaussValuationExtensions.AlgebraMapEqFinrank

noncomputable section
namespace Arithmetic.AbelianHeights.Neron
open NumberField Module

public theorem haveIOfAlgebraMapEq : NumberFieldTopFormModelCondition := by
  intro g K L E E' _ _ _ _ _ _ _ _ _ ψ m m' hC hx hf hs
  classical
  haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hform : ∀ (L'' E'' : Type) [Field L''] [Field E''] [Algebra L'' E''] [Algebra E E'']
      [Algebra E' E''], (algebraMap E' E'').comp ψ = algebraMap E E'' →
        m'.algebraMapCoeff L'' E'' = m.algebraMapCoeff L'' E'' := by
    intro L'' E'' _ _ _ _ _ h
    have h' : ∀ e, algebraMap E' E'' (ψ e) = algebraMap E E'' e := fun e => congrArg (· e) h
    simp only [TopFormModel.algebraMapCoeff, hf, hx, h']
  have hdesc : ∀ (L₁ : Type) [Field L₁] [NumberField L₁] (a' : L →+* L₁) (L'' E'' : Type) [Field L'']
      [NumberField L''] [Field E''] [Algebra L'' E''] [Algebra E E''] (b : L₁ →+* L''),
      IsCompositum (b.comp (a'.comp (algebraMap K L))) (algebraMap K E) (algebraMap L'' E'')
        (algebraMap E E'') → ∃ f : E' →+* E'', f.comp ψ = algebraMap E E'' ∧
          IsCompositum (b.comp a') (algebraMap L E') (algebraMap L'' E'') f := by
    intro L₁ _ _ a' L'' E'' _ _ _ _ _ b hc
    have hj : letI := (b.comp a').toAlgebra; FiniteDimensional L L'' := by
      letI := (b.comp a').toAlgebra
      haveI : IsScalarTower ℚ L L'' := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
      exact Module.Finite.of_restrictScalars_finite ℚ L L''
    exact NumberFieldTopFormModelCondition.huHcardIdentity_3 (b.comp a') (algebraMap L'' E'') (algebraMap E E'') hC hc hj
  have hdownImpl : ∀ (P Q : ∀ (L'' : Type) [Field L''] [NumberField L''], Set L'' → Prop),
      (∀ (L'' : Type) [Field L''] [NumberField L''] (s : Set L''), P L'' s → Q L'' s) →
      Eventually L E' (fun L'' E'' _ _ _ _ _ =>
        P L'' (smoothMultipliers L'' (𝓞 L'') (m'.algebraMapCoeff L'' E''))) →
      Eventually K E (fun L'' E'' _ _ _ _ _ =>
        Q L'' (smoothMultipliers L'' (𝓞 L'') (m.algebraMapCoeff L'' E''))) := by
    rintro P Q hPQ ⟨L₁, _, _, a', h⟩
    refine ⟨L₁, inferInstance, inferInstance, a'.comp (algebraMap K L), ?_⟩
    intro L'' E'' _ _ _ _ _ b hc
    obtain ⟨f, hUnionIdentity_2, hf'⟩ := hdesc L₁ a' L'' E'' b hc
    letI : Algebra E' E'' := f.toAlgebra
    have := h L'' E'' b hf'
    beta_reduce at this
    rw [hform L'' E'' hUnionIdentity_2] at this
    exact hPQ _ _ this
  have hupImpl : ∀ (P : ∀ (L'' : Type) [Field L''] [NumberField L''], Set L'' → Prop),
      Eventually K E (fun L'' E'' _ _ _ _ _ =>
        P L'' (smoothMultipliers L'' (𝓞 L'') (m.algebraMapCoeff L'' E''))) →
      Eventually L E' (fun L'' E'' _ _ _ _ _ =>
        P L'' (smoothMultipliers L'' (𝓞 L'') (m'.algebraMapCoeff L'' E''))) := by
    rintro P ⟨L₁, _, _, a, h⟩
    obtain ⟨L₂, _, _, i, i₁, hi⟩ := NumberFieldTopFormModelCondition.polynomialNeNum (K := K) (L := L) a
    refine ⟨L₂, inferInstance, inferInstance, i, ?_⟩
    intro L'' E'' _ _ _ _ _ b hc
    letI : Algebra E E'' := ((algebraMap E' E'').comp ψ).toAlgebra
    have hc' : IsCompositum ((b.comp i₁).comp a) (algebraMap K E) (algebraMap L'' E'')
        (algebraMap E E'') := by
      have := NumberFieldTopFormModelCondition.isCompositumC hC hc
      rw [RingHom.comp_assoc, hi, ← RingHom.comp_assoc] at this
      exact this
    have := h L'' E'' (b.comp i₁) hc'
    beta_reduce at this ⊢
    rw [← hform L'' E'' rfl] at this
    exact this
  have hdegImpl : ∀ (L'' : Type) [Field L''] [NumberField L''] (s : Set L'') (H : ℝ),
      DegreeBelowInProof m' s H ↔ DegreeBelowInProof m s H := by
    intro L'' _ _ s H
    have hExpBound_8 : (∑ t : L →+* ℂ, Real.log (m'.eNNReal t).toReal / 2) / finrank ℚ L =
        (∑ t : K →+* ℂ, Real.log (m.eNNReal t).toReal / 2) / finrank ℚ K := by
      simp only [hs]
      exact NumberFieldTopFormModelCondition.algebraMapEqFinrank_3 fun t => Real.log (m.eNNReal t).toReal / 2
    unfold DegreeBelowInProof
    rw [hExpBound_8]
  exact ⟨⟨fun h => hdownImpl (fun _ _ _ s => ∃ c ∈ s, c ≠ 0) (fun _ _ _ s => ∃ c ∈ s, c ≠ 0)
      (fun _ _ _ _ h => h) h, fun h => hupImpl (fun _ _ _ s => ∃ c ∈ s, c ≠ 0) h⟩,
    fun H h => hdownImpl (fun _ _ _ s => DegreeBelowInProof m' s H) (fun _ _ _ s => DegreeBelowInProof m s H)
      (fun L'' _ _ s h => (hdegImpl L'' s H).1 h) h⟩

end Arithmetic.AbelianHeights.Neron
