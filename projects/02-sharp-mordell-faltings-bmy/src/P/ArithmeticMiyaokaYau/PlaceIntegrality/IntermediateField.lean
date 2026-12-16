import P.ArithmeticMiyaokaYau.PlaceIntegrality.SchemeFrame

noncomputable section

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting PluricanonicalDegree Polynomial
open SmoothCurve (embeddingInProof IsPullbackSpecCondition CoeffConditionCondition supportLogHeight)
open scoped Classical

namespace intermediateFieldIntermediateField

variable {F K : Type} [Field F] [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] {n : ℕ}
  (C : ComputableIrreducibleCondition F K n)

def intermediateFieldInProof_63 : IntermediateField AlgebraicClosureCarrier K where
  carrier := {x | ∃ Z : Finset AlgebraicClosureCarrier, ∀ γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier, (∀ a ∈ Z, γ a = a) → C.ρ γ x = x}
  mul_mem' := by
    rintro x y ⟨Z, hZImpl⟩ ⟨Z', hZ'⟩
    refine ⟨Z ∪ Z', fun γ hγ => ?_⟩
    rw [map_mul, hZImpl γ fun a ha => hγ a (Finset.mem_union_left _ ha),
      hZ' γ fun a ha => hγ a (Finset.mem_union_right _ ha)]
  add_mem' := by
    rintro x y ⟨Z, hZImpl⟩ ⟨Z', hZ'⟩
    refine ⟨Z ∪ Z', fun γ hγ => ?_⟩
    rw [map_add, hZImpl γ fun a ha => hγ a (Finset.mem_union_left _ ha),
      hZ' γ fun a ha => hγ a (Finset.mem_union_right _ ha)]
  algebraMap_mem' := by
    intro c
    refine ⟨{c}, fun γ hγ => ?_⟩
    rw [C.heightConjectureIffRoot, hγ c (Finset.mem_singleton_self c)]
  inv_mem' := by
    rintro x ⟨Z, hZImpl⟩
    exact ⟨Z, fun γ hγ => by rw [map_inv₀, hZImpl γ hγ]⟩

theorem intermediateFieldEqTop_37 : intermediateFieldInProof_63 C = ⊤ := by
  apply eq_top_iff.2
  rw [← C.finsuppEqAdd.1]
  exact IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨∅, fun γ _ => C.fix γ i⟩)

end intermediateFieldIntermediateField

theorem intermediateFieldIntermediateField : FrameConditionSchemeCondition := by
  intro F K _ _ _ _ _ _ n C S
  have h : ∀ φ ∈ S, ∃ Z : Finset AlgebraicClosureCarrier, ∀ γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier, (∀ a ∈ Z, γ a = a) →
      C.ρ γ φ = φ := by
    intro φ _
    have hφ : φ ∈ intermediateFieldIntermediateField.intermediateFieldInProof_63 C := by
      rw [intermediateFieldIntermediateField.intermediateFieldEqTop_37]; exact IntermediateField.mem_top
    exact hφ
  choose Z hZImpl using h
  refine ⟨S.attach.biUnion fun φ => Z φ.1 φ.2, ?_⟩
  intro E _ _ _ hE φ hφ γ hγ
  apply hZImpl φ hφ γ
  intro a ha
  obtain ⟨c, rfl⟩ := hE a (Finset.mem_biUnion.2 ⟨⟨φ, hφ⟩, Finset.mem_attach _ _, ha⟩)
  exact hγ c

end Arithmetic.Parshin.ConeFintypeDecEqLabelData
