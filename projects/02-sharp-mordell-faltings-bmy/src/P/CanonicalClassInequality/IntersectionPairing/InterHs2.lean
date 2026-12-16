import P.CanonicalClassInequality.NodalReduction.Sub
import P.CanonicalClassInequality.NodalReduction.ScaleFrame

noncomputable section

namespace Arithmetic.Parshin.Inter

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] [Fintype κ] {t : Ω}

omit [Fintype ι] in
theorem ElimCondition_2.mono {Φ Φ' : Finset F} {s : ι → F} (h : ElimCondition_2 Φ s) (hΦ : Φ ⊆ Φ') : ElimCondition_2 Φ' s :=
  ⟨h.1, fun i j => hΦ (h.2 i j)⟩

theorem laLeOne {s : ι → F} (hs : s ≠ 0) : ∃ Φ, ElimCondition_2 Φ s :=
  ⟨Finset.univ.image fun p : ι × ι => s p.1 / s p.2, hs,
    fun i j => Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩⟩

theorem existsElimCondition {s : ι → F} {s' : κ → F} (hs : s ≠ 0) (hs' : s' ≠ 0) : ∃ Φ, ElimCondition_2 Φ s ∧ ElimCondition_2 Φ s' := by
  obtain ⟨Φ, h⟩ := laLeOne hs
  obtain ⟨Φ', h'⟩ := laLeOne hs'
  exact ⟨Φ ∪ Φ', h.mono Finset.subset_union_left, h'.mono Finset.subset_union_right⟩

theorem ValuationCondition.mono {Φ Φ' : Finset F} {s : ι → F} {σ : F} (h : ValuationCondition L t Φ' s σ) (hΦ : Φ ⊆ Φ') : ValuationCondition L t Φ s σ :=
  ⟨h.1, h.2.1, fun b => let ⟨S, M, r, h₁, h₂, h₃⟩ := h.2.2 b; ⟨S, M, r, h₁, h₂.mono hΦ, h₃⟩⟩

variable {K : Type} [Field K] [Algebra Ω K] {x : K} {B : IsPrimeTrdegCondition K →ₗ[ℚ] IsPrimeTrdegCondition K →ₗ[ℚ] ℝ}

theorem univIdentity_7 {s : ι → K} (hs : s ≠ 0) : ∃ T : EvenAevalIdentityValuationData K, T.1 = Finset.univ.image s ∧ idealInclusion s = Finsupp.single T 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  have h : ∃ a ∈ Finset.univ.image s, a ≠ 0 := ⟨s i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hi⟩
  exact ⟨⟨_, h⟩, rfl, dif_pos h⟩

omit [Fintype ι] in
theorem valueNeZero_120 {F' : Type} [Field F'] (j : F →+* F') {s : ι → F} (hs : s ≠ 0) : j ∘ s ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  exact Function.ne_iff.2 ⟨i, (map_ne_zero j).2 hi⟩

theorem IsFormImpl.ackBound (h : IsFormImpl L t x B) (C : Sub Ω x) {s : ι → C.F} {s' : κ → C.F} {Φ : Finset C.F} {σ : C.F}
    (hs : ElimCondition_2 Φ s) (hs' : ElimCondition_2 Φ s') (hσ : ValuationCondition L t Φ s σ) : finrank Ω⟮C.y⟯ C.F *
      B (idealInclusion (algebraMap C.F K ∘ s')) (idealInclusion (algebraMap C.F K ∘ s)) = Inter.ackBound L t s' s σ := by
  obtain ⟨T, hT, e⟩ := univIdentity_7 (valueNeZero_120 (algebraMap C.F K) hs.1)
  obtain ⟨T', hT', e'⟩ := univIdentity_7 (valueNeZero_120 (algebraMap C.F K) hs'.1)
  rw [e, e']
  exact h T' T C ι κ s s' Φ σ hT.symm hT'.symm hs hs' hσ

end Arithmetic.Parshin.Inter
