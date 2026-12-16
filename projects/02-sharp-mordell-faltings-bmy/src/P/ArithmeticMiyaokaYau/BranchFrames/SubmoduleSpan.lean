import P.ArithmeticMiyaokaYau.BranchFrames.Tangent2
import P.ArithmeticMiyaokaYau.BranchFrames.Box

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem algebraMapEqZero_2 (hp : PluricanonicalDegree.NumberFieldPlaceCondition) (Z : Finset AlgebraicClosureCarrier) : ∃ (E : Type) (_ : Field E) (_ : NumberField E)
    (_ : Algebra E AlgebraicClosureCarrier) (_ : Ext E), (0 : ℝ) < finrank ℚ E ∧ ∀ a ∈ Z, subalgebraInProof E a := by
  obtain ⟨E, _, _, _, -, h⟩ := (hp.plain ℚ).2.1 Z
  obtain ⟨T, -⟩ := hp.ext E
  exact ⟨E, _, inferInstance, _, T, by exact_mod_cast finrank_pos, h⟩

theorem logLeMax_3 {κ : Type} [Fintype κ] (x : κ → ℝ) :
    Real.log (max 1 (⨆ t, x t)) ≤ ∑ t, Real.log (max 1 (x t)) := by
  have h0 (t) : 0 ≤ Real.log (max 1 (x t)) := Real.log_nonneg (le_max_left _ _)
  cases isEmpty_or_nonempty κ
  · simp
  · obtain ⟨t, ht⟩ := exists_eq_ciSup_of_finite (f := x)
    rw [← ht]
    exact Finset.single_le_sum (fun t _ => h0 t) (Finset.mem_univ t)

theorem logEqFinrank_7 (hp : PluricanonicalDegree.NumberFieldPlaceCondition) {E : Type} [Field E] [NumberField E] [Algebra E AlgebraicClosureCarrier] (T : Ext E) {c : AlgebraicClosureCarrier}
    (hc : subalgebraInProof E c) : submonoidAbsoluteValue T (fun v => Real.log (max 1 (v c))) ∧
      T.disjointUnionImpl (fun v => Real.log (max 1 (v c))) = finrank ℚ E * ht ![c] := by
  simpa [submonoidAbsoluteValue] using (hp.sum E T (Fin 1) ![c] fun i => by simpa using hc).2

theorem submoduleSpanInProof : FamIndepCondition_2 := by
  intro hp injectiveIdentity κ _ a h ha
  obtain ⟨E, _, _, _, T, hE, hZImpl⟩ := algebraMapEqZero_2 hp (Finset.univ.image a)
  have hi (t) : subalgebraInProof E (a t) := hZImpl _ (Finset.mem_image_of_mem a (Finset.mem_univ t))
  obtain ⟨-, s1, -, s2, -⟩ := injectiveIdentity E T
  obtain ⟨a1, a2⟩ := (hp.sum E T κ a hi).2
  replace a1 : submonoidAbsoluteValue T fun v => Real.log (max 1 (⨆ i, v (a i))) := a1
  obtain ⟨b1Impl, b2Impl⟩ := s2 κ _ fun t => (logEqFinrank_7 hp T (hi t)).1
  have := (s1 _ _ a1 b1Impl).2.2 0 (fun v => by simpa using logLeMax_3 _) fun v => logLeMax_3 _
  rw [a2, b2Impl, mul_zero, add_zero, Finset.sum_congr rfl fun t _ => (logEqFinrank_7 hp T (hi t)).2, ← Finset.mul_sum] at this
  refine (le_of_mul_le_mul_left this hE).trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ _ h fun t _ => ha t

end Arithmetic.Parshin.DataImpl
