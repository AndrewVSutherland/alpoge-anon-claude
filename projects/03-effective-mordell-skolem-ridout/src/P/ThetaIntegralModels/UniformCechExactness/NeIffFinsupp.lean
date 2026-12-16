module
public import P.ThetaIntegralModels.UniformCechExactness.ArithmeticAbelianHeightsCondition2

public section

namespace Arithmetic.AbelianHeights.UniformCechExactness

variable {ι B κ : Type*}

private lemma vertexNotMemInsert [Fintype ι] [LinearOrder ι] [CommRing B]
    {vertex : (ι → ℤ) → ι} {c : Finset ι → κ → addMonoidAlgebra_2 ι B} {K : Finset ι} {l : κ}
    {a : ι → ℤ} (ha : a ∈ (addMonoidAlgebraOfCoeff vertex c K l).coeff.support) :
    vertex a ∉ K ∧ a ∈ (c (insert (vertex a) K) l).coeff.support := by
  rw [Finsupp.mem_support_iff] at ha ⊢
  simp only [addMonoidAlgebraOfCoeff, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.onFinset_apply] at ha
  by_cases hvImpl : vertex a ∈ K
  · simp [hvImpl] at ha
  · exact ⟨hvImpl, fun h0 => ha (by simp [hvImpl, h0])⟩

private lemma vertexNonneg (i₀ : ι) {a : ι → ℤ} (h : ∃ i, 0 ≤ a i) :
    0 ≤ a (vertexInProof i₀ a) := by
  simpa [vertexInProof, h] using h.choose_spec

theorem neIffFinsupp : LinearOrderCoeffCondition := by
  intro ι B κ _ _ _ i₀ n μ c hc hμ hneg
  refine ⟨⟨fun K hK => ?_, fun K l a ha i hi => ?_⟩, fun K l a ha => ?_⟩
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 hK
    obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.2 (AddMonoidAlgebra.coeff_eq_zero.not.2 hl)
    obtain ⟨hvImpl, ha⟩ := vertexNotMemInsert ha
    have hcard := hc.card_eq (insert (vertexInProof i₀ a) K) fun h0 => by simp [h0] at ha
    rw [Finset.card_insert_of_notMem hvImpl] at hcard
    omega
  · obtain ⟨-, ha⟩ := vertexNotMemInsert ha
    by_cases hiv : i = vertexInProof i₀ a
    · exact hiv ▸ vertexNonneg i₀ (hneg _ l a ha)
    · exact hc.renamingZIdentity _ l a ha i (by simp [hiv, hi])
  · exact hμ _ l a (vertexNotMemInsert ha).2

end Arithmetic.AbelianHeights.UniformCechExactness
