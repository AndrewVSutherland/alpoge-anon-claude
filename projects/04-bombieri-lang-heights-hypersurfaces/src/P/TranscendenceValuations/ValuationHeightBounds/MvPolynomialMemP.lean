import P.TranscendenceValuations.ValuationHeightBounds.OverAlgebraicClosure
import P.TranscendenceValuations.ValuationHeightBounds.ValuationDrop
set_option autoImplicit false
namespace UniformPoints.ValueGroupValuationLeOneIffTheory
open Set

theorem heightLogHeight {K ι : Type} [Field K] [Fintype ι] {b : ι → K} {O : ValuationSubring K} {γ : O.ValueGroup} : UniformBounds.ht b O ≤ γ ↔ 1 ≤ γ ∧ ∀ i, O.valuation (b i) ≤ γ :=
  max_le_iff.trans (and_congr_right' (Finset.sup_le_iff.trans ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩))

theorem mvPolynomialMemP : UniformPoints.CardAlgebraicIndependentCondition := by
  intro k K _ _ _ _ ι _ ξ
  obtain ⟨n, l, y, a1, a2, a3⟩ := valuationBound_63 (k := k) ξ
  refine ⟨n, l, y, a1, a2, fun O hO => ?_, fun i => int _ _ fun O h => (O.valuation_le_one_iff _).1 (a3 O (fun a => h _ (Subalgebra.algebraMap_mem _ a)) 1 le_rfl
    (fun j => (O.valuation_le_one_iff _).2 (h _ (Algebra.subset_adjoin ⟨j, rfl⟩))) i)⟩
  have b1Impl := (heightLogHeight (b := ξ) (O := O)).1 le_rfl
  have b2Impl := (heightLogHeight (b := y) (O := O)).1 le_rfl
  exact le_antisymm (heightLogHeight.2 ⟨b2Impl.1, a3 O hO _ b2Impl.1 b2Impl.2⟩) (heightLogHeight.2 ⟨b1Impl.1, fun j => valuationBound_58 O hO b1Impl.2 (a2 j)⟩)

end UniformPoints.ValueGroupValuationLeOneIffTheory
