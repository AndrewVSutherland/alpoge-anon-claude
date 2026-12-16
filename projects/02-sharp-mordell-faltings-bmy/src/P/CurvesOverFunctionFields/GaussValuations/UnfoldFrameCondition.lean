import P.CurvesOverFunctionFields.GaussValuations.FoundationsLemmas
import P.CurvesOverFunctionFields.GaussValuations.DetLogIff

noncomputable section

namespace Arithmetic.Parshin.Val

open FunctionFieldCurves HspecMapAlgebraMapTheory
open scoped Classical

theorem unfoldFrameCondition : ValuationConditionCondition_22 := by
  intro hC hO
  unfold FrameConditionSubmoduleCondition FrameCondition_7
  intro k K _ _ _ _ X s b hb η hη
  obtain ⟨htrImpl, -, -, hfin, hordImpl⟩ := hO k K X s b hb
  let F : k → Finset (PlaceImpl k K) := fun c => (hfin c).toFinset
  have hmem : ∀ c P, P ∈ F c ↔ P ∈ detLogIff X c := fun c P => (hfin c).mem_toFinset
  have hrs : ∀ c (f : K), (∑ᶠ (y : PlaceImpl k K) (_ : y.oneLeFinrank 1 (X.x - algebraMap k K c)), X.finrankBound y f) =
      ∑ P ∈ F c, X.finrankBound P f := fun c f => finsum_mem_eq_finite_toFinset_sum (fun y => X.finrankBound y f) (hfin c)
  have hHrIdentity : ∀ i, submoduleInProof_2 X (b i) η = ∑ P ∈ F (b i), X.finrankBound P η := fun i => hrs (b i) η
  have hdisj : ∀ i j, i ≠ j → Disjoint (F (b i)) (F (b j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro P hi hj
    rw [hmem] at hi hj
    exact hij (hb.inj ((((hordImpl P).2 _ hi).2.1).symm.trans ((hordImpl P).2 _ hj).2.1))
  let U : Finset (PlaceImpl k K) := Finset.univ.biUnion fun i => F (b i)
  have hU : ∀ f : K, ∑ P ∈ U, X.finrankBound P f = ∑ i, ∑ P ∈ F (b i), X.finrankBound P f :=
    fun f => Finset.sum_biUnion fun i _ j _ hij => hdisj i j hij
  have hFinsumMemEqFiniteToFinsetSum : ∀ P, P ∉ U → ∀ i, P ∉ detLogIff X (b i) := fun P hP i hi =>
    hP (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hmem _ _).mpr hi⟩)
  refine ⟨?_, ?_⟩
  · have h0 := finrankBoundEqZero_2 hC X η U fun P hP => finrankBoundEqZero X b hC hO hb hη P (hFinsumMemEqFiniteToFinsetSum P hP)
    rw [hU] at h0
    rw [Finset.sum_congr rfl fun i _ => hHrIdentity i]
    exact h0
  · intro c hc
    have hcF : ∀ i, Disjoint (F c) (F (b i)) := by
      intro i
      rw [Finset.disjoint_left]
      intro P h1 h2
      rw [hmem] at h1 h2
      exact hc ⟨i, (((hordImpl P).2 _ h2).2.1).symm.trans ((hordImpl P).2 _ h1).2.1⟩
    have hdU : Disjoint (F c) U := by
      rw [Finset.disjoint_biUnion_right]
      exact fun i _ => hcF i
    have h0 := finrankBoundEqZero_2 hC X (η / (X.x - algebraMap k K c)) (F c ∪ U) fun P hP => by
      rw [Finset.mem_union, not_or] at hP
      exact finrankBoundEqZero_3 X b hC hO hb hη c P (fun h => hP.1 ((hmem _ _).mpr h)) (hFinsumMemEqFiniteToFinsetSum P hP.2)
    rw [Finset.sum_union hdU, hU] at h0
    have h1 : ∑ P ∈ F c, X.finrankBound P (η / (X.x - algebraMap k K c)) = ∑ P ∈ F c, P.val η :=
      Finset.sum_congr rfl fun P hP => finrankBoundIdentity_40 X b hC hO hb hη c hc P ((hmem _ _).mp hP)
    have h2 : ∀ i, ∑ P ∈ F (b i), X.finrankBound P (η / (X.x - algebraMap k K c)) =
        submoduleInProof_2 X (b i) η / (b i - c) := by
      intro i
      rw [hHrIdentity i, Finset.sum_div]
      exact Finset.sum_congr rfl fun P hP =>
        finrankBoundIdentity_37 X b hC hO hb hη c i (fun h => hc ⟨i, h.symm⟩) P ((hmem _ _).mp hP)
    rw [h1, Finset.sum_congr rfl fun i _ => h2 i] at h0
    have hvImpl : (∑ᶠ (y : PlaceImpl k K) (_ : y.oneLeFinrank 1 (X.x - algebraMap k K c)), y.val η) =
        ∑ P ∈ F c, P.val η := finsum_mem_eq_finite_toFinset_sum (fun y : PlaceImpl k K => y.val η) (hfin c)
    have hneg : ∀ i, submoduleInProof_2 X (b i) η / (c - b i) = -(submoduleInProof_2 X (b i) η / (b i - c)) := fun i => by
      rw [← neg_sub, div_neg]
    rw [hvImpl, Finset.sum_congr rfl fun i _ => hneg i, Finset.sum_neg_distrib]
    linear_combination h0

end Arithmetic.Parshin.Val
