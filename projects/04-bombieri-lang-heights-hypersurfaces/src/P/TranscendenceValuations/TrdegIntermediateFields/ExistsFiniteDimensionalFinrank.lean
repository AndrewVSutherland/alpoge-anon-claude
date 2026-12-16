import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.TrdegIntermediateFields.TyMvPowerSeries

set_option autoImplicit false
noncomputable section
namespace UniformPoints.ProdMonomialXPowEqTheory.C
open Set MvPowerSeries UniformBounds
theorem existsFiniteDimensionalFinrank (aevalIdentity_6 : UniformBounds.AlgebrCondition) : UniformPoints.C.IsAlgClosedCharZeroCondition_8 := by
  intro k K _ _ _ _ fg σ _ _ f D isHomogeneousIdentity N V θ valueNeZero_6 h
  obtain ⟨⟨τ, ty⟩, e⟩ := aevalIdentity_6.1 k K fg σ f D isHomogeneousIdentity
  generalize hU : Submodule.span k (insert 1 (range f)) = U at h
  have x : ∀ i, (X i : MvPowerSeries σ K) ∈ mvPowerSeries_2 τ (U : Set K) := fun i => by
    have := EssFiniteTypeIffFgTopIffTheory.equivFinRangeSubsetIffMem (τ := τ) (S := (U : Set K)) (u := ![1, f i]) (Fin.forall_fin_two.2 ⟨hU.le (Submodule.subset_span (.inl rfl)), hU.le (Submodule.subset_span (.inr ⟨i, rfl⟩))⟩) ![f i, -1]
    simpa [freeAlgebraLePow, e τ ty] using this
  have p : ∀ s : Finset σ, (∏ i ∈ s, X i : MvPowerSeries σ K) ∈ mvPowerSeries_2 τ ((U ^ s.card :) : Set K) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact EssFiniteTypeIffFgTopIffTheory.powMembership_7 (EssFiniteTypeIffFgTopIffTheory.mvPowerSeriesMem U.zero_mem) 0
    | insert i s n ih =>
      rw [Finset.prod_insert n, Finset.card_insert_of_notMem n, _root_.pow_succ, _root_.mul_comm (X i)]
      exact EssFiniteTypeIffFgTopIffTheory.mulMembership_3 ih (x i)
  have q := EssFiniteTypeIffFgTopIffTheory.powMembership_7 (p Finset.univ) N
  rw [← _root_.pow_mul, ← Finset.prod_pow] at q
  simp only [X_pow_eq, prod_monomial, Finset.prod_const_one] at q
  obtain ⟨n, u, c, m, q⟩ := q
  have r : freeAlgebraLePow τ (fun j => θ * u j) c = C θ * monomial (∑ i, Finsupp.single i N) 1 := by
    rw [q]
    simp only [freeAlgebraLePow, _root_.map_mul, Finset.mul_sum, _root_.mul_assoc]
  refine ⟨σ, inferInstance, inferInstance, f, D, τ, fun _ => 1, ∑ i, Finsupp.single i N, ty, fun i => ⟨one_pos, by simp [Finsupp.single_apply]⟩, freeAlgebraLePow τ (fun j => θ * u j) c, EssFiniteTypeIffFgTopIffTheory.equivFinRangeSubsetIffMem (fun j => h _ (m ⟨j, rfl⟩)) c, ?_, fun γ n z => (z ?_).elim⟩
  · rwa [r, coeff_C_mul, coeff_monomial_same, _root_.mul_one]
  · rw [r, coeff_C_mul, coeff_monomial_ne n, mul_zero]
end UniformPoints.ProdMonomialXPowEqTheory.C
