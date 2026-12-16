import P.TranscendenceValuations.DerivativeValuationBounds.RelativeInequalityAt
import P.TranscendenceValuations.DerivativeValuationBounds.IsIntegralClosureWfDvdMonoid

set_option autoImplicit false
namespace UniformBounds.DivMonomialAddModMonomialSingleMemTheory
open IntermediateField Set

theorem existsMvPolynomialTotalDegree (natDegreeBound : UniformBounds.UpdateSubringCondition) : UniformBounds.IsIntegralComapCondition := by
  intro k K _ _ _ _ fg σ _ _ O u i d
  obtain ⟨⟨comapInProof, pMemIdeal⟩, m, -⟩ := natDegreeBound k K fg σ O u i d
  have := d.1.isAlgebraic_field
  have := fg_top_iff.1 fg
  have := Algebra.EssFiniteType.of_comp k (adjoin k (range u)) K
  have : Module.Finite (adjoin k (range u)) K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : CharZero (adjoin k (range u)) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have u0 := d.1.1.ne_zero i
  obtain ⟨⟨h, h1, h2, h3⟩, b⟩ := top (F := adjoin k (range u)) O (fun n z => by
    have := d.2.2 (MvPolynomial.C n) (MvPolynomial.C_ne_zero.2 (Nat.cast_ne_zero.2 z)) (by rw [MvPolynomial.vars_C]; exact Finset.notMem_empty i)
    rwa [MvPolynomial.aeval_C, map_natCast] at this) (u := ⟨u i, subset_adjoin _ _ ⟨i, rfl⟩⟩) (fun t => u0 (congrArg Subtype.val t)) d.2.1
  refine ⟨⟨h, h1, h2, fun O' d' => h3 O' ?_ d'.2.1⟩, fun un => b un.2.2⟩
  rintro ⟨a, t⟩ (o : a ∈ O)
  show a ∈ O'
  obtain ⟨⟨-, hOverIdentity⟩, m', -⟩ := natDegreeBound k K fg σ O' u i d'
  obtain ⟨A, B, rfl⟩ := (mem_adjoin_range_iff k u a).1 t
  by_cases a0 : A = 0
  · simp [a0]
  by_cases b0Impl : B = 0
  · simp [b0Impl]
  obtain ⟨p, hp⟩ := valuationIdentity u i a0
  obtain ⟨q, hq⟩ := valuationIdentity u i b0Impl
  have z := zero_lt_iff.2 ((map_ne_zero O.valuation).2 u0)
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀] at o ⊢
  rw [hp O pMemIdeal m d.2.1 d.2.2, hq O pMemIdeal m d.2.1 d.2.2, div_le_one₀ (pow_pos z _), pow_le_pow_iff_right_of_lt_one₀ z d.2.1] at o
  rw [hp O' hOverIdentity m' d'.2.1 d'.2.2, hq O' hOverIdentity m' d'.2.1 d'.2.2]
  exact div_le_one_of_le₀ (pow_le_pow_right_of_le_one' d'.2.1.le o) zero_le

end UniformBounds.DivMonomialAddModMonomialSingleMemTheory
