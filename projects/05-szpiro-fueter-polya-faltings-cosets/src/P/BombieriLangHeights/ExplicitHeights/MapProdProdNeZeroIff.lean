module
public import P.DiophantineApplications.AbcStatementSettings.PairIsAlgebraicCondition2

@[expose] public section

namespace Arithmetic.V.BoundedDegreeImpl

open AbcStatement MvPolynomial

theorem aevalMembership_20 (P : Pair) (g p : MvPolynomial (Fin (P.M + 1)) ℚ) : aeval P.x p ∈ P.localizationAwayMap g := by
  have hp : aeval P.x p ∈ Algebra.adjoin ℚ (Set.range P.x) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p, rfl⟩
  exact Algebra.adjoin_mono (Set.subset_insert _ _) hp

theorem yEqFinsupp (P : Pair) (a : P.K) :
    ∃ p q : MvPolynomial (Fin (P.M + 1)) ℚ, aeval P.x q ≠ 0 ∧ a = aeval P.x p / aeval P.x q := by
  have ha : a ∈ IntermediateField.adjoin ℚ (Set.range P.x) := by
    rw [P.hIntermediateFieldEqTop]
    exact IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := (IntermediateField.mem_adjoin_iff_div).1 ha
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨p, rfl⟩ := hr
  obtain ⟨q, rfl⟩ := hs
  by_cases hq : aeval P.x q = (0 : P.K)
  · exact ⟨0, 1, by simp, by simp [hq]⟩
  · exact ⟨p, q, hq, rfl⟩

theorem mapProdProdNeZeroIff_2 : PairSubalgebraCondition_2 := by
  classical
  intro P A hA
  obtain ⟨t, rfl⟩ := hA
  choose p q hq hpq using yEqFinsupp P
  refine ⟨∏ a ∈ t, q a, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => hq a
  · refine Algebra.adjoin_le fun a ha => ?_
    have hg : aeval P.x (∏ b ∈ t, q b) = aeval P.x (q a) * aeval P.x (∏ b ∈ t.erase a, q b) := by
      rw [← map_mul, Finset.mul_prod_erase t q ha]
    have hNeInProof : aeval P.x (∏ b ∈ t.erase a, q b) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun b _ => hq b
    have key : a = aeval P.x (p a) * aeval P.x (∏ b ∈ t.erase a, q b) * (aeval P.x (∏ b ∈ t, q b))⁻¹ := by
      rw [hg]
      conv_lhs => rw [hpq a]
      field_simp [hq a, hNeInProof]
    rw [key]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (aevalMembership_20 P _ _) (aevalMembership_20 P _ _))
      (P.algebraMapMembership_7 _)

end Arithmetic.V.BoundedDegreeImpl
