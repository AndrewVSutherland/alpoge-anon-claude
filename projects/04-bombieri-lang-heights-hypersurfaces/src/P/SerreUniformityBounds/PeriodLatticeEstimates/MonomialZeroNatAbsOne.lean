module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CorollariesCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory

open MvPolynomial Finset

private lemma computableGtEqCoeff {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (hs : P.support ⊆ s) : computableGt_3 P = ∑ m ∈ s, (P.coeff m).natAbs := by
  unfold computableGt_3
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm, Int.natAbs_zero]

private lemma computableGtEqZero {σ : Type} : computableGt_3 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [computableGt_3]

private lemma computableGtBound_10 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    computableGt_3 (P + Q) ≤ computableGt_3 P + computableGt_3 Q := by
  classical
  rw [computableGtEqCoeff (P + Q) (P.support ∪ Q.support) support_add,
    computableGtEqCoeff P _ subset_union_left,
    computableGtEqCoeff Q _ subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private lemma computableGtBound_8 {σ ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    computableGt_3 (∑ i ∈ s, P i) ≤ ∑ i ∈ s, computableGt_3 (P i) :=
  Finset.le_sum_of_subadditive computableGt_3 computableGtEqZero.le computableGtBound_10 s P

private lemma computableGtEqNatAbs {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    computableGt_3 (monomial m c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · subst hc
    simp [computableGt_3]
  · simp [computableGt_3, support_monomial, hc, coeff_monomial]

private lemma computableGtBound_9 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    computableGt_3 (P * Q) ≤ computableGt_3 P * computableGt_3 Q := by
  classical
  have hPQ : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [monomial_mul_monomial]
  rw [hPQ]
  refine (computableGtBound_8 _ _).trans ?_
  calc ∑ a ∈ P.support, computableGt_3 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs := by
        refine Finset.sum_le_sum fun a _ => (computableGtBound_8 _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [computableGtEqNatAbs, Int.natAbs_mul]
    _ = computableGt_3 P * computableGt_3 Q := by
        rw [computableGt_3, computableGt_3, Finset.sum_mul_sum]

private lemma computableGtBound_7 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    computableGt_3 (rename f P) ≤ computableGt_3 P := by
  classical
  have hP : rename f P = ∑ a ∈ P.support, monomial (Finsupp.mapDomain f a) (P.coeff a) := by
    conv_lhs => rw [P.as_sum]
    simp_rw [map_sum, rename_monomial]
  rw [hP]
  refine (computableGtBound_8 _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [computableGtEqNatAbs]

theorem monomialZeroNatAbsOne : PrimesSubNormFinrankData := by
  intro σ τ f
  refine ⟨fun ι s P => computableGtBound_8 s P, computableGtBound_9, computableGtBound_7 f, fun c => ?_, fun i => ?_⟩
  · rw [← monomial_zero', computableGtEqNatAbs]
  · rw [X, computableGtEqNatAbs, Int.natAbs_one]

end Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory
