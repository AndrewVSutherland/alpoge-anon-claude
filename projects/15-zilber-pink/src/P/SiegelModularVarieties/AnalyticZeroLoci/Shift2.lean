import P.SiegelModularVarieties.AnalyticZeroLoci.ExistsRatNearIsAlgebraicRat
import P.SiegelModularVarieties.AnalyticZeroLoci.SynthInstanceEval

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z.LtAckRightIdLeIterateOfIdLeTheory
open MvPolynomial PureShimuraBounds.K AckLeAckLtAckRightTheory PureShimura PureShimura.Z PureShimura.H
open SiegelModularVarieties.F (AlgebraicNumbersImpl idealMvPolynomial_5)
open scoped Classical

theorem shift {B : Type} [CommRing B] [Nontrivial B] {Q : Polynomial B} (m : Q.Monic) {N : ℕ} (l : Q.natDegree ≤ N) (f : B →+* ℂ) {z : ℂ}
    (h : Q.eval₂ f z = 0) : z ^ N + ∑ i : Fin N, f ((Q * Polynomial.X ^ (N - Q.natDegree)).coeff i) * z ^ i.1 = 0 := by
  have m' := m.mul (Polynomial.monic_X_pow (N - Q.natDegree))
  have d : (Q * Polynomial.X ^ (N - Q.natDegree)).natDegree = N := by
    rw [m.natDegree_mul (Polynomial.monic_X_pow _), Polynomial.natDegree_X_pow, Nat.add_sub_cancel' l]
  have : (Q * Polynomial.X ^ (N - Q.natDegree)).eval₂ f z = 0 := by rw [Polynomial.eval₂_mul, h, zero_mul]
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m'.coeff_natDegree, d, map_one, one_mul, add_comm, Finset.sum_range] at this
  exact this
attribute [local irreducible] A
theorem uniformPoints_26 (f1 : SiegelModularVarieties.F.colIdentityMemValuationSubring) (pIdentityContainsSpecialLinear : TotalDegreeSubringCondition) (factorialBoundPre : AlgebraicNumbersIdealCondition) : MvPolynomialCardCondition_35 := fun s κ _ η I R o n pre τ _ a b g S hτ ha hb ne h => by
  have pr := (f1 κ AlgebraicNumbersImpl η).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have v : ElimCardValuationSubringCondition (A 12 R) fun y => y ∈ Yv η := wittVectorAddSubmonoid (zeroLocusGt_2 (logLePow_3 o (rBound_3 11 R)) (n.trans (rBound_3 11 R)) (factorialBoundPre s κ η I R o n pre)) (addEqAck 11 R).ge
  have l := rBound_3 1 R
  have l' := rBound_3 21 R
  choose Q q1Impl q2Impl q3Impl using fun t => (h t).2.elim fun Q => pIdentityContainsSpecialLinear s κ η I (A 1 R) (logLePow_3 o l) (n.trans l) (pre.mono l) (a * g t) b (S t) Q
    ((totalDegree_mul _ _).trans ((add_le_add ha (h t).1.1).trans (lIdentity (by nlinarith [Nat.zero_le (R ^ 2), Nat.zero_le (R ^ 3)])))) (hb.trans l)
  obtain ⟨N, hN⟩ : ∃ N, A 21 R = N := ⟨_, rfl⟩
  have e : A 20 (A 1 R) = N := (addIdentity_20 20 1 R).trans hN
  have k : A 4 N ≤ A 40 R := by rw [← hN, addIdentity_20]; exact monotoneIterateOfIdLeLtAckRightLe_2 (by omega) R
  replace v := wittVectorAddSubmonoid v (monotoneIterateOfIdLeLtAckRightLe_2 (show 12 ≤ 21 by omega) R)
  rw [e] at q2Impl q3Impl
  rw [hN] at l' v
  have h1 : ∀ t (i : Fin N), ((Q t * Polynomial.X ^ (N - (Q t).natDegree)).coeff i).totalDegree ≤ N := fun t i => by
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs
    exacts [q3Impl t _, totalDegree_zero.trans_le N.zero_le]
  have h2 : ∃ y, y ∈ Yv η ∧ ¬ eval y a * eval y b = 0 := by_contra fun k => ne (by
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) (idealMvPolynomial_5 AlgebraicNumbersImpl η), mem_vanishingIdeal_iff]
    intro y m
    rw [aeval_eq_eval, map_mul]
    exact by_contra fun z => k ⟨y, m, z⟩)
  have h3 : ∀ t, EvalSubtypeCondition_2 (fun y => y ∈ Yv η) (g t) a b (S t) fun i : Fin N => (Q t * Polynomial.X ^ (N - (Q t).natDegree)).coeff i :=
    fun t y z m u e => by
      have := (q1Impl t).2 y m u
      rw [map_mul, ← e, mul_div_cancel_right₀ _ u] at this
      exact shift (q1Impl t).1 (q2Impl t) (eval fun j : S t => y j) this
  obtain ⟨a', b', p1, p2, ⟨y, y1Impl, y2⟩, H⟩ := sMemEval (logLePow_3 o l') (n.trans l') (hτ.trans l') v (fun t => matrixInProof_151 (h t).1 l') S (ha.trans l')
    (hb.trans l') _ h1 h2 h3
  refine ⟨a', b', matrixInProof_151 p1 k, matrixInProof_151 p2 k, fun m => y2 (by have := y1Impl _ m; rwa [aeval_eq_eval, map_mul] at this), fun t => ?_⟩
  obtain ⟨e, e1, e2⟩ := H t
  have d := Polynomial.degree_sum_fin_lt e
  have w : 1 ≤ A 40 R := (oneLeR (p1.2 0)).trans k
  refine ⟨Polynomial.X ^ N + ∑ i : Fin N, Polynomial.C (e i) * Polynomial.X ^ i.1, ⟨Polynomial.monic_X_pow_add d, fun y m u => ?_⟩,
    (Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_X_pow_le N) (Polynomial.natDegree_le_of_degree_le d.le)).trans
      ((rBound_3 4 N).trans k), fun i => ?_⟩
  · have := e2 y _ m u ((div_mul_cancel₀ _ u).trans (map_mul _ _ _))
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    exact this
  · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    rcases lt_or_ge i N with c | c
    · rw [if_neg c.ne, zero_add, Polynomial.finsetSum_coeff, Finset.sum_eq_single ⟨i, c⟩ (fun j _ x => by
        rw [Polynomial.coeff_C_mul_X_pow, if_neg fun y => x (Fin.ext y.symm)]) (by simp), Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      exact matrixInProof_151 (e1 _) k
    · rw [Polynomial.coeff_eq_zero_of_degree_lt (d.trans_le (Nat.cast_le.2 c)), add_zero]
      split_ifs
      · exact matrixMvPolynomial_4 (Int.cast_one (R := ℂ) ▸ subringInProof_14 (by exact_mod_cast w) w)
      · exact C_0 (σ := S t) (R := ℂ) ▸ matrixMvPolynomial_4 (subringCard w)

end PureShimuraBounds.Z.LtAckRightIdLeIterateOfIdLeTheory
