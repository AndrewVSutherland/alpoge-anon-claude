import P.MilnorWoodMethod.GenericSimpleBranching.CentralTransport

noncomputable section

open Polynomial

namespace Arithmetic.MilnorWood.MarkedCurves.PointsLaurentSeriesTheory

private def mvPolynomialInProof_888 (k : ℕ) : (MvPolynomial (Option (CardZModCondition k)) ℤ)[X] :=
  X ^ k - C (MvPolynomial.X none ^ (k + 1)) +
    ∑ p : CardZModCondition k, C (MvPolynomial.X (some p) * MvPolynomial.X none ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)

private theorem mvPolynomialMvPolynomial_7 {k d : ℕ} (u : ComputableIrreducibleCondition k d) (T : ℂ) :
    (mvPolynomialInProof_888 k).map
      (MvPolynomial.aeval (R := ℤ) (fun o : Option (CardZModCondition k) => o.elim T u.1)).toRingHom = u.F T := by
  simp [mvPolynomialInProof_888, ComputableIrreducibleCondition.F, Polynomial.map_sum]

private theorem monicEqK_2 {k d : ℕ} (hk : 0 < k) (u : ComputableIrreducibleCondition k d) (T : ℂ) :
    (u.F T).Monic ∧ (u.F T).natDegree = k := by
  have hq : (-C (T ^ (k + 1)) + ∑ p : CardZModCondition k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)).degree <
      (X ^ k : ℂ[X]).degree := by
    rw [degree_X_pow]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_neg]
      exact degree_C_le.trans_lt (by exact_mod_cast hk)
    · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).2 fun p _ => ?_)
      exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 p.1.2.isLt)
  have hF : u.F T = X ^ k + (-C (T ^ (k + 1)) +
      ∑ p : CardZModCondition k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)) := by
    rw [ComputableIrreducibleCondition.F]; ring
  rw [hF]
  exact ⟨(monic_X_pow k).add_of_left hq, by rw [natDegree_add_eq_left_of_degree_lt hq, natDegree_X_pow]⟩

private theorem resultantIffSeparable_2 {f : ℂ[X]} {k : ℕ} (hf : f.Monic)
    (hk : f.natDegree = k) : resultant f (derivative f) k (k - 1) ≠ 0 ↔ f.Separable := by
  subst hk
  rw [← natDegree_derivative f, Ne, resultant_eq_zero_iff, separable_def]
  have := hf.ne_zero
  tauto

theorem resultantMvPolynomial : MvPolynomialAevalCondition_43 := by
  intro k hk
  refine ⟨resultant (mvPolynomialInProof_888 k) (derivative (mvPolynomialInProof_888 k)) k (k - 1),
    fun d u T => ?_⟩
  obtain ⟨hm, hdegImpl⟩ := monicEqK_2 hk u T
  rw [← resultantIffSeparable_2 hm hdegImpl, ← mvPolynomialMvPolynomial_7 u T, derivative_map,
    resultant_map_map]
  rfl

end Arithmetic.MilnorWood.MarkedCurves.PointsLaurentSeriesTheory
