import P.PureShimuraBounds.ZariskiClosureBounds.FactorialBoundSubset
import P.PureShimuraBounds.ZariskiClosureBounds.LeadingCoeffLeOfAddLeLeft

set_option autoImplicit false
namespace PureShimuraBounds.K.CastNeZeroValInjectiveTheory
open Module IntermediateField

theorem finrankBound_20 (denIsIntegral : IsIntegralFactorialCondition) {R : ℕ} (factorialBound : 4 ≤ R) : ∃ c, subringInProof R 20 c ∧ ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (x : σ → ℂ) (z : τ → ℂ) k η,
    Fintype.card σ ≤ R → Fintype.card τ ≤ R → HsImpl k η x → SubmoduleMatrixCondition ℂ R x z → ∀ c' ≥ c, ∃ k', k ≤ k' ∧ finrank ℚ k' ≤ c' * finrank ℚ k ∧
      HsImpl k' (c' * (η + 1)) z := by
  obtain ⟨-, d, existsNumberFieldFinrank, -⟩ := sMemEval denIsIntegral factorialBound (polynomialBUnionRootsFinite R).toFinset fun z => (polynomialBUnionRootsFinite R).mem_toFinset.1
  obtain ⟨K, d, f, m⟩ : ∃ K : IntermediateField ℚ ℂ, subringInProof R 6 (finrank ℚ K) ∧ FiniteDimensional ℚ K ∧ ∀ z, IsAlgebraicSubringCondition R z → z ∈ K :=
    ⟨_, d, existsNumberFieldFinrank.to_finiteDimensional, fun z a => subset_adjoin _ _ ((polynomialBUnionRootsFinite R).mem_toFinset.2 a)⟩
  have r : subringInProof R 0 R := ⟨factorialBound, le_rfl⟩
  have t : subringInProof R 0 2 := r.subringLinearMap (by omega)
  have o := r.add (t.subringLinearMap one_le_two)
  have submoduleMatrix : 1 ≤ (R + 1) ^ (R + 1) * (R.factorial * (R + 1)) := Nat.succ_le_of_lt (by positivity)
  refine ⟨_, (((d.mul (r.pow r)).add ((t.mul ((o.pow o).mul (r.cardEqAlgebraMap.mul o))).pow r)).add (r.mul r)).mono (by omega),
    fun σ τ _ _ x z k η n n' ⟨_, hValuePos_3, s, s0, hs⟩ rtImpl c l => ?_⟩
  have e1 : 1 ≤ Real.exp η ^ R := one_le_pow₀ (Real.one_le_exp hValuePos_3)
  obtain ⟨k', a, b, g, s', s1, w⟩ := aevalIdentity_13 (k := k ⊔ K) (h := ((R + 1) ^ (R + 1) * (R.factorial * (R + 1)) : ℕ) * Real.exp η ^ R) (by omega) n'
    (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 submoduleMatrix) e1) z fun j => by
      obtain ⟨P, ⟨p, q⟩, e, u, e'⟩ := rtImpl (j, ())
      obtain ⟨Q, q1Impl, q2Impl, q3Impl⟩ := aevalIdentity (ι := σ × Unit) (k := k ⊔ K) (h := (R.factorial * (R + 1) : ℕ)) (P := P) p (r := R.factorial)
        (v := fun i => x i.1) (fun i => ⟨mul_mem ((k ⊔ K).natCast_mem _) ((le_sup_right : K ≤ k ⊔ K) (m _ (q i))), (denIsIntegral R _ (q i)).2.2.2.2.1, fun θ => by
          rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, Nat.cast_mul, Nat.cast_succ]
          exact mul_le_mul_of_nonneg_left (denIsIntegral R _ ((denIsIntegral R _ (q i)).2.2.2.1 θ)).1 (Nat.cast_nonneg _)⟩)
        (mul_one s ▸ IsOpenAnalyticOnNhdCondition.mono (hs none) le_sup_left le_rfl) fun i => IsOpenAnalyticOnNhdCondition.mono (hs (some i.1)) le_sup_left le_rfl
      refine ⟨Q, fun y => mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 R.factorial_ne_zero) (pow_ne_zero R s0)) e'
        ((q3Impl u).symm.trans (by rw [y, Polynomial.eval_zero])), q1Impl, fun i => (q2Impl i).mono le_rfl ?_, (q3Impl _).trans (mul_eq_zero_of_right _ e)⟩
      rw [← mul_assoc, ← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.mul_le_mul_right _ ((valueEqZero_7 (ι := σ × Unit ⊕ Unit) p).trans
        (Nat.pow_le_pow_right R.succ_pos (by simpa using n))))) (zero_le_one.trans e1)
  refine ⟨k', le_sup_left.trans a, g.trans ((Nat.mul_le_mul_right _ (finrank_sup_le k K)).trans ?_), b, by positivity, s', s1,
    fun i => (w i).mono le_rfl ?_⟩
  · rw [mul_assoc, mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  · generalize (R + 1) ^ (R + 1) * (R.factorial * (R + 1)) = N at l
    rw [← mul_assoc, mul_pow, ← pow_mul, ← Real.exp_nat_mul, mul_add, mul_one, add_comm, Real.exp_add]
    refine mul_le_mul (le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp c)))
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hValuePos_3)) (Real.exp_pos _).le (Real.exp_pos _).le
    exact_mod_cast (by omega : (2 * N) ^ R ≤ c)

theorem eqOrNeMapZero (denIsIntegral : IsIntegralFactorialCondition) : ContainsSpecialLinearCardCondition_5 := fun σ τ _ _ R x z k η factorialBound n n' h r =>
  have factorialBound : 65536 ≤ R := factorialBound
  (finrankBound_20 denIsIntegral (R := R) (by omega)).elim fun _ c => c.2 σ τ x z k η n n' h r _ (c.1.fin (by omega))

end PureShimuraBounds.K.CastNeZeroValInjectiveTheory
