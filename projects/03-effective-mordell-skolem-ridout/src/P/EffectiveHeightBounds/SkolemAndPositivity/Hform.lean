import P.EffectiveHeightBounds.SkolemAndPositivity.ClassDichotomyEffectivePositivity

noncomputable section

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial

theorem evalLeRange_7 {R : ℂ[X]} {n : ℕ} (hR : R.natDegree < n) {x : ℝ}
    (hx : 1 ≤ x) :
    ‖R.eval (x : ℂ)‖ ≤ (∑ k ∈ Finset.range n, ‖R.coeff k‖) * x ^ (n - 1) := by
  rw [eval_eq_sum_range' hR, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))) (norm_nonneg _)

theorem dominantDegreeNeDominantModulus {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hinj : Function.Injective β) (filterInProof_54 : ∀ i, β i ≠ 0) (hAevalGtElim : ∀ i, Q i ≠ 0) (hs : 0 < s)
    (hconj : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    (hS : ¬IsStableClass β Q) (hL : ¬IsOscillatingClass β Q) :
    1 ≤ dominantDegree β Q ∧ ∃ j ∈ dominantIndices β,
      β j ≠ (dominantModulus β : ℂ) ∧ (Q j).natDegree = dominantDegree β Q := by
  have hL' : ∀ m, 0 ≤ dominantLead β Q m := fun m => not_lt.mp fun h => hL ⟨m, h⟩
  have hnorm : ∀ i ∈ dominantIndices β, ‖β i‖ = dominantModulus β :=
    fun i hi => (Finset.mem_filter.mp hi).2
  obtain ⟨i0, -, hi0Impl⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨⟨0, hs⟩, Finset.mem_univ _⟩ fun i => ‖β i‖₊
  have hi0D : i0 ∈ dominantIndices β := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    unfold dominantModulus
    rw [hi0Impl]
    exact (coe_nnnorm _).symm
  have hρ : 0 < dominantModulus β := by
    rw [← hnorm i0 hi0D]
    exact norm_pos_iff.mpr (filterInProof_54 i0)
  obtain ⟨j0Impl, hExistsMemEqSupDominantIndices, hj0⟩ := Finset.exists_mem_eq_sup (dominantIndices β) ⟨i0, hi0D⟩
    fun i => (Q i).natDegree
  change dominantDegree β Q = (Q j0Impl).natDegree at hj0
  have hle : ∀ i ∈ dominantIndices β, (Q i).natDegree ≤ dominantDegree β Q :=
    fun i hi => Finset.le_sup (f := fun i => (Q i).natDegree) hi
  have he1 : 1 ≤ dominantDegree β Q := by
    by_contra he
    have he0 : dominantDegree β Q = 0 := by omega
    refine hS ⟨0, fun x _ m => ?_⟩
    have hVV : dominantPart β Q x m = dominantLead β Q m := by
      unfold dominantPart dominantLead
      rw [he0]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hdi : (Q i).natDegree = 0 := by
        have := hle i hi
        omega
      rw [eq_C_of_natDegree_eq_zero hdi, eval_C, coeff_C_zero]
    rw [hVV]
    exact hL' m
  refine ⟨he1, ?_⟩
  by_contra hcon
  push_neg at hcon
  have htop : ∀ i ∈ dominantIndices β, (Q i).natDegree = dominantDegree β Q →
      β i = (dominantModulus β : ℂ) := fun i hi hd => by
    by_contra h
    exact hcon i hi h hd
  have hDominantModulusIdentity : β j0Impl = (dominantModulus β : ℂ) := htop j0Impl hExistsMemEqSupDominantIndices hj0.symm
  have hlowImpl : ∀ i ∈ (dominantIndices β).erase j0Impl, (Q i).natDegree < dominantDegree β Q := by
    intro i hi
    obtain ⟨hNeInProof, hiDImpl⟩ := Finset.mem_erase.mp hi
    exact lt_of_le_of_ne (hle i hiDImpl) fun hd => hNeInProof (hinj ((htop i hiDImpl hd).trans hDominantModulusIdentity.symm))
  obtain ⟨j, hj, hQj⟩ := hconj j0Impl
  have hJEqConjOfReal : j = j0Impl := hinj (by rw [hj, hDominantModulusIdentity, Complex.conj_ofReal])
  rw [hJEqConjOfReal] at hQj
  obtain ⟨c, hc⟩ : ∃ c, (Q j0Impl).coeff (dominantDegree β Q) = c := ⟨_, rfl⟩
  have hHLInProof_2 : (c.re : ℂ) = c := by
    rw [← Complex.conj_eq_iff_re, ← hc]
    have := congrArg (fun P => P.coeff (dominantDegree β Q)) hQj
    simp only [coeff_map] at this
    exact this.symm
  have hc0 : c ≠ 0 := by
    rw [← hc, hj0]
    exact leadingCoeff_ne_zero.mpr (hAevalGtElim j0Impl)
  have hlead : ∀ m, dominantLead β Q m = c.re * dominantModulus β ^ m := by
    intro m
    unfold dominantLead
    rw [← Finset.add_sum_erase _ _ hExistsMemEqSupDominantIndices,
      Finset.sum_eq_zero fun i hi => by rw [coeff_eq_zero_of_natDegree_lt (hlowImpl i hi), zero_mul],
      add_zero, hDominantModulusIdentity, hc, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hSeparable : 0 < c.re := by
    have h0 := hL' 0
    rw [hlead, pow_zero, mul_one] at h0
    refine lt_of_le_of_ne h0 fun h => hc0 ?_
    rw [← hHLInProof_2, ← h, Complex.ofReal_zero]
  apply hS
  obtain ⟨R, hR⟩ : ∃ R, (Q j0Impl).eraseLead = R := ⟨_, rfl⟩
  have hDegreeLeMul : R.natDegree < dominantDegree β Q := by
    have := eraseLead_natDegree_le (Q j0Impl)
    rw [hR] at this
    omega
  have hCoeffNePolynomial : Q j0Impl = R + C c * X ^ dominantDegree β Q := by
    have := eraseLead_add_C_mul_X_pow (Q j0Impl)
    rw [hR, leadingCoeff, ← hj0, hc] at this
    exact this.symm
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (∑ k ∈ Finset.range (dominantDegree β Q), ‖R.coeff k‖) +
      ∑ i ∈ (dominantIndices β).erase j0Impl,
        ∑ k ∈ Finset.range (dominantDegree β Q), ‖(Q i).coeff k‖ := ⟨_, rfl⟩
  refine ⟨max 1 (M / c.re), fun x hx m => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hAevalEqRange : M ≤ x * c.re := (div_le_iff₀ hSeparable).mp ((le_max_right _ _).trans hx)
  have primesInProof_24 : ∀ i ∈ dominantIndices β, ‖β i ^ m‖ = dominantModulus β ^ m :=
    fun i hi => by rw [norm_pow, hnorm i hi]
  have hsum : ∑ i ∈ dominantIndices β, (Q i).eval (x : ℂ) * β i ^ m =
      ((x ^ dominantDegree β Q * dominantModulus β ^ m : ℝ) : ℂ) * c +
        (R.eval (x : ℂ) * β j0Impl ^ m +
          ∑ i ∈ (dominantIndices β).erase j0Impl, (Q i).eval (x : ℂ) * β i ^ m) := by
    rw [← Finset.add_sum_erase _ _ hExistsMemEqSupDominantIndices, hCoeffNePolynomial, eval_add, eval_mul, eval_C, eval_pow, eval_X,
      hDominantModulusIdentity]
    push_cast
    ring
  have hw : ‖R.eval (x : ℂ) * β j0Impl ^ m +
      ∑ i ∈ (dominantIndices β).erase j0Impl, (Q i).eval (x : ℂ) * β i ^ m‖ ≤
        M * x ^ (dominantDegree β Q - 1) * dominantModulus β ^ m := by
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖R.eval (x : ℂ) * β j0Impl ^ m‖ ≤ (∑ k ∈ Finset.range (dominantDegree β Q),
        ‖R.coeff k‖) * x ^ (dominantDegree β Q - 1) * dominantModulus β ^ m := by
      rw [norm_mul, primesInProof_24 j0Impl hExistsMemEqSupDominantIndices]
      exact mul_le_mul_of_nonneg_right (evalLeRange_7 hDegreeLeMul hx1)
        (pow_nonneg hρ.le _)
    have h2 : ‖∑ i ∈ (dominantIndices β).erase j0Impl, (Q i).eval (x : ℂ) * β i ^ m‖ ≤
        (∑ i ∈ (dominantIndices β).erase j0Impl, ∑ k ∈ Finset.range (dominantDegree β Q),
          ‖(Q i).coeff k‖) * x ^ (dominantDegree β Q - 1) * dominantModulus β ^ m := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [norm_mul, primesInProof_24 i (Finset.mem_of_mem_erase hi)]
      exact mul_le_mul_of_nonneg_right
        (evalLeRange_7 (hlowImpl i hi) hx1) (pow_nonneg hρ.le _)
    calc _ ≤ _ := add_le_add h1 h2
      _ = _ := by rw [hM]; ring
  unfold dominantPart
  rw [hsum, Complex.add_re, Complex.re_ofReal_mul]
  have hreImpl := (abs_le.mp (Complex.abs_re_le_norm (R.eval (x : ℂ) * β j0Impl ^ m +
    ∑ i ∈ (dominantIndices β).erase j0Impl, (Q i).eval (x : ℂ) * β i ^ m))).1
  have hpowImpl : x ^ dominantDegree β Q = x ^ (dominantDegree β Q - 1) * x :=
    (pow_sub_one_mul (by omega) x).symm
  have hprodImpl : 0 ≤ x ^ (dominantDegree β Q - 1) * dominantModulus β ^ m * (x * c.re - M) :=
    mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hρ.le _))
      (sub_nonneg.mpr hAevalEqRange)
  rw [hpowImpl]
  nlinarith [hreImpl, hw, hprodImpl]

theorem hform_2 (hcan : IsRecurrenceSkolemPeriodCondition) : IsRecurrenceSkolemPeriodCondition_3 := by
  intro k H a u hu r hr s β Q hform hs hS hL
  exact dominantDegreeNeDominantModulus hform.1 hform.2.1 hform.2.2.1 hs
    (hcan k H a u hu r hr s β Q hform).2.2 hS hL

end Arithmetic.Roth.Positivity
