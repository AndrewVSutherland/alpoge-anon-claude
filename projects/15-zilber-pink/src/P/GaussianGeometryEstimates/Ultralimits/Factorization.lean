module
public import P.GaussianGeometryEstimates.Ultralimits.TendstoGtAtTop

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits
namespace IndepCondition

theorem primeFactorsIff_2 {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ valueEqZero_7 m ↔ (ℓ : ℕ) ∈ m.primeFactors :=
  Finset.mem_subtype

theorem primeFactorsMemSingletonEq (ℓ : Nat.Primes) : valueEqZero_7 ℓ = {ℓ} := by
  ext q
  rw [primeFactorsIff_2, ℓ.2.primeFactors, Finset.mem_singleton, Finset.mem_singleton]
  exact ⟨fun e => Subtype.ext e, fun e => e ▸ rfl⟩

theorem logIdentity_132 {m : ℕ} (h : Squarefree m) : ∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ = Real.log m := by
  have hm : m ≠ 0 := by rintro rfl; exact not_squarefree_zero h
  refine (Finset.sum_subtype_eq_sum_filter (s := m.primeFactors) (fun p : ℕ => Real.log p)).trans ?_
  rw [Finset.filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp,
    ← Real.log_prod fun p hp => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors hp).ne',
    ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree h]

theorem squarefreeMembership {s : Finset ℕ} (h : ∀ P ∈ s, P.Prime) : Squarefree (∏ P ∈ s, P) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ P ∈ s, P.Prime := fun P hP => h P (Finset.mem_insert_of_mem hP)
    have hcop : a.Coprime (∏ P ∈ s, P) := Nat.Coprime.prod_right fun P hP =>
      (Nat.coprime_primes (h a (Finset.mem_insert_self a s)) (hs P hP)).2 fun e => ha (e ▸ hP)
    rw [Finset.prod_insert ha, Nat.squarefree_mul hcop]
    exact ⟨(h a (Finset.mem_insert_self a s)).prime.squarefree, ih hs⟩

variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)

abbrev factorizationInProof (u : ℕ → ℕ) (y : ℕ → S.A.M.F) : S.MvPolynomialAevalCondition :=
  fun i ℓ => (S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i)

theorem tendstoFactorization {u : ℕ → ℕ} (h : (valuationSubringInProof.fin u).SubringLamCondition R) {x z : S.X} {y y'} (hy : S.InlCondition y x.1)
    (hy' : S.InlCondition y' z.1) : Tendsto (S.logFactorization u (S.factorizationInProof u y) (S.factorizationInProof u y')) (R.U : Filter ℕ)
      (𝓝 (dist ((S.surjectiveIffValuation (.fin u)).ν x) ((S.surjectiveIffValuation (.fin u)).ν z) ^ 2)) := by
  have L := S.finInProof_3 h
  obtain ⟨hb, hx⟩ := L.inlCondition_2 x y hy
  obtain ⟨hb', hz⟩ := L.inlCondition_2 z y' hy'
  rw [hx, hz]
  exact L.distEqPow _ _ hb hb'

theorem factorizationEqLog {u : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (y y' : ℕ → S.A.M.F) :
    S.logFactorization u (S.factorizationInProof u y) (S.factorizationInProof u y') i =
      (∑ ℓ ∈ valueEqZero_7 (u i), Real.log ℓ * dist ((S.A.pl ℓ).isUnitIffEval (y i)) ((S.A.pl ℓ).isUnitIffEval (y' i)) ^ 2) /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := by
  unfold logFactorization factorizationInProof
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hf : (u i).factorization ℓ = 1 :=
    Nat.factorization_eq_one_of_squarefree h ℓ.2 (Nat.dvd_of_mem_primeFactors (primeFactorsIff_2.1 hℓ))
  simp [hf]

theorem factorizationBound_3 {u P : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (h2 : 2 ≤ u i) {y y' : ℕ → S.A.M.F}
    {primesInProof_25 : Nat.Primes} (hP : P i = primesInProof_25) (matrixInr : ∀ ℓ ∈ valueEqZero_7 (u i),
      dist ((S.A.pl ℓ).isUnitIffEval (y i)) ((S.A.pl ℓ).isUnitIffEval (y' i)) ≤ dist ((S.A.pl primesInProof_25).isUnitIffEval (y i)) ((S.A.pl primesInProof_25).isUnitIffEval (y' i))) :
    S.logFactorization u (S.factorizationInProof u y) (S.factorizationInProof u y') i ≤ S.logFactorization P (S.factorizationInProof P y) (S.factorizationInProof P y') i := by
  have hPi : Squarefree (P i) := hP ▸ primesInProof_25.2.prime.squarefree
  rw [S.factorizationEqLog h y y', S.factorizationEqLog hPi y y', hP, primeFactorsMemSingletonEq, Finset.sum_singleton]
  have hl : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have hl₀ : 0 < Real.log (primesInProof_25 : ℕ) := Real.log_pos (by exact_mod_cast primesInProof_25.2.one_lt)
  have hsum : ∑ ℓ ∈ valueEqZero_7 (u i), Real.log ℓ * dist ((S.A.pl ℓ).isUnitIffEval (y i)) ((S.A.pl ℓ).isUnitIffEval (y' i)) ^ 2 ≤
      Real.log (u i) * dist ((S.A.pl primesInProof_25).isUnitIffEval (y i)) ((S.A.pl primesInProof_25).isUnitIffEval (y' i)) ^ 2 := by
    rw [← logIdentity_132 h, Finset.sum_mul]
    exact Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg (matrixInr ℓ hℓ) 2) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
  calc _ ≤ Real.log (u i) * dist ((S.A.pl primesInProof_25).isUnitIffEval (y i)) ((S.A.pl primesInProof_25).isUnitIffEval (y' i)) ^ 2 /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := div_le_div_of_nonneg_right hsum (mul_nonneg hl.le (sq_nonneg _))
    _ = _ := by rw [mul_div_mul_left _ _ hl.ne', mul_div_mul_left _ _ hl₀.ne']

theorem finGt_2 {u : ℕ → ℕ} (h : (valuationSubringInProof.fin u).SubringLamCondition R) {ℓ : ℕ → Nat.Primes}
    (hℓ : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ valueEqZero_7 (u i)) : (valuationSubringInProof.fin fun i => (ℓ i : ℕ)).SubringLamCondition R := by
  obtain ⟨h2, ⟨C, hC⟩, -⟩ := h
  refine ⟨Filter.Eventually.of_forall fun i => (ℓ i).2.two_le, ⟨C, ?_⟩, fun v hvImpl => valuationSubringInProof.noConfusion hvImpl⟩
  filter_upwards [hC, hℓ, h2] with i hi hl h2i
  have hu : (u i : ℕ) ≠ 0 := by change 2 ≤ u i at h2i; omega
  have hle : (ℓ i : ℕ) ≤ u i :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hu) (Nat.dvd_of_mem_primeFactors (primeFactorsIff_2.1 hl))
  change |(((u i : ℕ) : ℤ) : ℝ)| ≤ _ at hi
  change |((((ℓ i : ℕ)) : ℤ) : ℝ)| ≤ _
  rw [Int.cast_natCast, Nat.abs_cast] at hi ⊢
  exact le_trans (by exact_mod_cast hle) hi

theorem filterLeDist_3 {u : ℕ → ℕ} (h : (valuationSubringInProof.fin u).SubringLamCondition R) (sq : ∀ i, Squarefree (u i)) (x z : S.X) :
    ∃ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ (u i).primeFactors) ∧
      dist ((S.surjectiveIffValuation (.fin u)).ν x) ((S.surjectiveIffValuation (.fin u)).ν z) ≤
        dist ((S.surjectiveIffValuation (.fin P)).ν x) ((S.surjectiveIffValuation (.fin P)).ν z) := by
  have key : ∀ i, ∃ primesInProof_25 : Nat.Primes, (valueEqZero_7 (u i)).Nonempty → primesInProof_25 ∈ valueEqZero_7 (u i) ∧ ∀ ℓ ∈ valueEqZero_7 (u i),
      dist ((S.A.pl ℓ).isUnitIffEval (S.rep x i)) ((S.A.pl ℓ).isUnitIffEval (S.rep z i)) ≤
        dist ((S.A.pl primesInProof_25).isUnitIffEval (S.rep x i)) ((S.A.pl primesInProof_25).isUnitIffEval (S.rep z i)) := by
    intro i
    by_cases hs : (valueEqZero_7 (u i)).Nonempty
    · obtain ⟨primesInProof_25, hm, hmax⟩ := Finset.exists_max_image _
        (fun ℓ : Nat.Primes => dist ((S.A.pl ℓ).isUnitIffEval (S.rep x i)) ((S.A.pl ℓ).isUnitIffEval (S.rep z i))) hs
      exact ⟨primesInProof_25, fun _ => ⟨hm, hmax⟩⟩
    · exact ⟨⟨2, Nat.prime_two⟩, fun h' => absurd h' hs⟩
  choose ℓ hℓ using key
  have h2 : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := h.1
  have hNeInProof : ∀ᶠ i in (R.U : Filter ℕ), (valueEqZero_7 (u i)).Nonempty := h2.mono fun i hi =>
    ⟨⟨(u i).minFac, Nat.minFac_prime (by omega)⟩,
      primeFactorsIff_2.2 (Nat.mem_primeFactors.2 ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩)⟩
  have hmem : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ valueEqZero_7 (u i) := hNeInProof.mono fun i hi => (hℓ i hi).1
  refine ⟨fun i => ℓ i, hmem.mono fun i hi => primeFactorsIff_2.1 hi, ?_⟩
  have hle := le_of_tendsto_of_tendsto (S.tendstoFactorization h (S.inlConditionRep x) (S.inlConditionRep z))
    (S.tendstoFactorization (finGt_2 h hmem) (S.inlConditionRep x) (S.inlConditionRep z)) (by
      filter_upwards [h2, hNeInProof] with i hi hn
      exact S.factorizationBound_3 (sq i) hi rfl (hℓ i hn).2)
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hle

end IndepCondition
end ArithmeticProofFramework.Ultralimits
