module
public import P.DiophantineApplications.PowerFreeValueDensities.CorollariesUpdateConditionCondition3

@[expose] public section

noncomputable section

namespace Corollaries.PowerFreeValues

open Polynomial Finset Real NumberField IsDedekindDomain Module AbcStatement Height

private lemma rangeCoeff_22 (J k : ℕ) :
    |(∏ i ∈ range J, (X - C (i : ℤ))).coeff k| ≤ (J.factorial : ℤ) := by
  induction J generalizing k with
  | zero =>
    simp only [range_zero, prod_empty, Nat.factorial_zero, Nat.cast_one, coeff_one]
    split_ifs <;> simp
  | succ J ih =>
    rw [prod_range_succ, Nat.factorial_succ]
    push_cast
    cases k with
    | zero =>
      rw [mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, abs_mul, abs_neg]
      have h1 := ih 0
      have h2 : |((J : ℤ))| = J := abs_of_nonneg (Nat.cast_nonneg J)
      rw [h2]
      nlinarith [abs_nonneg ((∏ i ∈ range J, (X - C (i : ℤ))).coeff 0),
        (Nat.cast_nonneg (J.factorial) : (0 : ℤ) ≤ J.factorial)]
    | succ k =>
      rw [coeff_mul_X_sub_C]
      have h1 := ih k
      have h2 := ih (k + 1)
      have h3 : |((J : ℤ))| = J := abs_of_nonneg (Nat.cast_nonneg J)
      calc |(∏ i ∈ range J, (X - C (i : ℤ))).coeff k -
            (∏ i ∈ range J, (X - C (i : ℤ))).coeff (k + 1) * (J : ℤ)|
          ≤ |(∏ i ∈ range J, (X - C (i : ℤ))).coeff k| +
            |(∏ i ∈ range J, (X - C (i : ℤ))).coeff (k + 1) * (J : ℤ)| := abs_sub _ _
        _ ≤ (J.factorial : ℤ) + (J.factorial : ℤ) * J := by
          rw [abs_mul, h3]
          exact add_le_add h1 (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg J))
        _ = ((J : ℤ) + 1) * J.factorial := by ring

private lemma rangeCoeff_29 (J k : ℕ) :
    |(∏ i ∈ range J, (X - C (i : ℤ))).coeff k| ≤ ((J ^ J : ℕ) : ℤ) :=
  (rangeCoeff_22 J k).trans (by exact_mod_cast Nat.factorial_le_pow J)

variable {K : Type} [Field K] [NumberField K]

private def neZeroUnit (y : K) (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  if v.valuation K y < 1 then log (Ideal.absNorm v.asIdeal : ℝ) else 0

private def valuationLog (x : K) (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  if 1 < v.valuation K x then log (Ideal.absNorm v.asIdeal : ℝ) else 0

private lemma logPos_4 (v : HeightOneSpectrum (𝓞 K)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

private lemma valueNonneg_258 (y : K) (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ neZeroUnit y v := by
  unfold neZeroUnit
  split_ifs
  exacts [(logPos_4 v).le, le_rfl]

private lemma valuationLogNonneg (x : K) (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ valuationLog x v := by
  unfold valuationLog
  split_ifs
  exacts [(logPos_4 v).le, le_rfl]

private lemma withZeroMulIntEqPow {e : NNReal} (he : e ≠ 0) (n : ℤ) :
    WithZeroMulInt.toNNReal he (WithZero.exp n) = e ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply he WithZero.exp_ne_zero]
  rfl

private lemma logLePosLog_2 (v : HeightOneSpectrum (𝓞 K)) (y : K) (k : ℕ)
    (h : WithZero.exp (k : ℤ) ≤ v.valuation K y) :
    k * log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v y) := by
  have hN := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have hmono := (WithZeroMulInt.toNNReal_strictMono hN).monotone h
  rw [withZeroMulIntEqPow, zpow_natCast] at hmono
  have hvalImpl : (Ideal.absNorm v.asIdeal : ℝ) ^ k ≤ FinitePlace.mk v y := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
    exact_mod_cast hmono
  have hN1 : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) ^ k := pow_pos (zero_lt_one.trans hN1) k
  calc (k : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)
      = log ((Ideal.absNorm v.asIdeal : ℝ) ^ k) := (Real.log_pow _ k).symm
    _ ≤ log (FinitePlace.mk v y) := Real.log_le_log hpos hvalImpl
    _ ≤ Real.posLog (FinitePlace.mk v y) := le_max_right _ _

private lemma logLePosLog_3 (v : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0)
    (k : ℕ) (h : v.valuation K y ≤ WithZero.exp (-(k : ℤ))) :
    k * log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v y⁻¹) := by
  apply logLePosLog_2
  have h0 : v.valuation K y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  rw [← WithZero.exp_log h0, WithZero.exp_le_exp] at h
  rw [map_inv₀, ← WithZero.exp_log h0, ← WithZero.exp_neg, WithZero.exp_le_exp]
  omega

private lemma logBound_119 (v : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0)
    (h : v.valuation K y < 1) :
    log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v y⁻¹) := by
  have h0 : v.valuation K y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  have key := logLePosLog_3 v hy 1 (by
    rw [← WithZero.exp_log h0, WithZero.exp_lt_one_iff] at h
    rw [← WithZero.exp_log h0, WithZero.exp_le_exp]
    omega)
  simpa using key

private lemma logLePosLog (v : HeightOneSpectrum (𝓞 K)) {x : K}
    (h : 1 < v.valuation K x) :
    log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v x) := by
  have h0 : v.valuation K x ≠ 0 := ne_of_gt (zero_lt_one.trans h)
  have key := logLePosLog_2 v x 1 (by
    rw [← WithZero.exp_log h0, WithZero.one_lt_exp_iff] at h
    rw [← WithZero.exp_log h0, WithZero.exp_le_exp]
    omega)
  simpa using key

private lemma supportHeightOneSpectrum (y : K) :
    (Function.support fun v : HeightOneSpectrum (𝓞 K) ↦
      Real.posLog (FinitePlace.mk v y)).Finite := by
  by_cases hy : y = 0
  · convert Set.finite_empty
    ext v
    simp [hy]
  have h : (Function.mulSupport fun w : FinitePlace K ↦ w y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hinj : Function.Injective fun v : HeightOneSpectrum (𝓞 K) ↦ FinitePlace.mk v :=
    FinitePlace.equivHeightOneSpectrum.symm.injective
  refine (h.preimage fun a _ b _ hab ↦ hinj hab).subset fun v hvImpl ↦ ?_
  simp only [Function.mem_support, Set.mem_preimage, Function.mem_mulSupport] at hvImpl ⊢
  intro h1
  exact hvImpl (by rw [h1, Real.posLog_one])

private lemma heightOneSpectrumLeLogHeight (y : K) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 K), Real.posLog (FinitePlace.mk v y) ≤ logHeight₁ y := by
  rw [NumberField.logHeight₁_eq]
  have h1 : ∑ᶠ v : HeightOneSpectrum (𝓞 K), Real.posLog (FinitePlace.mk v y) =
      ∑ᶠ w : FinitePlace K, Real.posLog (w y) :=
    finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w ↦ Real.posLog (w y))
  have h2 : 0 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v y) :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  rw [h1]
  linarith

private lemma posLogBound_2 {y : K} (hy : y ≠ 0) (v : HeightOneSpectrum (𝓞 K)) :
    neZeroUnit y v ≤ Real.posLog (FinitePlace.mk v y⁻¹) := by
  unfold neZeroUnit
  split_ifs with h
  · exact logBound_119 v hy h
  · exact Real.posLog_nonneg

private lemma valuationLogLePosLog (x : K) (v : HeightOneSpectrum (𝓞 K)) :
    valuationLog x v ≤ Real.posLog (FinitePlace.mk v x) := by
  unfold valuationLog
  split_ifs with h
  · exact logLePosLog v h
  · exact Real.posLog_nonneg

omit [NumberField K] in
private lemma mem_support_of_le {f g : HeightOneSpectrum (𝓞 K) → ℝ}
    (hf : ∀ v, 0 ≤ f v) (h : ∀ v, f v ≤ g v) : Function.support f ⊆ Function.support g :=
  fun v hvImpl ↦ ((lt_of_le_of_ne (hf v) (Ne.symm hvImpl)).trans_le (h v)).ne'

private lemma supportInProof_4 {y : K} (hy : y ≠ 0) :
    (Function.support (neZeroUnit y)).Finite :=
  (supportHeightOneSpectrum y⁻¹).subset
    (mem_support_of_le (valueNonneg_258 y) (posLogBound_2 hy))

private lemma supportValuationLog (x : K) : (Function.support (valuationLog x)).Finite :=
  (supportHeightOneSpectrum x).subset (mem_support_of_le (valuationLogNonneg x) (valuationLogLePosLog x))

private lemma sumLeLogHeight {y : K} (hy : y ≠ 0) :
    ∑ᶠ v, neZeroUnit y v ≤ logHeight₁ y := by
  calc ∑ᶠ v, neZeroUnit y v
      ≤ ∑ᶠ v : HeightOneSpectrum (𝓞 K), Real.posLog (FinitePlace.mk v y⁻¹) :=
        finsum_le_finsum (supportInProof_4 hy) (supportHeightOneSpectrum y⁻¹)
          (posLogBound_2 hy)
    _ ≤ logHeight₁ y⁻¹ := heightOneSpectrumLeLogHeight y⁻¹
    _ = logHeight₁ y := logHeight₁_inv y

private lemma valuationLogLeLogHeight (x : K) : ∑ᶠ v, valuationLog x v ≤ logHeight₁ x :=
  (finsum_le_finsum (supportValuationLog x) (supportHeightOneSpectrum x)
    (valuationLogLePosLog x)).trans (heightOneSpectrumLeLogHeight x)

private lemma logLeLogHeight_8 {y : K} (hy : y ≠ 0) (w : HeightOneSpectrum (𝓞 K))
    (hw : w.valuation K y ≤ WithZero.exp (-2)) :
    ∑ᶠ v, neZeroUnit y v + log (Ideal.absNorm w.asIdeal : ℝ) ≤ logHeight₁ y := by
  classical
  set g : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦ Real.posLog (FinitePlace.mk v y⁻¹)
  set S := (supportHeightOneSpectrum y⁻¹).toFinset
  have hlt : w.valuation K y < 1 :=
    hw.trans_lt (WithZero.exp_lt_one_iff.mpr (by norm_num))
  have hw2Impl : 2 * log (Ideal.absNorm w.asIdeal : ℝ) ≤ g w := by
    have := logLePosLog_3 w hy 2 (by simpa using hw)
    rw [Nat.cast_ofNat] at this
    exact this
  have hwS : w ∈ S := by
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    exact ((mul_pos two_pos (logPos_4 w)).trans_le hw2Impl).ne'
  have hCoeffMemS : Function.support (neZeroUnit y) ⊆ S := by
    rw [Set.Finite.coe_toFinset]
    exact mem_support_of_le (valueNonneg_258 y) (posLogBound_2 hy)
  have hgSImpl : Function.support g ⊆ S := by rw [Set.Finite.coe_toFinset]
  rw [finsum_eq_finsetSum_of_support_subset _ hCoeffMemS, ← Finset.add_sum_erase S _ hwS]
  have hsum : ∑ v ∈ S, g v ≤ logHeight₁ y := by
    rw [← finsum_eq_finsetSum_of_support_subset _ hgSImpl, ← logHeight₁_inv y]
    exact heightOneSpectrumLeLogHeight y⁻¹
  rw [← Finset.add_sum_erase S _ hwS] at hsum
  have hrestImpl : ∑ v ∈ S.erase w, neZeroUnit y v ≤ ∑ v ∈ S.erase w, g v :=
    Finset.sum_le_sum fun v _ ↦ posLogBound_2 hy v
  have hzw : neZeroUnit y w = log (Ideal.absNorm w.asIdeal : ℝ) := by
    simp only [neZeroUnit, hlt, ↓reduceIte]
  linarith

private lemma pLeIdeal_2 {p : ℕ} (hp : p.Prime) (w : HeightOneSpectrum (𝓞 K))
    (h : (p : 𝓞 K) ∈ w.asIdeal) : p ≤ Ideal.absNorm w.asIdeal := by
  have hdvd : Ideal.absNorm w.asIdeal ∣ p ^ finrank ℤ (𝓞 K) := by
    have h1 := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast] at h1
    simpa using h1
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hk0Impl : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, Ideal.absNorm_eq_one_iff] at hk
    exact w.isPrime.ne_top hk
  rw [hk]
  exact Nat.le_self_pow hk0Impl p

private lemma heightLeFinrank_2 (n : ℕ) :
    logHeight₁ (n : K) ≤ n * (finrank ℚ K * log 2) := by
  have mapDomainEqDegree : ((totalWeight K : ℕ) : ℝ) = finrank ℚ K := by
    exact_mod_cast totalWeight_eq_finrank K
  induction n with
  | zero => simp
  | succ n ih =>
    have h := logHeight₁_add_le (n : K) 1
    rw [logHeight₁_one, mapDomainEqDegree] at h
    push_cast
    linarith

private lemma logHeightBound_50 (x : K) (i : ℕ) :
    logHeight₁ (x - i) ≤ logHeight₁ x + (i + 1) * (finrank ℚ K * log 2) := by
  have mapDomainEqDegree : ((totalWeight K : ℕ) : ℝ) = finrank ℚ K := by
    exact_mod_cast totalWeight_eq_finrank K
  have h := logHeight₁_add_le x (-(i : K))
  rw [logHeight₁_neg, mapDomainEqDegree, ← sub_eq_add_neg] at h
  have hi := heightLeFinrank_2 (K := K) i
  linarith

private lemma valuationLeValuationLog (x : K) (J : ℕ) (v : HeightOneSpectrum (𝓞 K)) :
    (if 1 < v.valuation K x ∨ v.valuation K (∏ i ∈ range J, (x - i)) < 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≤
      valuationLog x v + ∑ i ∈ range J, neZeroUnit (x - i) v := by
  have hsum : 0 ≤ ∑ i ∈ range J, neZeroUnit (x - i) v :=
    Finset.sum_nonneg fun i _ ↦ valueNonneg_258 _ v
  split_ifs with h
  · rcases h with h | h
    · have : valuationLog x v = log (Ideal.absNorm v.asIdeal : ℝ) := by
        simp only [valuationLog, h, ↓reduceIte]
      linarith
    · rw [map_prod] at h
      obtain ⟨i, hi, hlt⟩ : ∃ i ∈ range J, v.valuation K (x - i) < 1 := by
        by_contra! hgeImpl
        exact (Finset.one_le_prod hgeImpl).not_gt h
      have h1 : neZeroUnit (x - i) v = log (Ideal.absNorm v.asIdeal : ℝ) := by
        simp only [neZeroUnit, hlt, ↓reduceIte]
      have h2 := Finset.single_le_sum (f := fun j : ℕ ↦ neZeroUnit (x - (j : K)) v)
        (fun j _ ↦ valueNonneg_258 (x - (j : K)) v) hi
      have h3 := valuationLogNonneg x v
      linarith
  · linarith [valuationLogNonneg x v]

private lemma heightOneSpectrumLeValuationLog (x : K) (J : ℕ) (hx : ∀ i < J, x ≠ (i : K)) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 K))
        (_ : 1 < v.valuation K x ∨ v.valuation K (∏ i ∈ range J, (x - i)) < 1),
        log (Ideal.absNorm v.asIdeal : ℝ)) ≤
      ∑ᶠ v, valuationLog x v + ∑ i ∈ range J, ∑ᶠ v, neZeroUnit (x - i) v := by
  have hNeInProof : ∀ i ∈ range J, x - (i : K) ≠ 0 := fun i hi ↦
    sub_ne_zero.mpr (hx i (Finset.mem_range.mp hi))
  have hz : ∀ i ∈ range J, (Function.support fun v ↦ neZeroUnit (x - i) v).Finite :=
    fun i hi ↦ supportInProof_4 (hNeInProof i hi)
  have hSupportEqBy_14 : (Function.support fun v ↦ ∑ i ∈ range J, neZeroUnit (x - i) v).Finite := by
    refine ((range J).finite_toSet.biUnion fun i hi ↦ hz i hi).subset fun v hvImpl ↦ ?_
    by_contra hnot
    simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at hnot
    exact hvImpl (Finset.sum_eq_zero fun i hi ↦ hnot i hi)
  have hG : (Function.support fun v ↦
      valuationLog x v + ∑ i ∈ range J, neZeroUnit (x - i) v).Finite :=
    ((supportValuationLog x).union hSupportEqBy_14).subset (Function.support_add _ _)
  rw [← finsum_sum_comm (range J) (fun v i ↦ neZeroUnit (x - i) v) hz,
    ← finsum_add_distrib (supportValuationLog x) hSupportEqBy_14]
  simp_rw [finsum_eq_if]
  refine finsum_le_finsum (hG.subset (mem_support_of_le (fun v ↦ ?_) (valuationLeValuationLog x J)))
    hG (valuationLeValuationLog x J)
  split_ifs
  exacts [(logPos_4 v).le, le_rfl]

private lemma logLeLogHeight_11 {x : K} {i J : ℕ} (hi : i < J)
    (hx : ∀ i < J, x ≠ (i : K)) {I : Finset ℕ} {P : ℝ} (hP : 0 < P)
    (hw : ∀ i ∈ I, ∃ (p : ℕ) (w : HeightOneSpectrum (𝓞 K)), p.Prime ∧ P ≤ p ∧
      (p : 𝓞 K) ∈ w.asIdeal ∧ w.valuation K (x - i) ≤ WithZero.exp (-2)) :
    ∑ᶠ v, neZeroUnit (x - i) v + (if i ∈ I then log P else 0) ≤ logHeight₁ (x - i) := by
  have hNeInProof : x - (i : K) ≠ 0 := sub_ne_zero.mpr (hx i hi)
  split_ifs with hI
  · obtain ⟨p, w, hp, hPp, hAevalEqPow, hvalImpl⟩ := hw i hI
    have h1 := logLeLogHeight_8 hNeInProof w hvalImpl
    have h2 : log P ≤ log (Ideal.absNorm w.asIdeal : ℝ) :=
      Real.log_le_log hP (hPp.trans (by exact_mod_cast pLeIdeal_2 hp w hAevalEqPow))
    linarith
  · simpa using sumLeLogHeight hNeInProof

theorem rangeCastRingHom : CorollariesUpdateConditionCondition_8 := by
  intro FrameElimCondition hMeasurableConditionIdentity s J K _ _ hs x I P hJP hIJ hx hw
  set subringInProof_60 : ℤ[X] := ∏ i ∈ range J, (X - C (i : ℤ)) with hQz
  set Q : ℚ[X] := ∏ i ∈ range J, (X - C (i : ℚ)) with hQ
  have hmapImpl : subringInProof_60.map (Int.castRingHom ℚ) = Q := by
    simp [hQz, hQ, Polynomial.map_prod]
  have hsep : Q.Separable :=
    separable_prod_X_sub_C_iff'.mpr fun a _ b _ hab ↦ by exact_mod_cast hab
  have hdegImpl : Q.natDegree = J := by
    rw [hQ, natDegree_finsetProd_X_sub_C_eq_card, card_range]
  have hMinpolyIdentity_11 : subringInProof_60.natDegree = J := by
    rw [← hdegImpl, ← hmapImpl, natDegree_map_eq_of_injective (RingHom.injective_int _)]
  have hC₀ := hMeasurableConditionIdentity subringInProof_60 (hmapImpl ▸ hsep) (J ^ J) s 0 (rangeCoeff_29 J)
  rw [hmapImpl, hMinpolyIdentity_11] at hC₀
  set C₀ : ℝ := ((FrameElimCondition J (J ^ J) s 0 : ℕ) : ℝ) with matrixInProof_986
  suffices key : (#I : ℝ) * log P / s ≤
      3 * ht x + J * log (2 * J) + log |(discr K : ℝ)| / s + (C₀ + J * J * log 2) by
    have differentiableOnEqExp : log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hJJ : (J : ℝ) * J * log 2 ≤ J * J :=
      mul_le_of_le_one_right (by positivity) differentiableOnEqExp
    unfold corollariesUpdateCondition_14
    push_cast
    linarith
  have hP : 0 < P := (Nat.cast_nonneg J).trans_lt hJP
  have hd : (0 : ℝ) < s := by rw [← hs]; exact_mod_cast Module.finrank_pos
  have hQx : aeval x Q = ∏ i ∈ range J, (x - i) := by
    simp [hQ, map_prod]
  have hAevalDistinct_19 : aeval x Q ≠ 0 := by
    rw [hQx]
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero.mpr (hx i (Finset.mem_range.mp hi))
  have hLogBound_36 := hC₀ K hs x hAevalDistinct_19
  simp only [hdegImpl, Nat.cast_zero, zero_add, div_one] at hLogBound_36
  have htrunc := heightOneSpectrumLeValuationLog x J hx
  have valuationWithZero_4 := valuationLogLeLogHeight x
  have helimInProof_2 :
      ∑ i ∈ range J, (∑ᶠ v, neZeroUnit (x - i) v + (if i ∈ I then log P else 0)) ≤
        ∑ i ∈ range J, logHeight₁ (x - i) :=
    Finset.sum_le_sum fun i hi ↦
      logLeLogHeight_11 (Finset.mem_range.mp hi) hx hP hw
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hIJ,
    Finset.sum_const, nsmul_eq_mul] at helimInProof_2
  have hLogHeightSucc : ∑ i ∈ range J, logHeight₁ (x - i) ≤
      ∑ i ∈ range J, (logHeight₁ x + J * (s * log 2)) := by
    refine Finset.sum_le_sum fun i hi ↦ (logHeightBound_50 x i).trans ?_
    have hIMemRange : (i : ℝ) + 1 ≤ J := by exact_mod_cast Finset.mem_range.mp hi
    rw [hs]
    have : 0 ≤ (s : ℝ) * log 2 := mul_nonneg hd.le (Real.log_nonneg one_le_two)
    nlinarith
  rw [Finset.sum_const, card_range, nsmul_eq_mul] at hLogHeightSucc
  unfold heightOneSpectrumValuation at hLogBound_36
  unfold ht at hLogBound_36 ⊢
  rw [hQx, hs] at hLogBound_36
  rw [hs]
  set T := ∑ᶠ (v : HeightOneSpectrum (𝓞 K))
    (_ : 1 < v.valuation K x ∨ v.valuation K (∏ i ∈ range J, (x - i)) < 1),
    log (Ideal.absNorm v.asIdeal : ℝ)
  set H := logHeight₁ x
  set L := log |(discr K : ℝ)|
  have hTendstoIdentity_3 : 0 ≤ (J : ℝ) * log (2 * J) := by
    rcases Nat.eq_zero_or_pos J with hJImpl | hJImpl
    · simp [hJImpl]
    · exact mul_nonneg (Nat.cast_nonneg J) (Real.log_nonneg (by
        have : (1 : ℝ) ≤ J := by exact_mod_cast hJImpl
        linarith))
  have e1 : ((J : ℝ) - 1 - 1) * H ≤ T + L + C₀ * s := by
    have h := mul_le_mul_of_nonneg_right hLogBound_36 hd.le
    have q1Impl : ((J : ℝ) - 1 - 1) * (H / s) * s = ((J : ℝ) - 1 - 1) * H := by field_simp
    have q2Impl : (T / s + (L / s + C₀)) * s = T + L + C₀ * s := by field_simp; ring
    linarith
  rw [div_le_iff₀ hd]
  have q3Impl : (3 * (H / s) + J * log (2 * J) + L / s + (C₀ + J * J * log 2)) * s =
      3 * H + J * log (2 * J) * s + L + C₀ * s + J * J * log 2 * s := by
    field_simp
    ring
  have hJs : 0 ≤ (J : ℝ) * log (2 * J) * s := mul_nonneg hTendstoIdentity_3 hd.le
  rw [q3Impl]
  nlinarith

end Corollaries.PowerFreeValues
