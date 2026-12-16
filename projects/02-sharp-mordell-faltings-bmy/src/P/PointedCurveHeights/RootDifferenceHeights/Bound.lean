import P.PointedCurveHeights.RootDifferenceHeights.RothCondition

noncomputable section

namespace Arithmetic.MilnorWood.CoversAndRothBounds

open NumberField Height Module Polynomial

namespace rothCondition_2

lemma algebraMapLeOne_3 {K : Type} [Field K] [NumberField K] (w : FinitePlace K) (n : ℤ) :
    w (n : K) ≤ 1 := by
  have hvImpl : IsNonarchimedean (w ·) := FinitePlace.add_le w
  exact hvImpl.apply_intCast_le_one (map_zero_le w 1) (map_one w) (map_neg_eq_map w)

lemma idealMembershipPos (m : ℤ) : 0 < idealMembership m :=
  Finset.prod_pos fun _ hp => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos

lemma existsNatDegree_2 {K : Type} [Field K] [CharZero K] (f : ℤ[X])
    (hs : (f.map (algebraMap ℤ K)).Splits) : ∃ α : Fin f.natDegree → K, AlgebraMapLeadingCoeffCondition f α := by
  have hinj : Function.Injective (algebraMap ℤ K) := RingHom.injective_int _
  have hdegImpl : (f.map (algebraMap ℤ K)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective hinj f
  obtain ⟨l, hl⟩ : ∃ l : List K, (l : Multiset K) = (f.map (algebraMap ℤ K)).roots :=
    ⟨_, Multiset.coe_toList _⟩
  have hlen : l.length = f.natDegree := by
    rw [← hdegImpl, hs.natDegree_eq_card_roots, ← hl, Multiset.coe_card]
  refine ⟨fun i => l[(Fin.cast hlen.symm i : Fin l.length)], ?_⟩
  unfold AlgebraMapLeadingCoeffCondition
  rw [← leadingCoeff_map_of_injective hinj]
  conv_lhs => rw [hs.eq_prod_roots]
  congr 1
  rw [← hl, Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_fun_getElem]
  exact Fintype.prod_equiv (finCongr hlen) _ _ (fun i => rfl)

lemma adjoinEqRange {K : Type} [Field K] {d : ℕ} (f : ℤ[X]) (α : Fin d → K)
    (hα : AlgebraMapLeadingCoeffCondition f α) (σ : K →+* ℂ) (z : ℂ) (hz : z ∈ f.rootSet ℂ) : ∃ i, σ (α i) = z := by
  rw [mem_rootSet'] at hz
  obtain ⟨hNeInProof, logHeightLeFinrank⟩ := hz
  have hf : f ≠ 0 := by rintro rfl; exact hNeInProof (Polynomial.map_zero _)
  have hmapImpl : f.map (algebraMap ℤ ℂ) = (f.map (algebraMap ℤ K)).map σ := by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext_int _ _
  rw [aeval_def, ← eval_map, hmapImpl, hα, Polynomial.map_mul, map_C, Polynomial.map_prod,
    eval_mul, eval_C, eval_prod] at logHeightLeFinrank
  rcases mul_eq_zero.mp logHeightLeFinrank with h | h
  · exfalso
    simp only [eq_intCast, map_intCast, Int.cast_eq_zero, leadingCoeff_eq_zero] at h
    exact hf h
  · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h
    refine ⟨i, ?_⟩
    simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at hi
    exact (sub_eq_zero.mp hi).symm

lemma bound {E : Type} [Field E] [NumberField E] (hdpImpl : CharZeroFaithfulSMulCondition) (hmonicInProof : NumberFieldFinitePlaceCondition)
    (ε constantZeroImpl : ℝ) (hε : 0 < ε) (f : ℤ[X]) (N : ℕ) (q : ℚ)
    (hdivImpl : ∀ (mvPolynomialEval_2 : ℚ[X]) (α : Fin f.natDegree → E), Function.Injective α →
      mvPolynomialEval_2.map (algebraMap ℚ E) = ∏ i, (X - C (α i)) →
        diffHeight α / finrank ℚ E ≤
          (1 + ε) * (primeSum {w | ¬ MvPolynomialSubtypeCondition mvPolynomialEval_2 w} + Real.log |(NumberField.discr ℚ : ℝ)|) + constantZeroImpl)
    (hD : f.discr ≠ 0) (hN : 0 < N) (hq : q ≠ 0)
    (hw : ∀ (α : Fin f.natDegree → E) (w : FinitePlace E), AlgebraMapLeadingCoeffCondition f α →
      w (q : E) ≤ matrixIdentity_59 w.1 α ^ N)
    (hs : (f.map (algebraMap ℤ E)).Splits) (z1Impl z2Impl : ℂ) (hz1Impl : z1Impl ∈ f.rootSet ℂ)
    (hz2 : z2Impl ∈ f.rootSet ℂ) :
    ‖z1Impl - z2Impl‖ ≤ Real.exp constantZeroImpl * idealMembership (f.leadingCoeff * f.discr) ^ (1 + ε) * |(q : ℝ)| ^ (N : ℝ)⁻¹ := by
  have hradImpl := idealMembershipPos (f.leadingCoeff * f.discr)
  rcases eq_or_lt_of_le (norm_nonneg (z1Impl - z2Impl)) with h0 | hcpos
  · rw [← h0]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hradImpl _).le)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have rEqZero : f ≠ 0 := by
    rintro rfl; exact (mem_rootSet'.mp hz1Impl).1 (Polynomial.map_zero _)
  have hA0Impl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr rEqZero
  have hZE : (algebraMap ℚ E).comp (algebraMap ℤ ℚ) = algebraMap ℤ E := RingHom.ext_int _ _
  obtain ⟨α, hα⟩ := existsNatDegree_2 f hs
  have hInjectiveEqRingHom_2 : Function.Injective (algebraMap ℤ E) := RingHom.injective_int _
  have hInjectiveEqAlgebraMap_5 : Function.Injective (algebraMap ℚ E) := (algebraMap ℚ E).injective
  obtain ⟨-, polynomialInProof_117⟩ := hdpImpl ℤ E f f.natDegree α rEqZero hα
  set P := ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2 with hPdef
  have hP : P ≠ 0 := by
    intro h
    rw [h, mul_zero, map_eq_zero_iff _ hInjectiveEqRingHom_2] at polynomialInProof_117
    exact hD polynomialInProof_117
  have hinj : Function.Injective α := by
    intro i j hij
    by_contra hNeInProof
    apply hP
    rcases lt_or_gt_of_ne hNeInProof with h | h
    · exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_Ioi.mpr h) (by simp [hij]))
    · exact Finset.prod_eq_zero (Finset.mem_univ j)
        (Finset.prod_eq_zero (Finset.mem_Ioi.mpr h) (by simp [hij]))
  set mvPolynomialEval_2 : ℚ[X] := C ((f.leadingCoeff : ℚ)⁻¹) * f.map (algebraMap ℤ ℚ) with leadingCoeffAlgebraMap
  have hfQImpl : mvPolynomialEval_2.map (algebraMap ℚ E) = ∏ i, (X - C (α i)) := by
    have h1 : algebraMap ℚ E ((f.leadingCoeff : ℚ)⁻¹) * algebraMap ℤ E f.leadingCoeff = 1 := by
      simp [hA0Impl]
    rw [leadingCoeffAlgebraMap, Polynomial.map_mul, map_C, Polynomial.map_map, hZE, hα, ← mul_assoc, ← C_mul,
      h1, C_1, one_mul]
  have hmonic : mvPolynomialEval_2.Monic := by
    rw [Monic.def, leadingCoeffAlgebraMap, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_map_of_injective (RingHom.injective_int _)]
    simp [hA0Impl]
  have hByIdentity_547 : AlgebraMapLeadingCoeffCondition mvPolynomialEval_2 α := by
    rw [AlgebraMapLeadingCoeffCondition, hmonic.leadingCoeff, map_one, C_1, one_mul, hfQImpl]
  obtain ⟨-, hQP⟩ := hdpImpl ℚ E mvPolynomialEval_2 f.natDegree α hmonic.ne_zero hByIdentity_547
  rw [hmonic.leadingCoeff, map_one, one_pow, one_mul] at hQP
  have hDiscrEqDet : mvPolynomialEval_2.discr * (f.leadingCoeff : ℚ) ^ (2 * f.natDegree - 2) = (f.discr : ℚ) := by
    apply hInjectiveEqAlgebraMap_5
    rw [map_mul, hQP, map_pow, mul_comm]
    simpa using polynomialInProof_117.symm
  have hAD : f.leadingCoeff * f.discr ≠ 0 := mul_ne_zero hA0Impl hD
  obtain ⟨hTfin, hFactorialIdentity_2⟩ := hmonicInProof.2.2.2 _ hAD
  have hsub : {w : FinitePlace ℚ | ¬ MvPolynomialSubtypeCondition mvPolynomialEval_2 w} ⊆
      {w : FinitePlace ℚ | w ((f.leadingCoeff * f.discr : ℤ) : ℚ) < 1} := by
    intro w hw'
    simp only [Set.mem_ofPred_eq] at hw' ⊢
    by_contra hlt
    apply hw'
    have h1 : w ((f.leadingCoeff * f.discr : ℤ) : ℚ) = 1 :=
      le_antisymm (algebraMapLeOne_3 w _) (not_lt.mp hlt)
    rw [Int.cast_mul, map_mul] at h1
    have ha := algebraMapLeOne_3 w f.leadingCoeff
    have hb := algebraMapLeOne_3 w f.discr
    have ha0 : 0 ≤ w (f.leadingCoeff : ℚ) := by positivity
    have hb0Impl : 0 ≤ w (f.discr : ℚ) := by positivity
    have hA1 : w (f.leadingCoeff : ℚ) = 1 := le_antisymm ha (by nlinarith)
    have hD1 : w (f.discr : ℚ) = 1 := le_antisymm hb (by nlinarith)
    refine ⟨1, 0, 1, mvPolynomialEval_2, one_ne_zero, by simp, hmonic, fun i => ?_, ?_⟩
    · rw [leadingCoeffAlgebraMap, coeff_C_mul, coeff_map, map_mul, map_inv₀, hA1, inv_one, one_mul]
      simpa using algebraMapLeOne_3 w (f.coeff i)
    · have h2 := congrArg w hDiscrEqDet
      rw [map_mul, map_pow, hA1, one_pow, mul_one, hD1] at h2
      exact h2
  have hUnivGtGood : primeSum {w : FinitePlace ℚ | ¬ MvPolynomialSubtypeCondition mvPolynomialEval_2 w} ≤
      Real.log (idealMembership (f.leadingCoeff * f.discr)) := by
    rw [← hFactorialIdentity_2]
    exact (hmonicInProof.1 ℚ _ _).2 hTfin hsub
  have hAddSubgroupOf := hdivImpl mvPolynomialEval_2 α hinj hfQImpl
  rw [NumberField.discr_rat] at hAddSubgroupOf
  simp only [Int.cast_one, abs_one, Real.log_one, add_zero] at hAddSubgroupOf
  have logInProof_157 : diffHeight α / finrank ℚ E ≤
      (1 + ε) * Real.log (idealMembership (f.leadingCoeff * f.discr)) + constantZeroImpl := by
    have : (1 + ε) * primeSum {w : FinitePlace ℚ | ¬ MvPolynomialSubtypeCondition mvPolynomialEval_2 w} ≤
        (1 + ε) * Real.log (idealMembership (f.leadingCoeff * f.discr)) :=
      mul_le_mul_of_nonneg_left hUnivGtGood (by linarith)
    linarith
  let x : Fin f.natDegree × Fin f.natDegree → E := fun p => α p.1 - α p.2
  have hdiff : diffHeight α = Real.log (mulHeight x) := rfl
  have hOverBound : ∀ v : InfinitePlace E, ∃ p, v (x p) = ‖z1Impl - z2Impl‖ := by
    intro v
    obtain ⟨i, hi⟩ := adjoinEqRange f α hα v.embedding z1Impl hz1Impl
    obtain ⟨j, hj⟩ := adjoinEqRange f α hα v.embedding z2Impl hz2
    refine ⟨(i, j), ?_⟩
    rw [← InfinitePlace.norm_embedding_eq, map_sub, hi, hj]
  have hqv : ∀ v : InfinitePlace E, v (q : E) = |(q : ℝ)| := by
    intro v
    rw [← InfinitePlace.norm_embedding_eq, map_ratCast, Complex.norm_ratCast]
  obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace E))
  have hx : x ≠ 0 := by
    obtain ⟨p, hp⟩ := hOverBound v0
    intro h
    rw [h] at hp
    simp only [Pi.zero_apply, map_zero] at hp
    linarith
  have hCoeffEqPolynomial : (q : E) ≠ 0 := Rat.cast_ne_zero.mpr hq
  have hy : (q : E)⁻¹ • x ^ N ≠ 0 := by
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hx
    intro h
    have := congrFun h p
    simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero,
      inv_eq_zero, hCoeffEqPolynomial, false_or] at this
    exact hp (pow_eq_zero_iff hN.ne' |>.mp this)
  have polynomialEval_20 : mulHeight x ^ N = mulHeight ((q : E)⁻¹ • x ^ N) := by
    rw [mulHeight_smul_eq_mulHeight _ (inv_ne_zero hCoeffEqPolynomial), mulHeight_pow]
  rw [NumberField.mulHeight_eq hy] at polynomialEval_20
  obtain ⟨p0, -⟩ := Function.ne_iff.mp hx
  have : Nonempty (Fin f.natDegree × Fin f.natDegree) := ⟨p0⟩
  have hfin : 1 ≤ ∏ᶠ w : FinitePlace E, ⨆ p, w (((q : E)⁻¹ • x ^ N) p) := by
    refine one_le_finprod fun w => ?_
    have hwq := hw α w hα
    obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite (f := fun p => w (x p))
    have hLogExp : matrixIdentity_59 w.1 α = w (x p) := hp.symm
    rw [hLogExp] at hwq
    have hNeZeroIffDistinct_4 : 0 < w (q : E) := w.1.pos hCoeffEqPolynomial
    refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) p)
    rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, map_mul, map_inv₀, map_pow,
      le_inv_mul_iff₀ hNeZeroIffDistinct_4, mul_one]
    exact hwq
  have hExpBound_8 : (‖z1Impl - z2Impl‖ ^ N / |(q : ℝ)|) ^ finrank ℚ E ≤
      ∏ v : InfinitePlace E, (⨆ p, v (((q : E)⁻¹ • x ^ N) p)) ^ v.mult := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun v _ => by positivity) (fun v _ => ?_)
    refine pow_le_pow_left₀ (by positivity) ?_ _
    obtain ⟨p, hp⟩ := hOverBound v
    refine le_trans (le_of_eq ?_) (le_ciSup (Finite.bddAbove_range _) p)
    rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, map_mul, map_inv₀, map_pow, hp, hqv]
    ring
  have hmainImpl : (‖z1Impl - z2Impl‖ ^ N / |(q : ℝ)|) ^ finrank ℚ E ≤ mulHeight x ^ N := by
    rw [polynomialEval_20]
    refine hExpBound_8.trans (le_mul_of_one_le_right ?_ hfin)
    exact Finset.prod_nonneg fun v _ => pow_nonneg (Real.iSup_nonneg fun p => by positivity) _
  have hn : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.mpr finrank_pos
  have hLogBound : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hCastPosIdentity : 0 < |(q : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hq)
  have hH := mulHeight_pos x
  have differentiableOnEqExp := Real.log_le_log (by positivity) hmainImpl
  rw [Real.log_pow, Real.log_pow, Real.log_div (by positivity) hCastPosIdentity.ne', Real.log_pow] at differentiableOnEqExp
  rw [hdiff, div_le_iff₀ hn] at logInProof_157
  set L := Real.log (idealMembership (f.leadingCoeff * f.discr)) with hL
  set K := (1 + ε) * L + constantZeroImpl with hK
  have h1 : (finrank ℚ E : ℝ) * (N * Real.log ‖z1Impl - z2Impl‖ - Real.log |(q : ℝ)|) ≤
      finrank ℚ E * (N * K) := by nlinarith
  have h2 := le_of_mul_le_mul_left h1 hn
  have h3 : (N : ℝ) * Real.log ‖z1Impl - z2Impl‖ ≤ N * (K + Real.log |(q : ℝ)| * (N : ℝ)⁻¹) := by
    rw [mul_add, mul_comm (N : ℝ) (_ * _), mul_assoc, inv_mul_cancel₀ hLogBound.ne', mul_one]
    linarith
  have key := le_of_mul_le_mul_left h3 hLogBound
  rw [Real.rpow_def_of_pos hradImpl, Real.rpow_def_of_pos hCastPosIdentity, ← Real.exp_add, ← Real.exp_add]
  calc ‖z1Impl - z2Impl‖ = Real.exp (Real.log ‖z1Impl - z2Impl‖) := (Real.exp_log hcpos).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by rw [← hL]; linarith)

end rothCondition_2


theorem rothCondition_2 : RothCondition_3 := by
  intro hdpImpl hmonicInProof hdivImpl d ε hε
  obtain ⟨constantZeroImpl, hB0⟩ := hdivImpl d 1 ε hε
  refine ⟨Real.exp constantZeroImpl, (Real.exp_pos _).le, ?_⟩
  intro f N q hd hD hN hq hw z1Impl hz1Impl z2Impl hz2
  subst hd
  let E := SplittingField (f.map (algebraMap ℤ ℚ))
  have : NumberField E := {}
  have hs : (f.map (algebraMap ℤ E)).Splits := by
    rw [show algebraMap ℤ E = (algebraMap ℚ E).comp (algebraMap ℤ ℚ) from RingHom.ext_int _ _,
      ← Polynomial.map_map]
    exact SplittingField.splits _
  exact rothCondition_2.bound hdpImpl hmonicInProof ε constantZeroImpl hε f N q
    (fun mvPolynomialEval_2 α => hB0 ℚ E (by simp) mvPolynomialEval_2 α) hD hN hq (hw E) hs z1Impl z2Impl hz1Impl hz2

end Arithmetic.MilnorWood.CoversAndRothBounds
