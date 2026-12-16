import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.LogGeneralType.PowLeAdd
import P.ArithmeticHyperbolicity.LogGeneralType.BallLogIdentity
import P.ArithmeticHyperbolicity.LogGeneralType.CircleAverageLeN
import P.ArithmeticHyperbolicity.LogGeneralType.SpaceLeBallLog

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic

variable {N n : ℕ}

open CircleAverageEqIntegralAddTheory DerivSmulDerivPiTheory CircleAverageFunSumCircleAverageTheory CircleAverageNonnegOfNonnegFderivTheory

theorem formHeightMax : ArithmeticHyperbolicCondition_12 := by
  intro _ closedBallInProof_4 fderivInProof_19 _ formHeightImpl valuationCondition_92 filterInProof_55 finInfLeD formHeightInProof_18 formHeightInProof_19 formHeightInProof_21 N n C δ φ hδ hsup
  have hφ : ContDiffOnCondition φ := hsup.1
  obtain ⟨A₀, hA₀⟩ := filterInProof_55 N n C δ φ hsup
  have hA₁ : 0 ≤ max A₀ 0 := le_max_right _ _
  refine ⟨(2 * n + 1) * max A₀ 0, ?_⟩
  intro T ε hε η hη
  obtain ⟨Tn, hTn⟩ := valuationCondition_92 N n C.toCone T
  obtain ⟨submoduleInProof_49, hExpIdentity_3⟩ := hA₀ Tn
  obtain ⟨ρ, hρ, filterEmb, hT₄⟩ := finInfLeD N n C.toCone (max Tn (3 * |submoduleInProof_49| + 2 * submoduleInProof_49 ^ 2 * (volume (ball (0 : ℂ) 1)).toReal))
  obtain ⟨hMulLeMulIdentity_3, hRepIdentity_3⟩ := formHeightInProof_21 N (max (max Tn (3 * |submoduleInProof_49| + 2 * submoduleInProof_49 ^ 2 * (volume (ball (0 : ℂ) 1)).toReal)) (N * Tn))
  set artinLSeriesFilter := 3 * |submoduleInProof_49| + 2 * submoduleInProof_49 ^ 2 * (volume (ball (0 : ℂ) 1)).toReal with hTvImpl
  set IntermediateFieldLeAntisymmIffClass := max (max Tn artinLSeriesFilter) (N * Tn) with hTe
  set sumEqSub := max (max IntermediateFieldLeAntisymmIffClass filterEmb) hMulLeMulIdentity_3 with hEvalGtInl
  have hLeTransIdentity_109 : Tn ≤ sumEqSub := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hLeTransIdentity_163 : artinLSeriesFilter ≤ sumEqSub := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hLeTransIdentity_111 : filterEmb ≤ sumEqSub := le_trans (le_max_right _ _) (le_max_left _ _)
  have hLeMaxRightIdentity_24 : hMulLeMulIdentity_3 ≤ sumEqSub := le_max_right _ _
  set η' := η / ((n + 1) * (2 + ε)) with cellInProof_7
  have existsCongr : 0 < η' := by positivity
  have logHeightLeFinrank := ((formHeightInProof_18 N n C δ φ ρ sumEqSub hφ hρ η' existsCongr).and (formHeightInProof_19 N n C.toCone ρ sumEqSub hρ η' existsCongr)).and
    (Ioo_mem_nhdsGT hρ)
  obtain ⟨s, ⟨hsC, insertInProof_7⟩, hs⟩ := logHeightLeFinrank.exists
  have hs0 : 0 < s := hs.1
  refine ⟨s ^ 2 * η', by positivity, ?_⟩
  intro x X B L indepInProof_44 hadm hmax
  obtain ⟨specCommRingCat_9, L', hValueNonneg_4, hF1Impl, hSphereMembership_2, residueEqZero_2⟩ := hTn X B L indepInProof_44
  set X₁ : ℂ → Space N := fun z => exp (specCommRingCat_9 z) • X z with hX₁
  have hOneStrictBound_4 : AnalyticOnNhd ℂ X (closedBall 0 1) := indepInProof_44.2.1.1
  have hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.pts := fun z hz => (indepInProof_44.1 z hz).1.1
  have hAnalyticOnNhdIdentity_6 : AnalyticOnNhd ℂ X₁ (closedBall 0 1) := hF1Impl.2.1.1
  have hPtsIdentity_3 : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ∈ C.pts := fun z hz => (hF1Impl.1 z hz).1.1
  obtain ⟨hFormHeightExp_3, hFormHeightExp_2, hFormHeightExp⟩ := ballLogIdentity formHeightImpl fderivInProof_19 C (δ := δ) hφ hOneStrictBound_4 (e := fun z => exp (specCommRingCat_9 z))
    (fun z hz => (hValueNonneg_4 z hz).cexp) (fun z _ => Complex.exp_ne_zero _) hXC
  obtain ⟨c₀, hc₀⟩ := hadm.2.1
  have hadm1 : C.NatAbsMinCondition x X₁ := hFormHeightExp_3 x ⟨c₀, hc₀⟩
  have hMvPolynomialEqBy_14 : C.mvPolynomialInProof_4 δ φ ε X ≤ C.mvPolynomialInProof_4 δ φ ε X₁ := by
    simp only [ConeSpaceToConeEqnData.mvPolynomialInProof_4]
    have h3 : measurableEqCons (X₁ 0) (deriv X₁ 0) = measurableEqCons (X 0) (deriv X 0) := hFormHeightExp
    have h2 : C.ballLog δ φ X₁ = C.ballLog δ φ X := hFormHeightExp_2
    rw [h3, h2]
    nlinarith [residueEqZero_2, hε]
  have hMaxEqLeTrans_2 : ∀ Y, C.NatAbsMinCondition x Y → C.mvPolynomialInProof_4 δ φ ε Y ≤ C.mvPolynomialInProof_4 δ φ ε X₁ + s ^ 2 * η' :=
    fun Y hY => (hmax Y hY).trans (by linarith)
  obtain ⟨b, hStepEqLeISup, hbF, hbSImpl, hbIImpl⟩ := hExpIdentity_3 X₁ B L' hF1Impl hSphereMembership_2
  have hba : AnalyticOnNhd ℂ b (closedBall 0 1) := hStepEqLeISup.1
  have hSpaceInProof : ∀ y : Space N, y ≠ 0 → ∀ V, 0 ≤ measurableEqCons y V := fun y hy V => ((fderivInProof_19 N 0).2 y hy).2 V |>.2.1
  have hClosedBall_3 : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ≠ 0 := fun z hz => (hPtsIdentity_3 z hz).1
  have hMaxEqLeMaxLeft_3 : A₀ ≤ max A₀ 0 := le_max_left _ _
  have hVBImpl : ∀ j, AnalyticOnNhdClosedBallCondition sumEqSub (fun z => z • b z j) ∧ deriv (fun z => z • b z j) 0 = b 0 j := fun j =>
    ⟨arithmeticHyperbolic_2 (volumeIdentity_6 hStepEqLeISup j).1 hLeTransIdentity_163, (volumeIdentity_6 hStepEqLeISup j).2⟩
  have hNormLeT_2 : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, C.EqnCondition (X₁ z) (z • b z j) := by
    intro j z hz i
    have := (hbF z hz).2.1 j.succ i
    simp only [Fin.cons_succ] at this
    rw [dotProduct_smul, this, smul_zero]
  have hEqnConditionIdentity_2 : C.EqnCondition_2 sumEqSub X₁ B L' := arithmeticHyperbolic_4 hF1Impl hLeTransIdentity_109
  have hCircleAverage_7 : ∀ j, ∃ Y, C.AddSubmonoidIsOpenIsOpenAnalyticOn ρ filterEmb X₁ (fun z => z • b z j) Y := fun j =>
    hT₄ X₁ B L' _ (arithmeticHyperbolic_4 hF1Impl (le_max_left _ _)) (arithmeticHyperbolic_2 (volumeIdentity_6 hStepEqLeISup j).1 (le_max_right _ _))
      (by simp) (hNormLeT_2 j)
  choose Y hY using hCircleAverage_7
  have hStarIdentity_2 : ∀ j, C.AddSubmonoidIsOpenIsOpenAnalyticOn ρ sumEqSub X₁ (fun z => z • b z j) (Y j) := fun j => arithmeticHyperbolic_9 (hY j) hLeTransIdentity_111
  have hMaxIdentity_24 : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ IntermediateFieldLeAntisymmIffClass * ‖X₁ z‖ := fun z hz =>
    (oneLeNorm_2 hF1Impl z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hAnalyticOnNhdBound : ∀ j, ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a (closedBall 0 1) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ hMulLeMulIdentity_3 ∧
      ballDetIdentity_2 X₁ (fun z => z • b z j) a ≤
        (∫ z in ball (0 : ℂ) 1, fderivInProof (fun t => measurableEqCons (X₁ t) (t • b t j)) z 1) + 2 * max A₀ 0 * ballDetIdentity X₁ := by
    intro j
    refine hRepIdentity_3 X₁ (fun z => z • b z j) (max A₀ 0) (arithmeticHyperbolic_2 hF1Impl.2.1 ((le_max_left _ _).trans (le_max_left _ _)))
      (arithmeticHyperbolic_2 (volumeIdentity_6 hStepEqLeISup j).1 ((le_max_right _ _).trans (le_max_left _ _))) hMaxIdentity_24 ?_
    intro z hz
    refine ⟨hSphereMembership_2 z hz, ?_⟩
    have hz1Impl : ‖z‖ = 1 := by simpa using hz
    have hzcImpl := sphere_subset_closedBall hz
    rw [arithmeticHyperbolicEq, hz1Impl, one_pow, one_mul]
    refine le_trans ?_ ((hbSImpl z hz).2.1.trans hMaxEqLeMaxLeft_3)
    exact Finset.single_le_sum (f := fun j => measurableEqCons (X₁ z) (b z j)) (fun i _ => hSpaceInProof _ (hClosedBall_3 z hzcImpl) _)
      (Finset.mem_univ j)
  choose a ha₁ ha₂ ha₃ using hAnalyticOnNhdBound
  have hstepImpl : ∀ j, measurableEqCons (X₁ 0) (b 0 j) ≤ Real.circleAverage (fun z => C.natDegreeIdentity δ φ (X₁ z) (z • b z j)) 0 1 +
      2 * η' + ε * (ballDetIdentity_2 X₁ (fun z => z • b z j) (a j) + η') := by
    intro j
    obtain ⟨hCIdentity_3, hCNotMemAdjoin⟩ := hsC X₁ B L' _ (Y j) hEqnConditionIdentity_2 (hVBImpl j).1 (hStarIdentity_2 j)
    obtain ⟨heI, germInProof_15⟩ := insertInProof_7 X₁ B L' _ (Y j) (a j) hEqnConditionIdentity_2 (hVBImpl j).1 (hStarIdentity_2 j) (ha₁ j) ((ha₂ j).trans hLeMaxRightIdentity_24)
    have key := powLeAdd_11 (y := X₁ 0) (W := deriv X₁ 0) (U := b 0 j) (G := C.mvPolynomialInProof_4 δ φ ε X₁)
      (θ := s ^ 2 * η') hε.le hCIdentity_3 heI ?_ hCNotMemAdjoin germInProof_15
    · simp only [ConeSpaceToConeEqnData.mvPolynomialInProof_4] at key
      have hs2Impl : 0 < s ^ 2 := by positivity
      have : s ^ 2 * (measurableEqCons (X₁ 0) (b 0 j) - (Real.circleAverage (fun z => C.natDegreeIdentity δ φ (X₁ z) (z • b z j)) 0 1 +
          2 * η' + ε * (ballDetIdentity_2 X₁ (fun z => z • b z j) (a j) + η'))) ≤ 0 := by nlinarith
      nlinarith
    intro t ht
    have hNormEqHt : t ∈ ball (0 : ℂ) ρ := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hs0] at ht
      rw [mem_ball_zero_iff, ht]; exact hs.2
    obtain ⟨hLamIdentity, hClosedBallMembership_2, hY0Impl, differentiableOnBall_3⟩ := analyticOnNhdEqDeriv (hStarIdentity_2 j) hNormEqHt
    obtain ⟨hz1Impl, hz2, hz3⟩ := ballLogIdentity formHeightImpl fderivInProof_19 C (δ := δ) hφ hLamIdentity (e := fun z => exp (-t * a j z))
      (fun z hz => ((analyticAt_const.mul (ha₁ j z hz))).cexp) (fun z _ => Complex.exp_ne_zero _) hClosedBallMembership_2
    have hExpIdentity_54 := hz1Impl x ⟨exp (specCommRingCat_9 0) * c₀, by rw [hY0Impl]; simp only [X₁, hc₀, smul_smul]⟩
    have hg := hMaxEqLeTrans_2 _ hExpIdentity_54
    simp only [ConeSpaceToConeEqnData.mvPolynomialInProof_4] at hg
    have e2 : C.ballLog δ φ (fun z => exp (-t * a j z) • Y j t z) = C.ballLog δ φ (Y j t) := hz2
    have e3Impl : measurableEqCons ((fun z => exp (-t * a j z) • Y j t z) 0) (deriv (fun z => exp (-t * a j z) • Y j t z) 0) =
        measurableEqCons (X₁ 0) (deriv X₁ 0 + t • b 0 j) := by
      rw [show (fun z => exp (-t * a j z) • Y j t z) 0 = exp (-t * a j 0) • Y j t 0 from rfl, hz3, hY0Impl, differentiableOnBall_3,
        (hVBImpl j).2]
    rw [e2, e3Impl] at hg
    simpa [ConeSpaceToConeEqnData.mvPolynomialInProof_4] using hg
  have hMvPolynomialEval := circleAverageLeN formHeightImpl C (δ := δ) hφ hAnalyticOnNhdIdentity_6 hba hPtsIdentity_3 (fun z hz => (hbSImpl z hz).1)
  have hE1 := valueNonneg_68 X₁
  have liminfInProof : ∑ j, ballDetIdentity_2 X₁ (fun z => z • b z j) (a j) ≤ (2 * n + 1) * max A₀ 0 * (1 + ballDetIdentity X₁) := by
    have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => ha₃ j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_right hMaxEqLeMaxLeft_3 (by linarith : (0:ℝ) ≤ 1 + ballDetIdentity X₁), mul_nonneg hA₁ hE1]
  have hS := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hstepImpl j)
  have hsplit : ∑ j, (Real.circleAverage (fun z => C.natDegreeIdentity δ φ (X₁ z) (z • b z j)) 0 1 + 2 * η' +
      ε * (ballDetIdentity_2 X₁ (fun z => z • b z j) (a j) + η')) =
      ∑ j, Real.circleAverage (fun z => C.natDegreeIdentity δ φ (X₁ z) (z • b z j)) 0 1 +
        ε * ∑ j, ballDetIdentity_2 X₁ (fun z => z • b z j) (a j) + n * ((2 + ε) * η') := by
    rw [Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
    ring
  rw [hsplit] at hS
  have hMulLeMulOfNonnegLeftIdentity_24 := mul_le_mul_of_nonneg_left liminfInProof hε.le
  have hEE : (2 * n + 1) * max A₀ 0 * (1 + ballDetIdentity X₁) ≤ (2 * n + 1) * max A₀ 0 * (1 + ballDetIdentity X) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hMulLeMulOfNonnegLeftIdentity_28 := mul_le_mul_of_nonneg_left hEE hε.le
  have hCardEqBy_17 : (n : ℝ) * ((2 + ε) * η') ≤ η := by
    have : (n : ℝ) * ((2 + ε) * η') = n / (n + 1) * η := by
      rw [cellInProof_7]; field_simp
    rw [this]
    have : (n : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  have h00Impl : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hg0 : 0 < cardEqT (Fin.cons (X₁ 0) (b 0) : Fin (n + 1) → Space N) :=
    ((fderivInProof_19 N (n + 1)).1 _).2.1.2 (hbF 0 h00Impl).2.2
  have phiInProof_4 := logCons fderivInProof_19 (hClosedBall_3 0 h00Impl) hg0
  have hlowImpl := spaceLeBallLog formHeightImpl C hφ hAnalyticOnNhdIdentity_6 hba hbF (fun z hz => ⟨hSphereMembership_2 z hz, (hbSImpl z hz).2.2⟩)
  have hcmp := ballLogBound formHeightImpl fderivInProof_19 closedBallInProof_4 C hδ hφ hAnalyticOnNhdIdentity_6 hPtsIdentity_3
  have sumSubtypeAddSumSubtype_2 : φ (X₁ 0) = φ x := by
    have hc : c₀ ≠ 0 := by
      rintro rfl
      exact (hXC 0 h00Impl).1 (by rw [hc₀, zero_smul])
    rw [show X₁ 0 = (exp (specCommRingCat_9 0) * c₀) • x by simp only [X₁, hc₀, smul_smul]]
    exact hφ.2 _ _ (mul_ne_zero (Complex.exp_ne_zero _) hc)
  have h2 : C.ballLog δ φ X₁ = C.ballLog δ φ X := hFormHeightExp_2
  rw [sumSubtypeAddSumSubtype_2] at hlowImpl
  have hfin : (n : ℝ) - ∑ j, measurableEqCons (X₁ 0) (b 0 j) ≤ φ x + C.ballLog δ φ X := by
    linarith [phiInProof_4, hlowImpl, hcmp, h2]
  linarith [hS, hMvPolynomialEval, hMulLeMulOfNonnegLeftIdentity_24, hMulLeMulOfNonnegLeftIdentity_28, hCardEqBy_17, hfin]

end Arithmetic.Hyperbolic
