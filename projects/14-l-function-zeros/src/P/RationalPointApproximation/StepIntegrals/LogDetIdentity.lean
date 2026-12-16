module

public import P.RationalPointApproximation.StepIntegrals.FoundationsLemmas
public import P.RationalPointApproximation.StepIntegrals.DistDistComm
public import P.RationalPointApproximation.StepIntegrals.AddLePow

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry
open scoped NNReal

variable {𝔏 : Type*} [CompleteRankLattice 𝔏] {X : Type*} [MetricSpace X]

def ComputableMultisetCondition (Y : Finset (L2Filtration 𝔏)) (P : Finset (L2Filtration 𝔏 × L2Filtration 𝔏)) (r : ℝ) : Prop :=
  (∀ y ∈ Y, CardFilterCondition y ∧ radius y ≤ r) ∧ ∀ p ∈ P, p.1 ∈ Y ∧ p.2 ∈ Y ∧ StepConditionCondition p.2

def MatrixCondition_29 (Y : Finset (L2Filtration 𝔏)) (r' κ : ℝ) (IntegralIdentityLogCondition : Set (L2Filtration 𝔏)) : Prop :=
  ∀ z ∈ IntegralIdentityLogCondition, CardFilterCondition z ∧ StepConditionCondition z ∧ radius z ≤ r' ∧ ∀ y ∈ Y, |conePairing y z| ≤ κ

namespace MetricSpaceStepConditionConcaveOn

structure DerivationIntermediateFieldCondition (S : MetricSpaceStepConditionConcaveOn 𝔏 X) (IntegralIdentityLogCondition : Set (L2Filtration 𝔏)) (Y : Finset (L2Filtration 𝔏))
    (P : Finset (L2Filtration 𝔏 × L2Filtration 𝔏)) (e ε : ℝ) (Λ : X) : Prop where
  subBound_2 : ∀ μ ∈ S.relationGt IntegralIdentityLogCondition Λ 2, ∀ y ∈ Y, S.mvPolynomialInProof_4 Λ y μ ≤ e
  hSubBound : ∀ μ ∈ S.relationGt IntegralIdentityLogCondition Λ 2, ∀ p ∈ P, |S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)| ≤ ε

namespace Choice

open ArtinLSeries.PlaceApproximation.MetricSpaceStepConditionConcaveOn.HnNTheory

variable (S : MetricSpaceStepConditionConcaveOn 𝔏 X)

variable {Y : Finset (L2Filtration 𝔏)} {P : Finset (L2Filtration 𝔏 × L2Filtration 𝔏)} {IntegralIdentityLogCondition : Set (L2Filtration 𝔏)} {r r' κ : ℝ}

theorem mvPolynomialBound_34 (hA : MatrixCondition_29 Y r' κ IntegralIdentityLogCondition) {n : X} (hn : n ∈ S.BsImpl) {y : L2Filtration 𝔏} (hy : y ∈ Y)
    (hyc : CardFilterCondition y) {z : L2Filtration 𝔏} (hz : z ∈ IntegralIdentityLogCondition) : -κ ≤ S.mvPolynomialInProof_4 n y (S.R n z) := by
  obtain ⟨hzcImpl, -, -, hMatrixIdentity_239⟩ := hA z hz
  have h1 := S.hMatrixBound_7 n hn y z hyc hzcImpl
  have h2 := (abs_le.mp (hMatrixIdentity_239 y hy)).1
  simp only [mvPolynomialInProof_4]
  linarith

theorem mulLeMvPolynomial_2 (hL : ComputableMultisetCondition Y P r) (hA : MatrixCondition_29 Y r' κ IntegralIdentityLogCondition) (hκ : 0 ≤ κ) {Λ : X}
    (hΛ : Λ ∈ S.BsImpl) {μ : X} (hμ : μ ∈ S.relationGt IntegralIdentityLogCondition Λ 2) {y : L2Filtration 𝔏} (hy : y ∈ Y) :
    -(2 * κ) ≤ S.mvPolynomialInProof_4 Λ y μ := by
  have hyc := (hL.1 y hy).1
  rcases hnInlMem S hμ with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, rfl⟩
  · simp only [mvPolynomialInProof_4, sub_self]
    linarith
  · linarith [mvPolynomialBound_34 S hA hΛ hy hyc hz]
  · obtain ⟨hzcImpl, ⟨a, ha⟩, -⟩ := hA z hz
    have hn1 : S.R Λ z ∈ S.BsImpl := S.stepCondition_10 Λ hΛ z hzcImpl a ha
    have h1 := mvPolynomialBound_34 S hA hΛ hy hyc hz
    have h2 := mvPolynomialBound_34 S hA hn1 hy hyc hw
    simp only [mvPolynomialInProof_4] at h1 h2 ⊢
    linarith

theorem distLeMul_94 (hA : MatrixCondition_29 Y r' κ IntegralIdentityLogCondition) (hr' : 0 ≤ r') {Λ : X} (hΛ : Λ ∈ S.BsImpl)
    {μ : X} (hμ : μ ∈ S.relationGt IntegralIdentityLogCondition Λ 2) : dist μ Λ ≤ 2 * r' := by
  rcases hnInlMem S hμ with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, rfl⟩
  · rw [dist_self]
    linarith
  · obtain ⟨hzcImpl, -, hzr, -⟩ := hA z hz
    rw [S.hDistIdentity_4 Λ hΛ z hzcImpl]
    linarith
  · obtain ⟨hzcImpl, ⟨a, ha⟩, hzr, -⟩ := hA z hz
    obtain ⟨hwc, -, hwr, -⟩ := hA w hw
    have hn1 : S.R Λ z ∈ S.BsImpl := S.stepCondition_10 Λ hΛ z hzcImpl a ha
    have h := dist_triangle (S.R (S.R Λ z) w) (S.R Λ z) Λ
    rw [S.hDistIdentity_4 _ hn1 w hwc, S.hDistIdentity_4 Λ hΛ z hzcImpl] at h
    linarith

theorem hZMembership_2 (hL : ComputableMultisetCondition Y P r) (hA : MatrixCondition_29 Y r' κ IntegralIdentityLogCondition) (hr : 0 ≤ r) (hr' : 0 ≤ r')
    {Λ : X} (hΛ : Λ ∈ S.BsImpl) {μ : X} (hμ : μ ∈ S.relationGt IntegralIdentityLogCondition Λ 2) {p : L2Filtration 𝔏 × L2Filtration 𝔏} (hp : p ∈ P) :
    |S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)| ≤ r * (2 * r') := by
  have hAdm : ∀ z ∈ IntegralIdentityLogCondition, CardFilterCondition z ∧ StepConditionCondition z := fun z hz => ⟨(hA z hz).1, (hA z hz).2.1⟩
  have hμB := S.relationGtInclusion hAdm hΛ 2 hμ
  obtain ⟨hy, hu, -⟩ := hL.2 p hp
  obtain ⟨hyc, hyr⟩ := hL.1 _ hy
  have huc := (hL.1 _ hu).1
  have hl := distDistComm S (S.hZMembership μ hμB _ huc) (S.hZMembership Λ hΛ _ huc) hyc
  have hd := (S.hDistBound_7 μ hμB Λ hΛ _ huc).trans (distLeMul_94 S hA hr' hΛ hμ)
  exact hl.trans (mul_le_mul hyr hd dist_nonneg hr)

theorem expBound_42 (hL : ComputableMultisetCondition Y P r) (hA : MatrixCondition_29 Y r' κ IntegralIdentityLogCondition) (hr' : 1 ≤ r') {n : X}
    (hn : n ∈ S.BsImpl) {p : L2Filtration 𝔏 × L2Filtration 𝔏} (hp : p ∈ P) {z : L2Filtration 𝔏} (hz : z ∈ IntegralIdentityLogCondition) {e' : ℝ}
    (heImpl : S.mvPolynomialInProof_4 n p.2 (S.R n z) ≤ e') (hAddLeOne_3 : e' + κ ≤ 1) :
    S.b p.1 (S.R n p.2) - (κ + r * (5 * √r' * (e' + κ) ^ (1 / 4 : ℝ))) ≤
      S.b p.1 (S.R (S.R n z) p.2) := by
  obtain ⟨hy, hu, hubImpl⟩ := hL.2 p hp
  obtain ⟨hyc, hyr⟩ := hL.1 _ hy
  have huc := (hL.1 _ hu).1
  obtain ⟨hzcImpl, hzb, hzr, hMatrixIdentity_239⟩ := hA z hz
  have hnz : S.R n z ∈ S.BsImpl := by
    obtain ⟨a, ha⟩ := hzb
    exact S.stepCondition_10 n hn z hzcImpl a ha
  have hnuImpl : S.R n p.2 ∈ S.BsImpl := by
    obtain ⟨a, ha⟩ := hubImpl
    exact S.stepCondition_10 n hn _ huc a ha
  have hd := S.distLePow_21 hn huc hzcImpl hubImpl hzb (hMatrixIdentity_239 _ hu) heImpl hAddLeOne_3 hzr hr'
  have hl := distDistComm S (S.hZMembership _ hnz _ huc) (S.hZMembership _ hnuImpl _ hzcImpl) hyc
  have finiteIndexInProof_16 := S.hMatrixBound_7 _ hnuImpl p.1 z hyc hzcImpl
  have hip := (abs_le.mp (hMatrixIdentity_239 _ hy)).1
  have hr0 : 0 ≤ r := (dist_nonneg : (0 : ℝ) ≤ dist p.1 0).trans hyr
  have hm := mul_le_mul hyr hd dist_nonneg hr0
  have hl' := (abs_le.mp hl).1
  linarith

theorem powBoundInProof_952 (hL : ComputableMultisetCondition Y P r) (hA : MatrixCondition_29 Y r' κ IntegralIdentityLogCondition) (hr : 0 ≤ r) (hr' : 1 ≤ r')
    (hκ : 0 ≤ κ) {e : ℝ} (he : 0 ≤ e) (hAddLeOne_2 : e + 2 * κ ≤ 1) {Λ : X} (hΛ : Λ ∈ S.BsImpl)
    (hS1 : ∀ μ ∈ S.relationGt IntegralIdentityLogCondition Λ 2, ∀ y ∈ Y, S.mvPolynomialInProof_4 Λ y μ ≤ e) {μ : X} (hμ : μ ∈ S.relationGt IntegralIdentityLogCondition Λ 2)
    {p : L2Filtration 𝔏 × L2Filtration 𝔏} (hp : p ∈ P) :
    S.b p.1 (S.R Λ p.2) - 2 * (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) ≤
      S.b p.1 (S.R μ p.2) := by
  have hu : p.2 ∈ Y := (hL.2 p hp).2.1
  have huc := (hL.1 _ hu).1
  have hw0 : 0 ≤ (e + 2 * κ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hc0 : 0 ≤ κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ)) :=
    add_nonneg hκ (mul_nonneg hr (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hw0))
  have hmono : r * (5 * √r' * (e + κ) ^ (1 / 4 : ℝ)) ≤ r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) hr
  have honeImpl : ∀ z ∈ IntegralIdentityLogCondition, S.b p.1 (S.R Λ p.2) - (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) ≤
      S.b p.1 (S.R (S.R Λ z) p.2) := by
    intro z hz
    have hmem : S.R Λ z ∈ S.relationGt IntegralIdentityLogCondition Λ 2 := Or.inl (Or.inr ⟨Λ, Set.mem_singleton Λ, z, hz, rfl⟩)
    have h := expBound_42 S hL hA hr' hΛ hp hz (hS1 _ hmem _ hu) (by linarith)
    linarith
  rcases hnInlMem S hμ with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, rfl⟩
  · linarith
  · linarith [honeImpl z hz]
  · obtain ⟨hzcImpl, ⟨a, ha⟩, -⟩ := hA z hz
    have hn1 : S.R Λ z ∈ S.BsImpl := S.stepCondition_10 Λ hΛ z hzcImpl a ha
    have h1 := hS1 _ hμ _ hu
    have h2 := mvPolynomialBound_34 S hA hΛ hu huc hz
    have hg : S.mvPolynomialInProof_4 (S.R Λ z) p.2 (S.R (S.R Λ z) w) ≤ e + κ := by
      simp only [mvPolynomialInProof_4] at h1 h2 ⊢
      linarith
    have h3 := expBound_42 S hL hA hr' hn1 hp hw hg (by linarith)
    rw [show e + κ + κ = e + 2 * κ by ring] at h3
    linarith [honeImpl z hz]

def logDetIdentity (Y : Finset (L2Filtration 𝔏)) (P : Finset (L2Filtration 𝔏 × L2Filtration 𝔏)) (a : ℝ) (n : X) : ℝ :=
  a * ∑ y ∈ Y, S.b y n + ∑ p ∈ P, S.b p.1 (S.R n p.2)

theorem addBound_561 (hL : ComputableMultisetCondition Y P r) {N H a : ℝ} (hY : (Y.card : ℝ) ≤ N) (hP : (P.card : ℝ) ≤ N)
    (hH : 0 ≤ H) (ha : 0 ≤ a) (hr : 0 ≤ r) {n : X} (hn : n ∈ S.BsImpl) (hb : ∀ y ∈ Y, S.b y n ≤ H) :
    logDetIdentity S Y P a n ≤ a * (N * H) + N * (H + r * r) := by
  have h1 : ∑ y ∈ Y, S.b y n ≤ N * H := by
    calc ∑ y ∈ Y, S.b y n ≤ ∑ _y ∈ Y, H := Finset.sum_le_sum hb
      _ = Y.card * H := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * H := mul_le_mul_of_nonneg_right hY hH
  have h2 : ∑ p ∈ P, S.b p.1 (S.R n p.2) ≤ N * (H + r * r) := by
    calc ∑ p ∈ P, S.b p.1 (S.R n p.2) ≤ ∑ _p ∈ P, (H + r * r) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hy, hu, -⟩ := hL.2 p hp
          obtain ⟨hyc, hyr⟩ := hL.1 _ hy
          obtain ⟨huc, valueNeZero_14⟩ := hL.1 _ hu
          have hl := distDistComm S (S.hZMembership n hn _ huc) (S.hZInclusion hn) hyc
          rw [S.hDistIdentity_4 n hn _ huc] at hl
          have hm := mul_le_mul hyr valueNeZero_14 (dist_nonneg : (0 : ℝ) ≤ dist p.2 0) hr
          have hbnImpl := hb _ hy
          have hl' := (abs_le.mp hl).2
          linarith
      _ = P.card * (H + r * r) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (H + r * r) := mul_le_mul_of_nonneg_right hP (by nlinarith)
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  simp only [logDetIdentity]
  linarith

theorem mulBoundInProof_452 (hL : ComputableMultisetCondition Y P r) {N a : ℝ} (hP : (P.card : ℝ) ≤ N) (hr : 0 ≤ r) {o : X}
    (ho : o ∈ S.BsImpl) (hb0Impl : ∀ y ∈ Y, S.b y o = 0) : -(N * (r * r)) ≤ logDetIdentity S Y P a o := by
  have h1 : ∑ y ∈ Y, S.b y o = 0 := Finset.sum_eq_zero hb0Impl
  have h2 : ∑ _p ∈ P, (-(r * r)) ≤ ∑ p ∈ P, S.b p.1 (S.R o p.2) := by
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hy, hu, -⟩ := hL.2 p hp
    obtain ⟨hyc, hyr⟩ := hL.1 _ hy
    obtain ⟨huc, valueNeZero_14⟩ := hL.1 _ hu
    have hl := distDistComm S (S.hZMembership o ho _ huc) (S.hZInclusion ho) hyc
    rw [S.hDistIdentity_4 o ho _ huc, hb0Impl _ hy] at hl
    have hm := mul_le_mul hyr valueNeZero_14 (dist_nonneg : (0 : ℝ) ≤ dist p.2 0) hr
    have hl' := (abs_le.mp hl).1
    linarith
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have h3 := mul_le_mul_of_nonneg_right hP (mul_self_nonneg r)
  simp only [logDetIdentity]
  rw [h1, mul_zero, zero_add]
  linarith

theorem addBound_501 (hL : ComputableMultisetCondition Y P r) (hA : MatrixCondition_29 Y r' κ IntegralIdentityLogCondition) {N a e ε : ℝ}
    (hY : (Y.card : ℝ) ≤ N) (hP : (P.card : ℝ) ≤ N) (hN : 1 ≤ N) (hr : 0 ≤ r) (hr' : 1 ≤ r')
    (hκ : 0 ≤ κ) (he : 0 ≤ e) (ha : 0 ≤ a) (hAddLeOne_2 : e + 2 * κ ≤ 1)
    (h1 : 2 * N * r * r' + ε / 2 + 2 * κ * N * a ≤ a * e)
    (h2 : 2 * N * (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) + 2 * κ * N * a ≤ ε / 2)
    {Λ : X} (hΛ : Λ ∈ S.BsImpl) (hns : ¬ S.DerivationIntermediateFieldCondition IntegralIdentityLogCondition Y P e ε Λ) :
    ∃ μ ∈ S.relationGt IntegralIdentityLogCondition Λ 2, logDetIdentity S Y P a Λ + ε / 2 ≤ logDetIdentity S Y P a μ := by
  have hdiff : ∀ μ, logDetIdentity S Y P a μ - logDetIdentity S Y P a Λ =
      a * ∑ y ∈ Y, S.mvPolynomialInProof_4 Λ y μ + ∑ p ∈ P, (S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)) := by
    intro μ
    simp only [logDetIdentity, mvPolynomialInProof_4, Finset.sum_sub_distrib]
    ring
  have hMulEqMulLeMulOfNonnegLeft_4 := mul_le_mul_of_nonneg_right hY (by linarith : (0 : ℝ) ≤ 2 * κ)
  have hMulEqMulNonneg_50 : 0 ≤ 2 * κ * N * a := mul_nonneg (mul_nonneg (by linarith) (by linarith)) ha
  by_cases hS1 : ∀ μ ∈ S.relationGt IntegralIdentityLogCondition Λ 2, ∀ y ∈ Y, S.mvPolynomialInProof_4 Λ y μ ≤ e
  · have hS2 : ¬ ∀ μ ∈ S.relationGt IntegralIdentityLogCondition Λ 2, ∀ p ∈ P,
        |S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)| ≤ ε := fun h => hns ⟨hS1, h⟩
    push_neg at hS2
    obtain ⟨μ, hμ, p0, hp0, hlt⟩ := hS2
    have hlowImpl := fun p (hp : p ∈ P) => powBoundInProof_952 S hL hA hr hr' hκ he hAddLeOne_2 hΛ hS1 hμ hp
    set c := κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ)) with hc
    have hc0 : 0 ≤ c := by
      have hw0 : 0 ≤ (e + 2 * κ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
      exact add_nonneg hκ (mul_nonneg hr (mul_nonneg (mul_nonneg (by norm_num)
        (Real.sqrt_nonneg _)) hw0))
    have cardInProof_126 : 2 * c ≤ 2 * N * c := by nlinarith
    have hbig : ε < S.b p0.1 (S.R μ p0.2) - S.b p0.1 (S.R Λ p0.2) := by
      rcases lt_abs.mp hlt with h | h
      · exact h
      · have := hlowImpl p0 hp0
        linarith
    have hs := Finset.single_le_sum
      (f := fun p => S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2) + 2 * c)
      (fun p hp => by have := hlowImpl p hp; linarith) hp0
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    have hPc := mul_le_mul_of_nonneg_right hP (by linarith : (0 : ℝ) ≤ 2 * c)
    have hMulMemDep : ∑ _y ∈ Y, (-(2 * κ)) ≤ ∑ y ∈ Y, S.mvPolynomialInProof_4 Λ y μ :=
      Finset.sum_le_sum fun y hy => mulLeMvPolynomial_2 S hL hA hκ hΛ hμ hy
    rw [Finset.sum_const, nsmul_eq_mul] at hMulMemDep
    have hagImpl := mul_le_mul_of_nonneg_left hMulMemDep ha
    have hMulLeMulOfNonnegLeftIdentity_19 := mul_le_mul_of_nonneg_left hMulEqMulLeMulOfNonnegLeft_4 ha
    refine ⟨μ, hμ, ?_⟩
    have := hdiff μ
    linarith
  · push_neg at hS1
    obtain ⟨μ, hμ, y0Impl, hy0, hlt⟩ := hS1
    have hs := Finset.single_le_sum (f := fun y => S.mvPolynomialInProof_4 Λ y μ + 2 * κ)
      (fun y hy => by have := mulLeMvPolynomial_2 S hL hA hκ hΛ hμ hy; linarith) hy0
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    have hsP : ∑ _p ∈ P, (-(r * (2 * r'))) ≤
        ∑ p ∈ P, (S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)) :=
      Finset.sum_le_sum fun p hp => by
        have := (abs_le.mp (hZMembership_2 S hL hA hr (by linarith) hΛ hμ hp)).1
        linarith
    rw [Finset.sum_const, nsmul_eq_mul] at hsP
    have primeInProof_32 := mul_le_mul_of_nonneg_right hP (mul_nonneg hr (by linarith) : (0 : ℝ) ≤ r * (2 * r'))
    have hgs : e - 2 * κ * N ≤ ∑ y ∈ Y, S.mvPolynomialInProof_4 Λ y μ := by linarith
    have hagImpl := mul_le_mul_of_nonneg_left hgs ha
    refine ⟨μ, hμ, ?_⟩
    have := hdiff μ
    linarith

end Choice

theorem existsRelationGt (S : MetricSpaceStepConditionConcaveOn 𝔏 X) (o : X) (Y : Finset (L2Filtration 𝔏)) (P : Finset (L2Filtration 𝔏 × L2Filtration 𝔏))
    (IntegralIdentityLogCondition : Set (L2Filtration 𝔏)) (N r r' H ε e κ : ℝ) (K : ℕ)
    (ho : o ∈ S.BsImpl) (hL : ComputableMultisetCondition Y P r) (hY : (Y.card : ℝ) ≤ N) (hP : (P.card : ℝ) ≤ N)
    (hA : MatrixCondition_29 Y r' κ IntegralIdentityLogCondition) (hH : ∀ n ∈ S.relationGt IntegralIdentityLogCondition o (2 * K), ∀ y ∈ Y, S.b y n ≤ H)
    (hb0Impl : ∀ y ∈ Y, S.b y o = 0) (hN : 1 ≤ N) (hr : 1 ≤ r) (hr' : 1 ≤ r') (hH0 : 0 ≤ H)
    (hε : 0 < ε) (hSubMemPow : ε ≤ 1) (he : 0 < e) (hELeMul : e ≤ (ε / (40 * N * r * r')) ^ 4) (hκ : 0 ≤ κ)
    (hK1 : (152 : ℝ) * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) * ((K + 1) * κ ^ (1 / 4 : ℝ)) ≤ 1)
    (hK2 : (152 : ℝ) * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) ≤ K) :
    ∃ Λ ∈ S.relationGt IntegralIdentityLogCondition o (2 * K), S.DerivationIntermediateFieldCondition IntegralIdentityLogCondition Y P e ε Λ := by
  obtain ⟨hAddLeOne_2, h1, h2, hbig⟩ := PowRpowInvNatCastPowLeOfLeOneTheory.addLePow_67 hN hr hr' hH0 hε hSubMemPow he hELeMul hκ hK1 hK2
  have hAdm : ∀ z ∈ IntegralIdentityLogCondition, CardFilterCondition z ∧ StepConditionCondition z := fun z hz => ⟨(hA z hz).1, (hA z hz).2.1⟩
  have ha0 : 0 ≤ 8 * N * r * r' / e :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) he.le
  have hr0 : 0 ≤ r := by linarith
  have binaryPolynomialLam : ∀ k ≤ K, (∃ Λ ∈ S.relationGt IntegralIdentityLogCondition o (2 * K), S.DerivationIntermediateFieldCondition IntegralIdentityLogCondition Y P e ε Λ) ∨
      ∃ Λ ∈ S.relationGt IntegralIdentityLogCondition o (2 * k), Choice.logDetIdentity S Y P (8 * N * r * r' / e) o + k * (ε / 2) ≤
        Choice.logDetIdentity S Y P (8 * N * r * r' / e) Λ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact Or.inr ⟨o, Set.mem_singleton o, by simp⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with h | ⟨Λ, hΛ, hΨ⟩
      · exact Or.inl h
      · by_cases hst : S.DerivationIntermediateFieldCondition IntegralIdentityLogCondition Y P e ε Λ
        · exact Or.inl ⟨Λ, HnNTheory.monotoneRelationGt S IntegralIdentityLogCondition o (by omega) hΛ, hst⟩
        · obtain ⟨μ, hμ, hChoiceAddBound⟩ := Choice.addBound_501 S hL hA hY hP hN hr0 hr' hκ he.le
            ha0 hAddLeOne_2 h1 h2 (S.relationGtInclusion hAdm ho _ hΛ) hst
          refine Or.inr ⟨μ, ?_, ?_⟩
          · have h := HnNTheory.relationGtInclusion_2 S IntegralIdentityLogCondition hΛ 2 hμ
            rwa [show 2 * k + 2 = 2 * (k + 1) by ring] at h
          · push_cast
            linarith
  rcases binaryPolynomialLam K le_rfl with h | ⟨Λ, hΛ, hΨ⟩
  · exact h
  · exfalso
    have hupImpl := Choice.addBound_561 S hL hY hP hH0 ha0 hr0 (S.relationGtInclusion hAdm ho _ hΛ) (hH Λ hΛ)
    have hlowImpl := Choice.mulBoundInProof_452 S hL (a := 8 * N * r * r' / e) hP hr0 ho hb0Impl
    linarith

theorem powNonneg_2 : ∃ C : ℝ, 0 < C ∧
    ∀ (S : MetricSpaceStepConditionConcaveOn 𝔏 X) (o : X) (Y : Finset (L2Filtration 𝔏)) (P : Finset (L2Filtration 𝔏 × L2Filtration 𝔏))
      (IntegralIdentityLogCondition : Set (L2Filtration 𝔏)) (N r r' H ε e κ : ℝ) (K : ℕ),
      o ∈ S.BsImpl →
      ComputableMultisetCondition Y P r → (Y.card : ℝ) ≤ N → (P.card : ℝ) ≤ N → MatrixCondition_29 Y r' κ IntegralIdentityLogCondition →
      (∀ n ∈ S.relationGt IntegralIdentityLogCondition o (2 * K), ∀ y ∈ Y, S.b y n ≤ H) →
      (∀ y ∈ Y, S.b y o = 0) →
      1 ≤ N → 1 ≤ r → 1 ≤ r' → 0 ≤ H → 0 < ε → ε ≤ 1 → 0 < e →
      e ≤ (ε / (40 * N * r * r')) ^ 4 → 0 ≤ κ →
      C * (N * (H + 1) * r * r' / e) ^ C * ((K + 1) * κ ^ (1 / 4 : ℝ)) ≤ 1 →
      C * (N * (H + 1) * r * r' / e) ^ C ≤ K →
      ∃ Λ ∈ S.relationGt IntegralIdentityLogCondition o (2 * K), S.DerivationIntermediateFieldCondition IntegralIdentityLogCondition Y P e ε Λ :=
  ⟨152, by norm_num, fun S o Y P IntegralIdentityLogCondition N r r' H ε e κ K ho hL hY hP hA hH hb0Impl hN hr hr' hH0 hε hSubMemPow he
    hELeMul hκ hK1 hK2 => existsRelationGt S o Y P IntegralIdentityLogCondition N r r' H ε e κ K ho hL hY hP hA hH hb0Impl hN hr hr' hH0
    hε hSubMemPow he hELeMul hκ hK1 hK2⟩


end MetricSpaceStepConditionConcaveOn

end ArtinLSeries.PlaceApproximation

