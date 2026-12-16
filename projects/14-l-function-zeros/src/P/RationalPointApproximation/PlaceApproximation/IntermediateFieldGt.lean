module

public import P.RationalPointApproximation.StepIntegrals.LogDetIdentity

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry
open scoped NNReal

variable {𝔏 : Type*} [CompleteRankLattice 𝔏] {X : Type*} [MetricSpace X]

namespace MetricSpaceStepConditionConcaveOn

variable (S : MetricSpaceStepConditionConcaveOn 𝔏 X) {IntegralIdentityLogCondition : Set (L2Filtration 𝔏)} {Y : Finset (L2Filtration 𝔏)} {P : Finset (L2Filtration 𝔏 × L2Filtration 𝔏)}
  {e ε κ r r' : ℝ} {Λ : X}

theorem matrixBoundConst {y z : L2Filtration 𝔏} (hy : CardFilterCondition y) (hz : CardFilterCondition z) : CardFilterCondition (y ⊞₂ z) := by
  unfold CardFilterCondition at *
  rw [L2Filtration.addIdentity, hy, hz, add_zero]

theorem unfoldMulIdentity_2 : CardFilterCondition (0 : L2Filtration 𝔏) := by
  unfold CardFilterCondition
  have h : (0 : L2Filtration 𝔏) = (0 : ℝ≥0) • (0 : L2Filtration 𝔏) := (RadialMetricAction.valueEqZero_3 _).symm
  rw [h, L2Filtration.mulIdentity_2, NNReal.coe_zero, zero_mul]

theorem distIdentity_161 (y : L2Filtration 𝔏) : dist 0 y = radius y := by
  have h := RadialMetricAction.distIdentity_4 (0 : L2Filtration 𝔏) y
  rwa [RadialMetricAction.xIdentity] at h

theorem addBound_119 (y z : L2Filtration 𝔏) : radius (y ⊞₂ z) ≤ radius y + radius z := by
  calc radius (y ⊞₂ z) = dist 0 (y ⊞₂ z) := (distIdentity_161 _).symm
    _ ≤ dist 0 y + dist y (y ⊞₂ z) := dist_triangle _ _ _
    _ = radius y + radius z := by rw [distIdentity_161, RadialMetricAction.distIdentity_4]

theorem distDistComm {m m' : X} (hm : m ∈ S.Z) (hm' : m' ∈ S.Z) {y : L2Filtration 𝔏} (hy : CardFilterCondition y) :
    |S.b y m - S.b y m'| ≤ radius y * dist m m' := by
  have h := S.subLeDist_3 m hm m' hm' y 0 hy unfoldMulIdentity_2
  rwa [S.boundedDegreeMvPolynomial_7 m hm, S.boundedDegreeMvPolynomial_7 m' hm', sub_zero, sub_zero, dist_comm,
    distIdentity_161] at h

theorem relationGtMembership {z : L2Filtration 𝔏} (hz : z ∈ IntegralIdentityLogCondition) : S.R Λ z ∈ S.relationGt IntegralIdentityLogCondition Λ 2 :=
  Or.inl (Or.inr ⟨Λ, Set.mem_singleton Λ, z, hz, rfl⟩)

theorem relationGtMembership_2 {w z : L2Filtration 𝔏} (hw : w ∈ IntegralIdentityLogCondition) (hz : z ∈ IntegralIdentityLogCondition) :
    S.R (S.R Λ w) z ∈ S.relationGt IntegralIdentityLogCondition Λ 2 :=
  Or.inr ⟨S.R Λ w, Or.inr ⟨Λ, Set.mem_singleton Λ, w, hw, rfl⟩, z, hz, rfl⟩

theorem DerivationIntermediateFieldCondition.distLeAdd_57 (hΛ : Λ ∈ S.BsImpl) (hst : S.DerivationIntermediateFieldCondition IntegralIdentityLogCondition Y P e ε Λ) (hL : ComputableMultisetCondition Y P r)
    (gam_3 : MatrixCondition_29 Y r' κ IntegralIdentityLogCondition) {A : ℝ≥0} {y u w : L2Filtration 𝔏} (hp : (y, A • u) ∈ P)
    (hMem_22 : A • w ∈ IntegralIdentityLogCondition) :
    dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤ √(2 * (e + κ)) := by
  have hNegAbsLe_2 : A • u ∈ Y := (hL.2 _ hp).2.1
  have hNegAbsLe : CardFilterCondition (A • u) := (hL.1 _ hNegAbsLe_2).1
  obtain ⟨hGam_3, hGam, -, hip⟩ := gam_3 _ hMem_22
  have h1 : S.mvPolynomialInProof_4 Λ (A • u) (S.R Λ (A • w)) ≤ e := hst.subBound_2 _ (S.relationGtMembership hMem_22) _ hNegAbsLe_2
  have h2 := hip _ hNegAbsLe_2
  have h3 := neg_abs_le (conePairing (A • u) (A • w))
  have hd : S.polynomialMvPolynomial_2 Λ (A • u) (A • w) ≤ e + κ := by
    unfold polynomialMvPolynomial_2
    linarith
  have h4 := S.distLeMul_43 hΛ hNegAbsLe hGam_3 hGam
  rw [RadialMetricAction.boxIdentity]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))

theorem DerivationIntermediateFieldCondition.submoduleEqTop (hΛ : Λ ∈ S.BsImpl) (hst : S.DerivationIntermediateFieldCondition IntegralIdentityLogCondition Y P e ε Λ) (hL : ComputableMultisetCondition Y P r)
    (gam_3 : MatrixCondition_29 Y r' κ IntegralIdentityLogCondition) {y z : L2Filtration 𝔏} (hy : y ∈ Y) (hz : CardFilterCondition z) (hzb : StepConditionCondition z)
    {t : ℝ≥0} (ht : 0 < t) (htzImpl : t • z ∈ IntegralIdentityLogCondition) {m : X} (hm : m ∈ S.Z) :
    S.mvPolynomialInProof_4 Λ y m + S.mvPolynomialInProof_4 Λ z m - dist Λ m ^ 2 / (2 * t) - (e + κ) ≤ S.mvPolynomialInProof_4 Λ (y ⊞₂ z) m := by
  have hyc : CardFilterCondition y := (hL.1 y hy).1
  obtain ⟨-, -, -, hip⟩ := gam_3 _ htzImpl
  have h := S.mvPolynomialBound_17 hΛ hyc hz hzb hm ht
  have hg : S.mvPolynomialInProof_4 Λ y (S.R Λ (t • z)) ≤ e := hst.subBound_2 _ (S.relationGtMembership htzImpl) y hy
  have hi := neg_abs_le (conePairing y (t • z))
  have hi2Impl := hip y hy
  have hdefImpl : S.polynomialMvPolynomial_2 Λ y (t • z) ≤ e + κ := by
    unfold polynomialMvPolynomial_2
    linarith
  linarith

theorem DerivationIntermediateFieldCondition.toExtInProof_4 (hΛ : Λ ∈ S.BsImpl) (hst : S.DerivationIntermediateFieldCondition IntegralIdentityLogCondition Y P e ε Λ) (hL : ComputableMultisetCondition Y P r)
    (gam_3 : MatrixCondition_29 Y r' κ IntegralIdentityLogCondition) {A : ℝ≥0} {y u w : L2Filtration 𝔏} (hp : (y, A • u) ∈ P) (hu : CardFilterCondition u)
    (hw : CardFilterCondition w) (hMem_22 : A • w ∈ IntegralIdentityLogCondition) (hκ : 0 ≤ κ) :
    |S.mvPolynomialInProof_4 Λ y (S.R Λ (A • (u ⊞₂ w))) - S.mvPolynomialInProof_4 Λ y (S.R Λ (A • u))| ≤
      r * √(2 * (e + κ)) + ε := by
  have hYEqSingle : y ∈ Y := (hL.2 _ hp).1
  have hNegAbsLe_2 : A • u ∈ Y := (hL.2 _ hp).2.1
  obtain ⟨hyc, hyr⟩ := hL.1 _ hYEqSingle
  have hNegAbsLe : CardFilterCondition (A • u) := (hL.1 _ hNegAbsLe_2).1
  obtain ⟨hGam_3, ⟨a, ha⟩, -, -⟩ := gam_3 _ hMem_22
  have hμ : S.R Λ (A • w) ∈ S.BsImpl := S.stepCondition_10 Λ hΛ _ hGam_3 a ha
  have hn : S.R Λ (A • (u ⊞₂ w)) ∈ S.Z := S.hZMembership Λ hΛ _ (unfoldMulIdentity (matrixBoundConst hu hw) A)
  have hUnivNeMeasure : S.R (S.R Λ (A • w)) (A • u) ∈ S.Z := S.hZMembership _ hμ _ hNegAbsLe
  have hd := hst.distLeAdd_57 S hΛ hL gam_3 hp hMem_22
  have hlip := S.distDistComm hn hUnivNeMeasure hyc
  have hr : 0 ≤ r := (RadialMetricAction.valueNonneg _).trans hyr
  have hm : radius y * dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤
      r * √(2 * (e + κ)) := mul_le_mul hyr hd dist_nonneg hr
  have hS2 : |S.b y (S.R (S.R Λ (A • w)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
    hst.hSubBound _ (S.relationGtMembership hMem_22) _ hp
  have h1 := abs_le.mp hlip
  have h2 := abs_le.mp hS2
  unfold mvPolynomialInProof_4
  rw [abs_le]
  constructor <;> linarith

theorem DerivationIntermediateFieldCondition.intermediateFieldGt (hΛ : Λ ∈ S.BsImpl) (hst : S.DerivationIntermediateFieldCondition IntegralIdentityLogCondition Y P e ε Λ) (hL : ComputableMultisetCondition Y P r)
    (gam_3 : MatrixCondition_29 Y r' κ IntegralIdentityLogCondition) {A : ℝ≥0} {ρ : ℝ} {y u z w : L2Filtration 𝔏} (hp : (y, A • u) ∈ P)
    (hu : CardFilterCondition u) (hz : CardFilterCondition z) (hzb : StepConditionCondition z) (hzρ : radius z ≤ ρ) (hw : CardFilterCondition w)
    (hLe_83 : radius w ≤ ρ) (hMem_22 : A • w ∈ IntegralIdentityLogCondition) {t : ℝ≥0} (ht : 0 < t) (htzImpl : t • z ∈ IntegralIdentityLogCondition)
    (he : e + 2 * κ ≤ 1) (hκ : 0 ≤ κ) :
    S.mvPolynomialInProof_4 Λ (y ⊞₂ z) (S.R Λ (A • (u ⊞₂ w))) ≤
      S.mvPolynomialInProof_4 Λ y (S.R Λ (A • u)) + S.mvPolynomialInProof_4 Λ z (S.R Λ (A • (u ⊞₂ w))) +
        ((A * ρ + r) ^ 2 / (2 * t) + 4 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
          (r + 2 * ρ) * √(2 * (e + κ))) := by
  have hYEqSingle : y ∈ Y := (hL.2 _ hp).1
  have hNegAbsLe_2 : A • u ∈ Y := (hL.2 _ hp).2.1
  obtain ⟨a', ha'⟩ : StepConditionCondition (A • u) := (hL.2 _ hp).2.2
  obtain ⟨hyc, hyr⟩ := hL.1 _ hYEqSingle
  obtain ⟨hNegAbsLe, hNegAbsLe_3⟩ := hL.1 _ hNegAbsLe_2
  obtain ⟨hGam_3, ⟨a, ha⟩, -, hRangeIoi⟩ := gam_3 _ hMem_22
  obtain ⟨hGam_5, ⟨c, hc⟩, hGam_9, hGam_8⟩ := gam_3 _ htzImpl
  have hμ : S.R Λ (A • w) ∈ S.BsImpl := S.stepCondition_10 Λ hΛ _ hGam_3 a ha
  have hValueNonneg_27 : S.R (S.R Λ (A • w)) (A • u) ∈ S.BsImpl := S.stepCondition_10 _ hμ _ hNegAbsLe a' ha'
  have hμ₂ : S.R (S.R Λ (A • w)) (t • z) ∈ S.BsImpl := S.stepCondition_10 _ hμ _ hGam_5 c hc
  have hHZInclusionIdentity : Λ ∈ S.Z := S.hZInclusion hΛ
  have hHZInclusionIdentity_2 : S.R (S.R Λ (A • w)) (A • u) ∈ S.Z := S.hZInclusion hValueNonneg_27
  have hn : S.R Λ (A • (u ⊞₂ w)) ∈ S.Z := S.hZMembership Λ hΛ _ (unfoldMulIdentity (matrixBoundConst hu hw) A)
  have hq₁ : S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u) ∈ S.Z := S.hZMembership _ hμ₂ _ hNegAbsLe
  have hq₂ : S.R (S.R (S.R Λ (A • w)) (A • u)) (t • z) ∈ S.Z := S.hZMembership _ hValueNonneg_27 _ hGam_5
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hst.hSubBound _ (S.relationGtMembership hMem_22) _ hp)
  have hr : 0 ≤ r := (RadialMetricAction.valueNonneg _).trans hyr
  have hr' : 0 ≤ r' := (RadialMetricAction.valueNonneg _).trans hGam_9
  have hρ : 0 ≤ ρ := (RadialMetricAction.valueNonneg _).trans hzρ
  have h1 := S.mvPolynomialBound_17 hValueNonneg_27 hyc hz hzb hHZInclusionIdentity ht
  have h2 : dist (S.R (S.R Λ (A • w)) (A • u)) Λ ≤ A * ρ + r := by
    calc dist (S.R (S.R Λ (A • w)) (A • u)) Λ
        ≤ dist (S.R (S.R Λ (A • w)) (A • u)) (S.R Λ (A • w)) + dist (S.R Λ (A • w)) Λ :=
          dist_triangle _ _ _
      _ = radius (A • u) + A * radius w := by
          rw [S.hDistIdentity_4 _ hμ _ hNegAbsLe, S.hDistIdentity_4 Λ hΛ _ hGam_3, RadialMetricAction.valuationIdentity_3 A w]
      _ ≤ r + A * ρ := add_le_add hNegAbsLe_3 (mul_le_mul_of_nonneg_left hLe_83 A.2)
      _ = A * ρ + r := add_comm _ _
  have h2' : dist (S.R (S.R Λ (A • w)) (A • u)) Λ ^ 2 / (2 * t) ≤ (A * ρ + r) ^ 2 / (2 * t) := by
    gcongr
  have hDisjointLeftIdentity : S.mvPolynomialInProof_4 (S.R Λ (A • w)) (A • u) (S.R (S.R Λ (A • w)) (t • z)) ≤ e + κ := by
    have g1 : S.mvPolynomialInProof_4 Λ (A • u) (S.R (S.R Λ (A • w)) (t • z)) ≤ e :=
      hst.subBound_2 _ (S.relationGtMembership_2 hMem_22 htzImpl) _ hNegAbsLe_2
    have g2 := S.hMatrixBound_7 Λ hΛ (A • u) (A • w) hNegAbsLe hGam_3
    have continuousLinearMapInProof := hRangeIoi _ hNegAbsLe_2
    have subgroupInProof_2 := neg_abs_le (conePairing (A • u) (A • w))
    unfold mvPolynomialInProof_4 at g1 ⊢
    linarith
  have hMulMemAdjoin := S.distLePow_21 hμ hNegAbsLe hGam_5 ⟨a', ha'⟩ ⟨c, hc⟩ (κ := κ) (e := e + κ)
    (ρ := r' + 1) (hGam_8 _ hNegAbsLe_2) hDisjointLeftIdentity (by linarith) (by linarith) (by linarith)
  rw [show e + κ + κ = e + 2 * κ by ring] at hMulMemAdjoin
  have hdefImpl : S.polynomialMvPolynomial_2 (S.R (S.R Λ (A • w)) (A • u)) y (t • z) ≤
      2 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ := by
    have l1 := abs_le.mp (S.distDistComm hq₂ hq₁ hyc)
    have l2Impl : radius y * dist (S.R (S.R (S.R Λ (A • w)) (A • u)) (t • z))
        (S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u)) ≤
        5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) := by
      rw [dist_comm]
      calc radius y * dist (S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u))
            (S.R (S.R (S.R Λ (A • w)) (A • u)) (t • z))
          ≤ r * (5 * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ)) := mul_le_mul hyr hMulMemAdjoin dist_nonneg hr
        _ = 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) := by ring
    have expLeNorm : |S.b y (S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
      hst.hSubBound _ (S.relationGtMembership_2 hMem_22 htzImpl) _ hp
    have logLeMul : |S.b y (S.R (S.R Λ (A • w)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
      hst.hSubBound _ (S.relationGtMembership hMem_22) _ hp
    have addBound_3 := neg_abs_le (conePairing y (t • z))
    have addLePow_2 := hGam_8 _ hYEqSingle
    have hAbsLeIdentity_2 := abs_le.mp expLeNorm
    have hAbsLeIdentity_21 := abs_le.mp logLeMul
    unfold polynomialMvPolynomial_2 mvPolynomialInProof_4
    linarith
  have hd := hst.distLeAdd_57 S hΛ hL gam_3 hp hMem_22
  have m1 := abs_le.mp (S.distDistComm hn hHZInclusionIdentity_2 (matrixBoundConst hyc hz))
  have prodEqMul := abs_le.mp (S.distDistComm hn hHZInclusionIdentity_2 hz)
  have maxLeMaxRightMap : radius (y ⊞₂ z) * dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤
      (r + ρ) * √(2 * (e + κ)) :=
    mul_le_mul ((addBound_119 y z).trans (add_le_add hyr hzρ)) hd dist_nonneg (by linarith)
  have modelInProof : radius z * dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤
      ρ * √(2 * (e + κ)) := mul_le_mul hzρ hd dist_nonneg hρ
  have sizeInProof : (r + ρ) * √(2 * (e + κ)) + ρ * √(2 * (e + κ)) = (r + 2 * ρ) * √(2 * (e + κ)) := by
    ring
  have logLeMul : |S.b y (S.R (S.R Λ (A • w)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
    hst.hSubBound _ (S.relationGtMembership hMem_22) _ hp
  have hAbsLeIdentity_21 := abs_le.mp logLeMul
  unfold mvPolynomialInProof_4 at h1 ⊢
  linarith

end MetricSpaceStepConditionConcaveOn

end ArtinLSeries.PlaceApproximation
