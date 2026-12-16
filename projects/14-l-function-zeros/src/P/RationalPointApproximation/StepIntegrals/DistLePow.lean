module

public import P.RationalPointApproximation.StepIntegrals.DistLeMul

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry
open scoped NNReal

variable {𝔏 : Type*} [CompleteRankLattice 𝔏] {X : Type*} [MetricSpace X]

namespace ToNNRealOneCmpTheory

theorem aLeB_11 {x ρ s : ℝ} (hρ : 1 ≤ ρ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h : ∀ r : ℝ, 0 < r → r ≤ 1 → r * x ≤ r ^ 2 * ρ ^ 2 / 2 + s) :
    x ≤ 3 / 2 * ρ * √s := by
  have kInProof : 0 < ρ := by linarith
  rcases hs0.lt_or_eq with hs | hs
  · obtain ⟨t, ht⟩ : ∃ t, t = √s := ⟨_, rfl⟩
    rw [← ht]
    have ht0Impl : 0 < t := ht ▸ Real.sqrt_pos.mpr hs
    have ht1Impl : t ≤ 1 := ht ▸ Real.sqrt_le_one.mpr hs1
    have httImpl : t ^ 2 = s := ht ▸ Real.sq_sqrt hs0
    have hr0 : 0 < t / ρ := div_pos ht0Impl kInProof
    have hr1 : t / ρ ≤ 1 := (div_le_one kInProof).mpr (by linarith)
    have key := h (t / ρ) hr0 hr1
    have e1 : (t / ρ) ^ 2 * ρ ^ 2 = t ^ 2 := by field_simp
    have e2 : t / ρ * x = t * (x / ρ) := by ring
    have k2Impl : t * (x / ρ) ≤ t * (3 / 2 * t) := by
      rw [← e2]
      nlinarith [key, e1, httImpl]
    have h3 : x / ρ ≤ 3 / 2 * t := le_of_mul_le_mul_left k2Impl ht0Impl
    rw [div_le_iff₀ kInProof] at h3
    linarith
  · subst hs
    rw [Real.sqrt_zero, mul_zero]
    by_contra hc
    push_neg at hc
    have algebraMapInProof_151 : 0 < ρ ^ 2 := by positivity
    have hr0 : 0 < min 1 (x / ρ ^ 2) := lt_min one_pos (div_pos hc algebraMapInProof_151)
    have hr1 : min 1 (x / ρ ^ 2) ≤ 1 := min_le_left _ _
    have hrx : min 1 (x / ρ ^ 2) ≤ x / ρ ^ 2 := min_le_right _ _
    have key := h _ hr0 hr1
    have hMinEqLeDivIff : min 1 (x / ρ ^ 2) * ρ ^ 2 ≤ x := by rwa [le_div_iff₀ algebraMapInProof_151] at hrx
    nlinarith [mul_le_mul_of_nonneg_left hMinEqLeDivIff hr0.le, mul_pos hr0 hc]

end ToNNRealOneCmpTheory

namespace MetricSpaceStepConditionConcaveOn

variable (S : MetricSpaceStepConditionConcaveOn 𝔏 X)

theorem mvPolynomialLeMatrix {n : X} (hn : n ∈ S.BsImpl) {u z : L2Filtration 𝔏} (hu : CardFilterCondition u) (hz : CardFilterCondition z)
    {r : ℝ≥0} (hr : r ≤ 1) :
    (r : ℝ) * S.mvPolynomialInProof_4 n z (S.R n u) ≤
      (r : ℝ) ^ 2 * radius z ^ 2 / 2 + r * conePairing u z + S.polynomialMvPolynomial_2 n u z := by
  have hZModDistinct : n ∈ S.Z := S.hZInclusion hn
  have realInProof_34 : S.R n u ∈ S.Z := S.hZMembership n hn u hu
  have hDistLeE : CardFilterCondition (r • z) := unfoldMulIdentity hz r
  have realInProof_45 : S.R n (r • z) ∈ S.Z := S.hZMembership n hn _ hDistLeE
  have h0 : CardFilterCondition (0 : L2Filtration 𝔏) := L2Filtration.valueEqZero_6
  have hcmp := S.cmp n hn (S.R n u) realInProof_34 (r • z) hDistLeE
  rw [S.hDistIdentity_4 n hn u hu, valuationIdentity_3, S.natAbsEqMul _ realInProof_34 r z hz, S.natAbsEqMul _ hZModDistinct r z hz] at hcmp
  have hlip := S.subLeDist_3 (S.R n u) realInProof_34 (S.R n (r • z)) realInProof_45 u 0 hu h0
  rw [S.boundedDegreeMvPolynomial_7 _ realInProof_34, S.boundedDegreeMvPolynomial_7 _ realInProof_45, sub_zero, sub_zero] at hlip
  have hAbsLeIdentity : S.b u (S.R n u) - S.b u (S.R n (r • z)) ≤ radius u * dist (S.R n u) (S.R n (r • z)) :=
    (le_abs_self _).trans hlip
  have hR := S.hMatrixBound_7 n hn u u hu hu
  rw [matrixEqPow] at hR
  have hmono := S.infEqRightRootLe hn hu hz (s := r) (t := 1) hr
  rw [one_smul] at hmono
  have hdefImpl : S.polynomialMvPolynomial_2 n u (r • z) = S.b u (S.R n (r • z)) - S.b u n - r * conePairing u z := by
    unfold polynomialMvPolynomial_2 mvPolynomialInProof_4
    rw [matrixIdentity_2]
  rw [hdefImpl] at hmono
  have hd0Impl := dist_nonneg (x := S.R n u) (y := S.R n (r • z))
  have hu0 := valueNonneg u
  unfold mvPolynomialInProof_4
  nlinarith [sq_nonneg (radius u - dist (S.R n u) (S.R n (r • z)))]

theorem mvPolynomialLePow_22 {n : X} (hn : n ∈ S.BsImpl) {u z : L2Filtration 𝔏} (hu : CardFilterCondition u) (hz : CardFilterCondition z)
    {κ e ρ : ℝ} (hκ : |conePairing u z| ≤ κ) (he : S.mvPolynomialInProof_4 n u (S.R n z) ≤ e) (hzρ : radius z ≤ ρ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r * S.mvPolynomialInProof_4 n z (S.R n u) ≤ r ^ 2 * ρ ^ 2 / 2 + (e + κ) ∧
      r * S.polynomialMvPolynomial_2 n z u ≤ r ^ 2 * ρ ^ 2 / 2 + (e + κ) := by
  have hFinrankIdentity_2 : r.toNNReal ≤ 1 := by
    rw [← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal hr1
  have key := S.mvPolynomialLeMatrix hn hu hz hFinrankIdentity_2
  rw [Real.coe_toNNReal _ hr0.le] at key
  have hz2 : radius z ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (valueNonneg z) hzρ 2
  have hr2Impl : r ^ 2 * radius z ^ 2 ≤ r ^ 2 * ρ ^ 2 := mul_le_mul_of_nonneg_left hz2 (sq_nonneg r)
  have hδ : S.polynomialMvPolynomial_2 n u z = S.mvPolynomialInProof_4 n u (S.R n z) - conePairing u z := rfl
  have hOneStrictBound_3 := neg_abs_le (conePairing u z)
  have hValueNonneg_22 : 0 ≤ κ := (abs_nonneg _).trans hκ
  have hD : S.polynomialMvPolynomial_2 n z u = S.mvPolynomialInProof_4 n z (S.R n u) - conePairing u z := by
    unfold polynomialMvPolynomial_2
    rw [matrixIdentity]
  refine ⟨?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (show 0 ≤ κ + conePairing u z by linarith),
      mul_nonneg hr0.le hValueNonneg_22]
  · rw [hD]
    nlinarith

theorem addNonneg_14 {n : X} (hn : n ∈ S.BsImpl) {u z : L2Filtration 𝔏} (hu : CardFilterCondition u) (hz : CardFilterCondition z)
    {κ e : ℝ} (hκ : |conePairing u z| ≤ κ) (he : S.mvPolynomialInProof_4 n u (S.R n z) ≤ e) :
    0 ≤ S.polynomialMvPolynomial_2 n u z ∧ S.polynomialMvPolynomial_2 n u z ≤ e + κ := by
  have h0 := S.valueNonneg_28 hn hu hz
  have h1 : S.polynomialMvPolynomial_2 n u z = S.mvPolynomialInProof_4 n u (S.R n z) - conePairing u z := rfl
  have := neg_abs_le (conePairing u z)
  exact ⟨h0, by linarith⟩

theorem addBound_483 {n : X} (hn : n ∈ S.BsImpl) {u z : L2Filtration 𝔏} (hu : CardFilterCondition u) (hz : CardFilterCondition z)
    {κ e ρ : ℝ} (hκ : |conePairing u z| ≤ κ) (he : S.mvPolynomialInProof_4 n u (S.R n z) ≤ e) (mvPolynomialOptionEquivPolynomial : e + κ ≤ 1)
    (hzρ : radius z ≤ ρ) (hρ : 1 ≤ ρ) :
    S.polynomialMvPolynomial_2 n z u ≤ 3 / 2 * ρ * √(e + κ) := by
  obtain ⟨h0, h1⟩ := S.addNonneg_14 hn hu hz hκ he
  exact ToNNRealOneCmpTheory.aLeB_11 hρ (h0.trans h1) mvPolynomialOptionEquivPolynomial fun r hr0 hr1 =>
    (S.mvPolynomialLePow_22 hn hu hz hκ he hzρ hr0 hr1).2

theorem mvPolynomialLeAdd_5 {n : X} (hn : n ∈ S.BsImpl) {u z : L2Filtration 𝔏} (hu : CardFilterCondition u) (hz : CardFilterCondition z)
    {κ e ρ : ℝ} (hκ : |conePairing u z| ≤ κ) (he : S.mvPolynomialInProof_4 n u (S.R n z) ≤ e) (mvPolynomialOptionEquivPolynomial : e + κ ≤ 1)
    (hzρ : radius z ≤ ρ) (hρ : 1 ≤ ρ) :
    S.mvPolynomialInProof_4 n z (S.R n u) ≤ 2 * ρ * √(e + κ) := by
  obtain ⟨h0, h1⟩ := S.addNonneg_14 hn hu hz hκ he
  have h := ToNNRealOneCmpTheory.aLeB_11 hρ (h0.trans h1) mvPolynomialOptionEquivPolynomial fun r hr0 hr1 =>
    (S.mvPolynomialLePow_22 hn hu hz hκ he hzρ hr0 hr1).1
  have : 0 ≤ ρ * √(e + κ) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  linarith

theorem distLePow_21 {n : X} (hn : n ∈ S.BsImpl) {u z : L2Filtration 𝔏} (hu : CardFilterCondition u) (hz : CardFilterCondition z)
    (hubImpl : StepConditionCondition u) (hzb : StepConditionCondition z)
    {κ e ρ : ℝ} (hκ : |conePairing u z| ≤ κ) (he : S.mvPolynomialInProof_4 n u (S.R n z) ≤ e) (mvPolynomialOptionEquivPolynomial : e + κ ≤ 1)
    (hzρ : radius z ≤ ρ) (hρ : 1 ≤ ρ) :
    dist (S.R (S.R n z) u) (S.R (S.R n u) z) ≤ 5 * √ρ * (e + κ) ^ (1 / 4 : ℝ) := by
  obtain ⟨hValueNonneg, hδ⟩ := S.addNonneg_14 hn hu hz hκ he
  have hs0 : 0 ≤ e + κ := hValueNonneg.trans hδ
  have hA := S.distLeMul_43 hn hu hz hzb
  have hB := S.distLeMul_43 hn hz hu hubImpl
  rw [boxMidIdentityEq z u] at hB
  have hD := S.addBound_483 hn hu hz hκ he mvPolynomialOptionEquivPolynomial hzρ hρ
  obtain ⟨q, hq⟩ : ∃ q, q = (e + κ) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← hq]
  have hq0Impl : 0 ≤ q := hq ▸ Real.rpow_nonneg hs0 _
  have hq2Impl : q ^ 2 = √(e + κ) := by
    rw [hq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs0]
    norm_num
  have kInProof : 0 ≤ ρ := by linarith
  have hSStrictBound_2 : √ρ ^ 2 = ρ := Real.sq_sqrt kInProof
  have hSqrtNonnegIdentity_11 : 0 ≤ √ρ := Real.sqrt_nonneg ρ
  have hsq1 : √(e + κ) ≤ 1 := Real.sqrt_le_one.mpr mvPolynomialOptionEquivPolynomial
  have hSqrtEqMulNonneg : 0 ≤ √(e + κ) := Real.sqrt_nonneg _
  have hss : e + κ ≤ √(e + κ) := by
    have := Real.sq_sqrt hs0
    nlinarith
  have hT0Impl : 0 ≤ 2 * √ρ * q := by positivity
  have hT2Impl : (2 * √ρ * q) ^ 2 = 4 * ρ * √(e + κ) := by
    rw [show (2 * √ρ * q) ^ 2 = 4 * √ρ ^ 2 * q ^ 2 by ring, hSStrictBound_2, hq2Impl]
  have hLogEqS : 0 ≤ ρ * √(e + κ) := mul_nonneg kInProof hSqrtEqMulNonneg
  have hA' : dist (S.R n (u ⊞₂ z)) (S.R (S.R n z) u) ≤ 2 * √ρ * q := by
    refine (pow_le_pow_iff_left₀ dist_nonneg hT0Impl two_ne_zero).mp ?_
    rw [hT2Impl]
    nlinarith
  have hB' : dist (S.R n (u ⊞₂ z)) (S.R (S.R n u) z) ≤ 2 * √ρ * q := by
    refine (pow_le_pow_iff_left₀ dist_nonneg hT0Impl two_ne_zero).mp ?_
    rw [hT2Impl]
    nlinarith
  calc dist (S.R (S.R n z) u) (S.R (S.R n u) z)
      ≤ dist (S.R (S.R n z) u) (S.R n (u ⊞₂ z)) + dist (S.R n (u ⊞₂ z)) (S.R (S.R n u) z) :=
        dist_triangle _ _ _
    _ ≤ 2 * √ρ * q + 2 * √ρ * q := add_le_add (by rw [dist_comm]; exact hA') hB'
    _ ≤ 5 * √ρ * q := by nlinarith [mul_nonneg hSqrtNonnegIdentity_11 hq0Impl]

end MetricSpaceStepConditionConcaveOn

end ArtinLSeries.PlaceApproximation

