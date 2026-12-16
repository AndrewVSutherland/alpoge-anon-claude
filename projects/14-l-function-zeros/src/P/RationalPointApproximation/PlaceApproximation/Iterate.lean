module

public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen
public import P.GaloisReductionEstimates.RationalPointHeights.ToExt
public import P.RationalPointApproximation.PlaceApproximation.AlgebraMapBound
public import P.RationalPointApproximation.PlaceApproximation.IsRatExt
public import P.GaloisGeometryBaseChange.ResidueStepBounds.ToExt
public import P.RationalPointApproximation.RationalPointSteps.ToExt
public import P.GaloisReductionEstimates.RationalBoxSums.MatrixEqZero2
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InlBound

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LamDenseIsDenseLamData
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ToExtITheory

variable {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt}

theorem valueNonneg_63 (p : valuationSubringInProof L) : 0 ≤ h.logCard p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem valueNonneg_50 (S : ∀ p : valuationSubringInProof L, LamDenseIsDenseLamData h c p) (s : Finset (valuationSubringInProof L)) : 0 ≤ aevalIdentity_4 S s :=
  Finset.sum_nonneg fun p _ => mul_nonneg (valueNonneg_63 p) (S p).expNonneg

theorem offLeDist {p : valuationSubringInProof L} (T : LamDenseIsDenseLamData h c p) (y z : h.W.M.F) : T.off y - T.off z ≤ dist y z * T.len := by
  rw [T.unfoldMatrixIdentityEq y, T.unfoldMatrixIdentityEq z]
  have e := T.distUnfold_2 y.shiftByNegFirstMoment z.shiftByNegFirstMoment (L2Filtration.valueEqZero_13 (IntegralNonposBasicTheory.matrixIdentity_7 h.toExt) y)
    (L2Filtration.valueEqZero_13 (IntegralNonposBasicTheory.matrixIdentity_7 h.toExt) z)
  have d := L2Filtration.distBound_2 (IntegralNonposBasicTheory.matrixIdentity_7 h.toExt) y z
  have := (abs_le.1 e).2
  nlinarith [T.expNonneg]

theorem offLeLen {p : valuationSubringInProof L} (T : LamDenseIsDenseLamData h c p) (y : h.W.M.F) : T.off y ≤ radius y * T.len := by
  have := offLeDist T y 0
  rw [T.valueNeZero_57] at this
  simpa [radius] using this

theorem offLeAevalIdentity (S : ∀ p : valuationSubringInProof L, LamDenseIsDenseLamData h c p) (s : Finset (valuationSubringInProof L)) (y : h.W.M.F) :
    ∑ p ∈ s, h.logCard p * (S p).off y ≤ radius y * aevalIdentity_4 S s := by
  rw [aevalIdentity_4, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have := offLeLen (S p) y
  nlinarith [valueNonneg_63 (h := h) p]

theorem aevalIdentityBound_18 (S : ∀ p : valuationSubringInProof L, LamDenseIsDenseLamData h c p) (s : Finset (valuationSubringInProof L)) {y : h.W.M.F} (hy : h.RangeStepCondition y) :
    -(radius y * aevalIdentity_4 S s) ≤ HsImpl S s y := by
  have h0 := IntegralNonposBasicTheory.heightNonneg h.toExt hy
  have := offLeAevalIdentity S s y
  rw [HsImpl]; linarith

theorem subLeHeight (S : ∀ p : valuationSubringInProof L, LamDenseIsDenseLamData h c p) (s : Finset (valuationSubringInProof L)) (y w : h.W.M.F) :
    HsImpl S s w - HsImpl S s y ≤ h.heightImpl w - h.heightImpl y + dist y w * aevalIdentity_4 S s := by
  have : ∑ p ∈ s, h.logCard p * (S p).off y - ∑ p ∈ s, h.logCard p * (S p).off w ≤ dist y w * aevalIdentity_4 S s := by
    rw [← Finset.sum_sub_distrib, aevalIdentity_4, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have := offLeDist (S p) y w
    nlinarith [valueNonneg_63 (h := h) p]
  rw [HsImpl, HsImpl]; linarith

theorem heightBound_8 (S : ∀ p : valuationSubringInProof L, LamDenseIsDenseLamData h c p) (s : Finset (valuationSubringInProof L)) {y : h.W.M.F} (hy : y.firstMoment = 0) :
    HsImpl S s y ≤ h.heightImpl y + radius (polynomialIff y) * aevalIdentity_4 S s := by
  have : -(radius (polynomialIff y) * aevalIdentity_4 S s) ≤ ∑ p ∈ s, h.logCard p * (S p).off y := by
    rw [aevalIdentity_4, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have := (S p).placeCondition_4 y hy
    nlinarith [valueNonneg_63 (h := h) p]
  rw [HsImpl]; linarith

end ToExtITheory

namespace ToExtITheory

variable {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt}

theorem valueNonneg_181 (x : h.W.M.F) : 0 ≤ radius x := dist_nonneg

theorem iterate {algebraMapInProof : ℝ} (hB : h.LogPrimesLogCondition algebraMapInProof) (hAlgebraMapLeT : 0 ≤ algebraMapInProof) (S : ∀ p : valuationSubringInProof L, LamDenseIsDenseLamData h c p) (s : Finset (valuationSubringInProof L))
    {w : h.W.M.F} {I : Finset MixedAlphabetIndex} {δ r Λ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) (hValueNonneg_23 : 0 ≤ Λ)
    (hw : h.RangeStepCondition w) (hI : RenamingDisjointCondition I w) (hM : StepLogCondition w δ r) (k : ℕ)
    (hk : ∀ j < k, Real.log (2 * (2 ^ j * r) / δ) ≤ Λ) :
    ∃ (m : h.W.M.F) (I' : Finset MixedAlphabetIndex), h.RangeStepCondition m ∧ RenamingDisjointCondition I' m ∧ StepLogCondition m δ (2 ^ k * r) ∧
      HsImpl S s m ≤ 2 ^ k * HsImpl S s w + k * 2 ^ k * (algebraMapInProof * r * Λ) ∧
      radius (polynomialIff m) ≤ 2 ^ k * radius (polynomialIff w) ∧ radius m ^ 2 ≤ 2 ^ k * radius w ^ 2 + 4 ^ k * radius (polynomialIff w) ^ 2 := by
  induction k with
  | zero => exact ⟨w, I, hw, hI, by simpa using hM, by simp, by simp, by simp; positivity⟩
  | succ k ih =>
    obtain ⟨m, I', hm, hI', monicInProof_38, hs, hp, hn⟩ := ih fun j hj => hk j (by omega)
    have hr : 0 < r := lt_of_lt_of_le hδ hδr
    have hAddLePmin : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have hcomapInProof_2 : δ ≤ 2 ^ k * r := le_trans hδr (le_mul_of_one_le_left hr.le hAddLePmin)
    obtain ⟨m', I'', hm', hLhs, hCardEqMulLeMul_6, hs', hp', hn'⟩ := MLeNRLeTheory.adjoinIdentity_2 hB S s hδ hcomapInProof_2 hm hI' monicInProof_38
    have e2 : (2 : ℝ) ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    have e4 : (4 : ℝ) ^ (k + 1) = 4 ^ k * 4 := pow_succ 4 k
    have hPowEqPowAdd_3 : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    refine ⟨m', I'', hm', hLhs, ?_, ?_, ?_, ?_⟩
    · rw [e2]; convert hCardEqMulLeMul_6 using 1; ring
    · have hl := hk k (lt_add_one k)
      have h0 : 0 ≤ algebraMapInProof * (2 ^ k * r) := by positivity
      have hX : algebraMapInProof * (2 ^ k * r) * Real.log (2 * (2 ^ k * r) / δ) ≤ 2 ^ k * (algebraMapInProof * r * Λ) := by
        have := mul_le_mul_of_nonneg_left hl h0
        linarith
      have hClosedBallMembership : 0 ≤ 2 ^ k * (algebraMapInProof * r * Λ) := by positivity
      rw [e2]; push_cast
      nlinarith
    · rw [e2]; nlinarith
    · have hq : radius (polynomialIff m) ^ 2 ≤ 4 ^ k * radius (polynomialIff w) ^ 2 := by
        have := pow_le_pow_left₀ (valueNonneg_181 (polynomialIff m)) hp 2
        rw [mul_pow, hPowEqPowAdd_3] at this
        exact this
      rw [e2, e4]; nlinarith

end ToExtITheory

theorem aevalIdentityLeAlgebraMap : ∃ C : ℝ, 0 < C ∧ ∀ (h : SubmoduleMaskElimMaskData L) (algebraMapInProof : ℝ) (m0 : ℕ), ModelCondition h algebraMapInProof m0 →
    ∀ (c : ExtSpecSubgroupEquivToExtData h.toExt) (S : ∀ p : valuationSubringInProof L, LamDenseIsDenseLamData h c p) (s : Finset (valuationSubringInProof L)) (y : h.W.M.F) (R B : ℝ),
      h.IsRat y R B → 1 ≤ R → radius (polynomialIff y) * (1 + aevalIdentity_4 S s) ≤ 1 →
        -(C * algebraMapInProof * R * Real.log (2 * R * (1 + aevalIdentity_4 S s)) ^ 2) ≤ HsImpl S s y ∧ HsImpl S s y ≤ h.heightImpl y + 1 := by
  obtain ⟨C, hC, hnum⟩ := MLeNRLeTheory.algebraMapBound_15
  refine ⟨C, hC, ?_⟩
  intro h algebraMapInProof m0 hL c S s y R B hy hR hpr
  have hFrameIdentity_4 : 0 ≤ aevalIdentity_4 S s := ToExtITheory.valueNonneg_50 S s
  have hValueNonnegIdentity_25 := ToExtITheory.valueNonneg_181 (h := h) (polynomialIff y)
  have hProjEqProjIdentity : radius (polynomialIff y) * aevalIdentity_4 S s ≤ 1 := by nlinarith
  refine ⟨?_, by have := ToExtITheory.heightBound_8 S s hy.mean; linarith⟩
  set Θ := aevalIdentity_4 S s with hΘ
  have hAlgebraMapLeT : 100 ≤ algebraMapInProof := hL.hundred
  obtain ⟨ν, hN, hbound⟩ := hnum R Θ algebraMapInProof hR hFrameIdentity_4 hAlgebraMapLeT
  set δ : ℝ := 1 / (1 + Θ) with hAddIdentity_8
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hAddIdentity_8, div_le_one (by linarith)]; linarith
  have hMulIdentity_196 : δ * Θ ≤ 1 := by
    rw [hAddIdentity_8, one_div, inv_mul_le_iff₀ (by linarith)]; linarith
  have hy' : h.IsRat y R (h.heightImpl y) := ⟨hy.fin, hy.mean, hy.range, le_rfl⟩
  obtain ⟨w, hw, hWMemM, derivationInProof_133, hWLeD, -⟩ := IntegralNonposBasicTheory.inlBound hy' hδ (show R + 2 * δ ≤ 3 * R by linarith)
  obtain ⟨I, hI⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairwiseOfForallNeUnionSdiffSelfEqTheory.existsImpSubsetRfl h.toExt hw
  have hMulEqLeRfl_2 : StepLogCondition w δ (3 * R) := IntegralNonposMulNonnegIffOfPosTheory.antiTopUnique h hWMemM le_rfl
  set Λ := Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) with expInProof_162
  have hValueNonneg_23 : 0 ≤ Λ := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ 2 ^ (ν + 1) := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this (by linarith))
      (by linarith)
  have hLogEqBy_332 : ∀ j < ν, Real.log (2 * (2 ^ j * (3 * R)) / δ) ≤ Λ := by
    intro j hj
    apply Real.log_le_log (by positivity)
    have e : 2 * (2 ^ j * (3 * R)) / δ = 2 ^ (j + 1) * (3 * R) * (1 + Θ) := by
      rw [hAddIdentity_8]; field_simp; ring
    rw [e]
    have : (2 : ℝ) ^ (j + 1) ≤ 2 ^ (ν + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : 0 ≤ 3 * R * (1 + Θ) := by positivity
    nlinarith
  obtain ⟨m, -, hm, -, -, hs, -, hn⟩ :=
    ToExtITheory.iterate hL.box (by linarith) S s hδ (by linarith) hValueNonneg_23 hw hI hMulEqLeRfl_2 ν hLogEqBy_332
  have hENNRealGt := IntegralNonposBasicTheory.matrixIdentity_7 h.toExt
  have hLe_49 : radius w ≤ 3 * R := ResidueGeometry.ExpectSumCommExpectConstTheory.rBound_6 hENNRealGt (by linarith) hWMemM.2
  have hMulNeMulNeZero_6 := ToExtITheory.valueNonneg_181 (h := h) w
  have hAevalEqPow : radius (polynomialIff w) ≤ radius (polynomialIff y) + 2 * δ := by
    have := ZeroFreeHalfPlane.Field.ClearValueHdistTheory.polynomialIffBound_2 h.toExt w y
    linarith
  have hOneDivPosIdentity_2 := ToExtITheory.valueNonneg_181 (h := h) (polynomialIff w)
  have hPolynomialIffIdentity_5 : radius (polynomialIff w) * Θ ≤ 3 := by nlinarith
  set N : ℝ := 2 ^ ν with hXIdentity_2
  have inlInr : 0 < N := by positivity
  have e4 : (4 : ℝ) ^ ν = N ^ 2 := by rw [hXIdentity_2, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e4] at hn
  set spanToList := Real.sqrt N with sqrtInProof_38
  have hsN : spanToList ^ 2 = N := Real.sq_sqrt inlInr.le
  have hSumBoundNonneg : 0 ≤ spanToList := Real.sqrt_nonneg N
  have hY : 3 * R * (1 + Θ) ≤ spanToList := by
    have := Real.abs_le_sqrt hN
    rwa [abs_of_nonneg (by positivity)] at this
  have hnm : radius m ≤ spanToList * (3 * R) + N * radius (polynomialIff w) := by
    have hm0 := ToExtITheory.valueNonneg_181 (h := h) m
    have hsq : radius m ^ 2 ≤ (spanToList * (3 * R) + N * radius (polynomialIff w)) ^ 2 := by
      have : N * radius w ^ 2 ≤ N * (3 * R) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ inlInr.le
        exact pow_le_pow_left₀ hMulNeMulNeZero_6 hLe_49 2
      nlinarith [mul_nonneg (mul_nonneg hSumBoundNonneg (by linarith : (0 : ℝ) ≤ 3 * R)) (mul_nonneg inlInr.le hOneDivPosIdentity_2)]
    exact (pow_le_pow_iff_left₀ hm0 (by positivity) two_ne_zero).1 hsq
  have hMBound_6 : radius m * Θ ≤ 4 * N := by
    have h1 : spanToList * (3 * R) * Θ ≤ N := by
      have : 3 * R * Θ ≤ spanToList := by nlinarith
      calc spanToList * (3 * R) * Θ = spanToList * (3 * R * Θ) := by ring
        _ ≤ spanToList * spanToList := mul_le_mul_of_nonneg_left this hSumBoundNonneg
        _ = N := by rw [← hsN]; ring
    have h2 : N * radius (polynomialIff w) * Θ ≤ 3 * N := by
      have := mul_le_mul_of_nonneg_left hPolynomialIffIdentity_5 inlInr.le
      linarith
    have := mul_le_mul_of_nonneg_right hnm hFrameIdentity_4
    linarith
  have hlowImpl := ToExtITheory.aevalIdentityBound_18 S s hm
  have hOneBound_37 : 0 ≤ N * (HsImpl S s w + 4 + ν * (algebraMapInProof * (3 * R) * Λ)) := by linarith
  have hPowEqBy_151 : -(4 + ν * (algebraMapInProof * (3 * R) * Λ)) ≤ HsImpl S s w := by
    have := (mul_nonneg_iff_of_pos_left inlInr).1 hOneBound_37
    linarith
  have hyw : HsImpl S s w - HsImpl S s y ≤ 2 := by
    have := ToExtITheory.subLeHeight S s y w
    have hd : dist y w * Θ ≤ 2 * δ * Θ := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_right hWLeD hFrameIdentity_4
    linarith
  linarith

end ArtinLSeries.LamDenseIsDenseLamData
