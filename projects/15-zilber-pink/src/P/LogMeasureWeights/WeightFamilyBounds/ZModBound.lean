module
public import P.LogMeasureWeights.WeightFamilyBounds.ToNNRealBound
public import P.PrimeDigitModels.FibDistanceBounds.SpanRangeIdentity
public import P.LogMeasureWeights.WeightFamilyBounds.SubmonoidEndBound
public import P.LogMeasureWeights.InterlacedWeightRecursion.MinEqLeftLe
public import P.LogMeasureWeights.WeightFamilyBounds.CutOutInWeightGtSubmodule
public import P.LogMeasureWeights.WeightFamilyBounds.SubmoduleZMod

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone ZeroFreeHalfPlane.ToNNRealZeroKPosTheory ZeroFreeHalfPlane.AeOfAllMinLtIffTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (IsSymmSubCondition : PrimePowerFiltrationSystem D)

private theorem distBound_237 (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  have h := distBound x y x y'
  simpa using h

private theorem onePointEqZMod_5 {n : ℕ} (a c : ℕ → ℝ → ℝ≥0) (submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)) (s : ZMod p) :
    labSpanRange IsSymmSubCondition n a c submoduleZMod_135 submoduleZMod_136 (s : OnePoint (ZMod p)) =
      spanRange IsSymmSubCondition n a (fun o => submoduleZMod_135 o + (((s.val : ℕ) : ℤ) : ZMod (p ^ n)) * submoduleZMod_136 o) ⊞₂ spanRange IsSymmSubCondition n c submoduleZMod_136 := by
  simp only [Int.cast_natCast]
  rfl

private theorem onePointZMod_35 {n : ℕ} {I₀ : Finset MixedAlphabetIndex} {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)} {specCommRingCat_9 ϱ : ℝ}
    (hH : MeasurableConditionSpanRange IsSymmSubCondition n I₀ ![submoduleZMod_135, submoduleZMod_136] specCommRingCat_9 ϱ) {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    (realInProof_140 : ∀ i μ, (a i μ : ℝ) ≤ ϱ) (realInProof_161 : ∀ i μ, (c i μ : ℝ) ≤ ϱ) (s : ZMod p) :
    DistSubmoduleSizeCondition I₀ specCommRingCat_9 (labSpanRange IsSymmSubCondition n a c submoduleZMod_135 submoduleZMod_136 (s : OnePoint (ZMod p))) := by
  have h := hH a c ha hc realInProof_140 realInProof_161 ((s.val : ℕ) : ℤ)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [onePointEqZMod_5]
  exact h

private theorem lamIdentity_48 {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : LamValuePosKPosLamData t lam e S k i₀ n om) :
    (fun i μ => lamInProof_10 t lam e om n i μ - e.toNNReal) = lamInProof_8 t lam e om n ∧
      (fun i μ => lamInProof_11 t lam e om n i μ - e.toNNReal) = lamInProof_7 t lam e om n := by
  obtain ⟨hu1, hu2, -, -⟩ := measurableConditionLam_2 h
  obtain ⟨-, -, hx1, hx2⟩ := measurableConditionLam h
  have he : (e.toNNReal : ℝ) = e := Real.coe_toNNReal _ h.valuePos.le
  refine ⟨funext fun i => funext fun μ => ?_, funext fun i => funext fun μ => ?_⟩
  · by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · obtain ⟨-, -, hc, -⟩ := lamEqCoeffGt h hμ i
        obtain ⟨hAddLeX, -, huX, -, -⟩ := hc hi
        have hpp := (SpaceIsCompactCondition.maxIdentity_5 (orderReductionHypothesesCoeffGt h hμ) i hi).1
        apply NNReal.eq
        rw [NNReal.coe_sub_def, huX, hAddLeX, he, ← hpp]
        simp only [SpaceIsCompactCondition.polynomialMvPolynomial]
        congr 1
        ring
      · have h1 : lamInProof_10 t lam e om n i μ = 0 := by simp [lamInProof_10, mulEqDiagonal, hμ]
        have h2 : lamInProof_8 t lam e om n i μ = 0 := by simp [lamInProof_8, mulEqDiagonal, hμ]
        rw [h1, h2, zero_tsub]
    · push Not at hi
      rw [hu1.2.2.2 i hi, hx1.2.2.2 i hi]
      simp
  · by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · obtain ⟨-, -, hc, -⟩ := lamEqCoeffGt h hμ i
        obtain ⟨-, hExpEqTransLe, -, hInlIdentity_12, -⟩ := hc hi
        have hpp := (SpaceIsCompactCondition.maxIdentity_5 (orderReductionHypothesesCoeffGt h hμ) i hi).2
        apply NNReal.eq
        rw [NNReal.coe_sub_def, hInlIdentity_12, hExpEqTransLe, he, ← hpp]
        simp only [SpaceIsCompactCondition.polynomialMvPolynomial]
        congr 1
        ring
      · have h1 : lamInProof_11 t lam e om n i μ = 0 := by simp [lamInProof_11, mulEqDiagonal, hμ]
        have h2 : lamInProof_7 t lam e om n i μ = 0 := by simp [lamInProof_7, mulEqDiagonal, hμ]
        rw [h1, h2, zero_tsub]
    · push Not at hi
      rw [hu2.2.2.2 i hi, hx2.2.2.2 i hi]
      simp

private theorem toNNRealEqLam_2 {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : LamValuePosKPosLamData t lam e S k i₀ n om)
    {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)} (toNNRealInProof_27 : IsUniformLocal (pairVariables submoduleZMod_135 submoduleZMod_136)) (s : OnePoint (ZMod p)) :
    ResidueGeometry.aevalEqRange W e.toNNReal (labSpanRange IsSymmSubCondition n (lamInProof_10 t lam e om n) (lamInProof_11 t lam e om n) submoduleZMod_135 submoduleZMod_136 s) =
      labSpanRange IsSymmSubCondition n (lamInProof_8 t lam e om n) (lamInProof_7 t lam e om n) submoduleZMod_135 submoduleZMod_136 s := by
  obtain ⟨hu1, hu2, -, -⟩ := measurableConditionLam_2 h
  have hc := cutOutInWeightGtSubmodule IsSymmSubCondition hu1 hu2 e.toNNReal (zModInfty toNNRealInProof_27 s).1
  obtain ⟨hX, hY⟩ := lamIdentity_48 h
  rw [hX, hY] at hc
  exact hc

private theorem powBoundInProof_853 {M x η specCommRingCat_9 : ℝ} (hM : 1 ≤ M) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hη : 0 ≤ η)
    (hValueNonneg_4 : 0 ≤ specCommRingCat_9) (hxd : specCommRingCat_9 + 2 * η ≤ x) :
    √(200 * M ^ 2 * x) + 9 * specCommRingCat_9 + 6 * η ≤ 100 * M ^ 2 * √x := by
  have hs0 : 0 ≤ √x := Real.sqrt_nonneg x
  have hs1 : √x ≤ 1 := Real.sqrt_le_one.mpr hx1
  have hss : √x * √x = x := Real.mul_self_sqrt hx0
  have hxs : x ≤ √x := by nlinarith
  have hM0Impl : 0 ≤ M := by linarith
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hR : √(200 * M ^ 2 * x) ≤ 15 * M * √x := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt hx0]
    nlinarith [sq_nonneg M]
  have h1 : 15 * M * √x ≤ 15 * M ^ 2 * √x := by nlinarith
  have h2 : 9 * specCommRingCat_9 + 6 * η ≤ 9 * (M ^ 2 * √x) := by nlinarith
  nlinarith

theorem zModBound_2 (hw : IooCondition) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : LamValuePosKPosLamData t lam e S k i₀ n om) {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)} (toNNRealInProof_27 : IsUniformLocal (pairVariables submoduleZMod_135 submoduleZMod_136))
    {N' : Finset (OnePoint (ZMod p))} {ε₁ δ M η specCommRingCat_9 ϱ : ℝ} (T : SubmoduleZModLamLamData IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e k om N' ε₁ δ)
    (hδ : δ ≤ ε₁) (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t)
    {v : ℤ} (hs : ((v : ZMod p) : OnePoint (ZMod p)) ∉ N') {I₀ : Finset MixedAlphabetIndex} {L L' : MixedSampleSpace → ℤ}
    (AlgebraicNumbersMatrixIntermediate : SubmoduleZModFinLamData W n v submoduleZMod_135 submoduleZMod_136 I₀ L L' η) (hη : 0 ≤ η) (hValueNonneg_4 : 0 ≤ specCommRingCat_9) (hAddLeOne : specCommRingCat_9 + 2 * η + ε₁ ≤ 1)
    (hH : MeasurableConditionSpanRange IsSymmSubCondition n I₀ ![submoduleZMod_135, submoduleZMod_136] specCommRingCat_9 ϱ) (hLamBound_3 : S + n + 2 ≤ ϱ)
    {G : Subgroup mixedRenamingGroup} [Fintype G] (hG : ∀ g ∈ G, moveVar g (submoduleSize I₀) = submoduleSize I₀) (w : MonotoneCharZeroCondition p W.M)
    (hSubmoduleSizeLeM : radius (entropyFiltration W (submoduleSize I₀)) + 1 ≤ M)
    (hpr : dist (Lift.projInProof G (projFixedByStabilizer (submoduleSize I₀) (labSpanRange IsSymmSubCondition n (lamInProof_10 t lam e om n) (lamInProof_11 t lam e om n) submoduleZMod_135 submoduleZMod_136
          ((v : ZMod p) : OnePoint (ZMod p))) ⊞₂ e.toNNReal • negCoordinateFiltration W I₀))
        (projFixedByStabilizer (submoduleSize I₀) (projFixedByStabilizer (submoduleSize I₀) (labSpanRange IsSymmSubCondition n (lamInProof_10 t lam e om n) (lamInProof_11 t lam e om n) submoduleZMod_135 submoduleZMod_136
          ((v : ZMod p) : OnePoint (ZMod p))) ⊞₂ e.toNNReal • negCoordinateFiltration W I₀)) ≤ specCommRingCat_9) :
    (submonoidEndSubfield I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
        ((spanRange IsSymmSubCondition n om (fun o => submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) ⊞₂ spanRange IsSymmSubCondition n om submoduleZMod_136) ⊞₂ entropyFiltration W L) +
      submonoidEndSubfield I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
        ((spanRange IsSymmSubCondition n om (fun o => submoduleZMod_135 o + ((v + p : ℤ) : ZMod (p ^ n)) * submoduleZMod_136 o) ⊞₂ spanRange IsSymmSubCondition n om submoduleZMod_136) ⊞₂
          entropyFiltration W L')) / 2 ≤
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p ((v : ZMod p) : OnePoint (ZMod p)))
          (t.toNNReal • labSpanRange IsSymmSubCondition n (lamInProof_8 t lam e om n) (lamInProof_7 t lam e om n) submoduleZMod_135 submoduleZMod_136 ((v : ZMod p) : OnePoint (ZMod p))) w -
        t * conePairing T.β.η w + t * radius w * (100 * M ^ 2 * √(specCommRingCat_9 + 2 * η + ε₁)) := by
  have ht0Impl : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ (by linarith)
  have he0 : (e.toNNReal : ℝ) = e := Real.coe_toNNReal _ h.valuePos.le
  have hε₁ : 0 ≤ ε₁ := le_trans dist_nonneg (T.β.hDistBound_2 OnePoint.infty)
  have hw0 : 0 ≤ radius w := valueNonneg w
  have primeFactorsInProof_7 : 0 ≤ t * radius w := mul_nonneg (by linarith) hw0
  have hOneBound_22 : η ≤ 1 := by linarith
  have hByIdentity_258 : i₀ ≤ n := by
    have h2InProof_5 : (0 : ℝ) < 1 / (2 * e) := one_div_pos.mpr (by linarith [h.valuePos])
    have : (i₀ : ℝ) ≤ n := by linarith [h.hNBound]
    exact_mod_cast this
  have hom : MeasurableCondition n om :=
    ⟨h.of_applyInProof.1, h.of_applyInProof.2.1, h.of_applyInProof.2.2.1, fun m hm => h.of_applyInProof.2.2.2 m (le_trans hByIdentity_258 hm)⟩
  have hθ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [he0]
    linarith [h.addLeLog]
  have hcast : ((v + p : ℤ) : ZMod p) = (v : ZMod p) := by push_cast; simp
  have hValueNonneg_57 : S + n ≤ ϱ := by linarith
  have realInProof_91 : S + n + 2 ≤ ϱ := hLamBound_3
  obtain ⟨hu1, hu2, -, -⟩ := measurableConditionLam_2 h
  obtain ⟨-, -, hx1, hx2⟩ := measurableConditionLam h
  obtain ⟨hA, hA', hCardIdentity_16, hHA_3⟩ := AlgebraicNumbersMatrixIntermediate.spanRangeGtZMod IsSymmSubCondition hH hw h hValueNonneg_57 toNNRealInProof_27
  obtain ⟨hB, hB'⟩ := AlgebraicNumbersMatrixIntermediate.spanRangeIdentity_12 IsSymmSubCondition hw hom toNNRealInProof_27
  obtain ⟨hl, hl'⟩ := AlgebraicNumbersMatrixIntermediate.matrixEqFamBox IsSymmSubCondition hw h toNNRealInProof_27
  obtain ⟨hZImpl, hZ'⟩ := AlgebraicNumbersMatrixIntermediate.submoduleZModGt_3
  obtain ⟨hN, hN'⟩ := AlgebraicNumbersMatrixIntermediate.submoduleZModLeSubmoduleSize
  have onePointZMod_41 := AlgebraicNumbersMatrixIntermediate.lamLeMatrix IsSymmSubCondition hw h toNNRealInProof_27 hM hn hnp hSM hη
  have h6Impl : 6 * η * M ^ 2 ≤ 6 * (specCommRingCat_9 + 2 * η) * M ^ 2 := by
    have := sq_nonneg M
    nlinarith
  have hOnePointZMod : ∀ s' : OnePoint (ZMod p), eNNRealLeMetric p n (pS t lam e om n) + eNNRealLeMetric p n (lamInProof_6 t lam e om n) -
      6 * (specCommRingCat_9 + 2 * η) * M ^ 2 ≤ conePairing (entropyFiltration W (submoduleSize I₀)) (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s') :=
    fun s' => le_trans (by linarith) (onePointZMod_41 s')
  have hF1Impl := matrixConditionGtZMod submoduleZMod_135 submoduleZMod_136 v
  have hMap_2 : MatrixCondition_2 submoduleZMod_135 submoduleZMod_136 ((v : ZMod p) : OnePoint (ZMod p))
      (fun o => submoduleZMod_135 o + ((v + p : ℤ) : ZMod (p ^ n)) * submoduleZMod_136 o) submoduleZMod_136 := by
    have := matrixConditionGtZMod submoduleZMod_135 submoduleZMod_136 (v + p)
    rwa [hcast] at this
  have hNZ : radius (entropyFiltration W AlgebraicNumbersMatrixIntermediate.submoduleZMod_13) ≤ M := by linarith
  have hSubmoduleZModIdentity_12 : radius (entropyFiltration W AlgebraicNumbersMatrixIntermediate.submoduleZMod_44) ≤ M := by linarith
  have hSubmoduleSizeIdentity_7 : radius (entropyFiltration W (submoduleSize I₀)) ≤ M := by linarith
  have hSpanIdentity_5 : 0 ≤ specCommRingCat_9 + 2 * η := by linarith
  rw [hB] at hA
  rw [hB'] at hA'
  have r1 := toNNRealBound_2 IsSymmSubCondition hw h T hδ hM hn hnp hSM ht hSpanIdentity_5 hAddLeOne hs hF1Impl (Z := AlgebraicNumbersMatrixIntermediate.submoduleZMod_13) hZImpl hG w hA hSubmoduleSizeIdentity_7 hNZ
    hOnePointZMod hθ
  have r2 := toNNRealBound_2 IsSymmSubCondition hw h T hδ hM hn hnp hSM ht hSpanIdentity_5 hAddLeOne hs hMap_2 (Z := AlgebraicNumbersMatrixIntermediate.submoduleZMod_44) hZ' hG w hA' hSubmoduleSizeIdentity_7
    hSubmoduleZModIdentity_12 hOnePointZMod hθ
  rw [hl] at r1
  rw [hl'] at r2
  have evalBoundInProof : ∀ (θ : ℝ≥0) (u u' : W.M.F), submonoidEndSubfield I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w θ u ≤
      submonoidEndSubfield I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w θ u' + t * radius w * dist u u' := by
    intro θ u u'
    have := subLeDist_13 (I₀ := I₀) (G := G) (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal)
      (w := w) θ u u'
    rw [ht0Impl] at this
    linarith
  have e1 := evalBoundInProof (1 / 2 + e.toNNReal)
    ((spanRange IsSymmSubCondition n om (fun o => submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) ⊞₂ spanRange IsSymmSubCondition n om submoduleZMod_136) ⊞₂ entropyFiltration W L)
    ((spanRange IsSymmSubCondition n om (fun o => submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) ⊞₂ spanRange IsSymmSubCondition n om submoduleZMod_136) ⊞₂
      entropyFiltration W (pairVariables AlgebraicNumbersMatrixIntermediate.E₁ AlgebraicNumbersMatrixIntermediate.R))
  have d1 := (distBound_237 (spanRange IsSymmSubCondition n om (fun o => submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) ⊞₂
    spanRange IsSymmSubCondition n om submoduleZMod_136) _ _).trans AlgebraicNumbersMatrixIntermediate.isOpenMemTarget
  rw [hB] at e1 d1
  have e2 := evalBoundInProof (1 / 2 + e.toNNReal)
    ((spanRange IsSymmSubCondition n om (fun o => submoduleZMod_135 o + ((v + p : ℤ) : ZMod (p ^ n)) * submoduleZMod_136 o) ⊞₂ spanRange IsSymmSubCondition n om submoduleZMod_136) ⊞₂ entropyFiltration W L')
    ((spanRange IsSymmSubCondition n om (fun o => submoduleZMod_135 o + ((v + p : ℤ) : ZMod (p ^ n)) * submoduleZMod_136 o) ⊞₂ spanRange IsSymmSubCondition n om submoduleZMod_136) ⊞₂
      entropyFiltration W (pairVariables (fun o => AlgebraicNumbersMatrixIntermediate.E₁ o + (p : ZMod (p ^ (n + 1))) * AlgebraicNumbersMatrixIntermediate.E₂ o) AlgebraicNumbersMatrixIntermediate.R'))
  have d2 := (distBound_237 (spanRange IsSymmSubCondition n om (fun o => submoduleZMod_135 o + ((v + p : ℤ) : ZMod (p ^ n)) * submoduleZMod_136 o) ⊞₂
    spanRange IsSymmSubCondition n om submoduleZMod_136) _ _).trans AlgebraicNumbersMatrixIntermediate.valuationIff_2
  rw [hB'] at e2 d2
  have m := addLeMid (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG hCardIdentity_16 hHA_3
    (1 / 2 + e.toNNReal)
  rw [AlgebraicNumbersMatrixIntermediate.midEqCone_2 IsSymmSubCondition hw h toNNRealInProof_27, ht0Impl] at m
  have f := evalBoundInProof (1 / 2 + e.toNNReal)
    (labSpanRange IsSymmSubCondition n (lamInProof_10 t lam e om n) (lamInProof_11 t lam e om n) submoduleZMod_135 submoduleZMod_136 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • entropyFiltration W (fun o => (AlgebraicNumbersMatrixIntermediate.E₁ o, submoduleZMod_136 o, AlgebraicNumbersMatrixIntermediate.R o, AlgebraicNumbersMatrixIntermediate.R' o)))
    (labSpanRange IsSymmSubCondition n (lamInProof_10 t lam e om n) (lamInProof_11 t lam e om n) submoduleZMod_135 submoduleZMod_136 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • entropyFiltration W (submoduleSize I₀))
  have differentiableOnGtEval : dist (labSpanRange IsSymmSubCondition n (lamInProof_10 t lam e om n) (lamInProof_11 t lam e om n) submoduleZMod_135 submoduleZMod_136 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • entropyFiltration W (fun o => (AlgebraicNumbersMatrixIntermediate.E₁ o, submoduleZMod_136 o, AlgebraicNumbersMatrixIntermediate.R o, AlgebraicNumbersMatrixIntermediate.R' o)))
      (labSpanRange IsSymmSubCondition n (lamInProof_10 t lam e om n) (lamInProof_11 t lam e om n) submoduleZMod_135 submoduleZMod_136 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • entropyFiltration W (submoduleSize I₀)) ≤ η := by
    refine (distBound_237 _ _ _).trans ?_
    rw [RadialMetricAction.distIdentity, dist_comm]
    have := AlgebraicNumbersMatrixIntermediate.hDistBound_5
    push_cast
    linarith [dist_nonneg (x := entropyFiltration W (submoduleSize I₀)) (y := entropyFiltration W (fun o => (AlgebraicNumbersMatrixIntermediate.E₁ o, submoduleZMod_136 o, AlgebraicNumbersMatrixIntermediate.R o, AlgebraicNumbersMatrixIntermediate.R' o)))]
  have hu0 := onePointZMod_35 IsSymmSubCondition hH hu1 hu2 (fun i μ => (lamBound_9 h i μ).2.2.2.2.1.trans realInProof_91)
    (fun i μ => (lamBound_9 h i μ).2.2.2.2.2.1.trans realInProof_91) (v : ZMod p)
  have hx0 := onePointZMod_35 IsSymmSubCondition hH hx1 hx2 (fun i μ => (lamBound_9 h i μ).2.2.1.trans realInProof_91)
    (fun i μ => (lamBound_9 h i μ).2.2.2.1.trans realInProof_91) (v : ZMod p)
  have hf := submoduleSizeLeAdd (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG hu0
    e.toNNReal
  rw [ht0Impl] at hf
  have hIP : SubmoduleMatrixSubmoduleSize (labSpanRange IsSymmSubCondition n (lamInProof_10 t lam e om n) (lamInProof_11 t lam e om n) submoduleZMod_135 submoduleZMod_136 ((v : ZMod p) : OnePoint (ZMod p))) :=
    (MvPolynomialPolynomialConstBallData.matrixConditionSubmoduleMatrix_2 IsSymmSubCondition hu1 hu2 toNNRealInProof_27 _).2.impMono toNNRealInProof_27.1
  have c := submonoidEndBound_3 (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG hIP hu0
    e.toNNReal (by rw [toNNRealEqLam_2 IsSymmSubCondition h toNNRealInProof_27]; exact hx0) hpr
  rw [toNNRealEqLam_2 IsSymmSubCondition h toNNRealInProof_27, ht0Impl] at c
  have hErrBound := powBoundInProof_853 hM (by linarith : 0 ≤ specCommRingCat_9 + 2 * η + ε₁) hAddLeOne hη hValueNonneg_4 (by linarith)
  have key : t * radius w * √(200 * M ^ 2 * (specCommRingCat_9 + 2 * η + ε₁)) + 9 * (t * radius w * specCommRingCat_9) + 6 * (t * radius w * η) ≤
      t * radius w * (100 * M ^ 2 * √(specCommRingCat_9 + 2 * η + ε₁)) := by
    calc _ = t * radius w * (√(200 * M ^ 2 * (specCommRingCat_9 + 2 * η + ε₁)) + 9 * specCommRingCat_9 + 6 * η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hErrBound primeFactorsInProof_7
  have hAlgebraMapEqHd := mul_le_mul_of_nonneg_left d1 primeFactorsInProof_7
  have hDistGtInl := mul_le_mul_of_nonneg_left d2 primeFactorsInProof_7
  have df' := mul_le_mul_of_nonneg_left differentiableOnGtEval primeFactorsInProof_7
  linarith

end ZeroFreeHalfPlane
