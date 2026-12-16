module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.NNRealCoeNonneg2
public import P.ResidueConePoints.ProfileSpans.OfBlowupDataOfSeq
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.NNRealCoeNonneg
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.OnePointForallMemMap

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IndicatorProfiles.ValRevAeRestrictMemTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts ArtinLSeries.IndicatorProfiles

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

def minToNNReal_2 (r : ℕ) (a : ℝ≥0) (b c : ℕ → ℝ → ℝ≥0) : FinSignTypeAttributeData r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * min (a * b j μ) μ.toNNReal + a * c j μ

def toNNRealInProof_23 (r : ℕ) (a : ℝ≥0) (b : ℕ → ℝ → ℝ≥0) : FinSignTypeAttributeData r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * (a * b j μ - μ.toNNReal)

theorem toNNRealIdentity_29 (r : ℕ) (a : ℝ≥0) (b c : ℕ → ℝ → ℝ≥0) :
    a • artinLSeries_2 r b c = minToNNReal_2 r a b c + toNNRealInProof_23 r a b := by
  funext i j μ
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, artinLSeries_2, minToNNReal_2, toNNRealInProof_23]
  have h : min (a * b j μ) μ.toNNReal + (a * b j μ - μ.toNNReal) = a * b j μ := by
    rcases le_total (a * b j μ) μ.toNNReal with h | h
    · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
    · rw [min_eq_right h, add_tsub_cancel_of_le h]
  calc a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ)
      = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (a * b j μ) + a * c j μ := by ring
    _ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (min (a * b j μ) μ.toNNReal + (a * b j μ - μ.toNNReal)) + a * c j μ := by
        rw [h]
    _ = _ := by ring

theorem measurableInProof_33 (L : PolynomialAPosMeasurableCondition p n) : MeasurableConditionCondition n (minToNNReal_2 r L.a L.b L.c) := by
  intro i
  obtain ⟨hbmImpl, ⟨BbImpl, hBBound_6⟩, hba, hbz⟩ := L.measurableConditionPolynomial_2
  obtain ⟨hcmImpl, ⟨Bc, hBc⟩, hca, hcz⟩ := L.measurableConditionPolynomial
  refine ⟨fun m => ?_, ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a * BbImpl) + L.a * Bc, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ : ℝ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * min (L.a * L.b m μ) μ.toNNReal + L.a * L.c m μ
    exact (measurable_const.mul ((measurable_const.mul (hbmImpl m)).min measurable_real_toNNReal)).add
      (measurable_const.mul (hcmImpl m))
  · exact add_le_add (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
      (mul_le_mul_of_nonneg_left (hBBound_6 m μ) (by positivity))) (by positivity))
      (mul_le_mul_of_nonneg_left (hBc m μ) (by positivity))
  · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_min (mul_le_mul_of_nonneg_left (hba m μ) (by positivity))
      le_rfl) (by positivity)) (mul_le_mul_of_nonneg_left (hca m μ) (by positivity))
  · have hb0Impl := hbz m (L.hPolynomialLeN.trans hm)
    have hc0 := hcz m (L.hPolynomialLeN.trans hm)
    have hz : ∀ x : ℝ≥0, min 0 x = 0 := fun x => min_eq_left zero_le
    funext μ
    simp [minToNNReal_2, hb0Impl, hc0, hz]

theorem toNNRealInProof_24 (L : PolynomialAPosMeasurableCondition p n) : MeasurableConditionCondition n (toNNRealInProof_23 r L.a L.b) := by
  intro i
  obtain ⟨hbmImpl, ⟨BbImpl, hBBound_6⟩, hba, hbz⟩ := L.measurableConditionPolynomial_2
  refine ⟨fun m => ?_, ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a * BbImpl), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ : ℝ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a * L.b m μ - μ.toNNReal)
    exact measurable_const.mul ((measurable_const.mul (hbmImpl m)).sub measurable_real_toNNReal)
  · exact mul_le_mul_of_nonneg_left (tsub_le_self.trans (mul_le_mul_of_nonneg_left (hBBound_6 m μ) (by positivity)))
      (by positivity)
  · exact mul_le_mul_of_nonneg_left (tsub_le_tsub_right (mul_le_mul_of_nonneg_left (hba m μ) (by positivity)) _)
      (by positivity)
  · have hb0Impl := hbz m (L.hPolynomialLeN.trans hm)
    funext μ
    simp [toNNRealInProof_23, hb0Impl]

theorem succCastSucc_3 (L : PolynomialAPosMeasurableCondition p n) : UnivFilterCondition_2 p (minToNNReal_2 r L.a L.b L.c) := by
  intro i j μ _
  simp only [minToNNReal_2]
  have h : r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ) := by
    show r - ((i : ℕ) + 1) ≤ r - (i : ℕ)
    omega
  have h' : ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) ≤ ((r - ((i.castSucc : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) :=
    Nat.cast_le.2 h
  exact add_le_add (mul_le_mul_of_nonneg_right h' (by positivity)) le_rfl

theorem toNNRealInProof_22 (L : PolynomialAPosMeasurableCondition p n) : UnivFilterCondition_2 p (toNNRealInProof_23 r L.a L.b) := by
  intro i j μ _
  simp only [toNNRealInProof_23]
  have h : r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ) := by
    show r - ((i : ℕ) + 1) ≤ r - (i : ℕ)
    omega
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (by positivity)

theorem castSuccLeSucc_2 (L : PolynomialAPosMeasurableCondition p n) (i : Fin r) (l : ℕ) (μ : ℝ) :
    minToNNReal_2 r L.a L.b L.c i.castSucc l μ ≤ minToNNReal_2 r L.a L.b L.c i.succ l μ + μ.toNNReal := by
  simp only [minToNNReal_2]
  have h : r - ((i.castSucc : Fin (r + 1)) : ℕ) = r - ((i.succ : Fin (r + 1)) : ℕ) + 1 := by
    show r - (i : ℕ) = r - ((i : ℕ) + 1) + 1
    have := i.2
    omega
  rw [h, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hm : min (L.a * L.b l μ) μ.toNNReal ≤ μ.toNNReal := min_le_right _ _
  calc _ = ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) * min (L.a * L.b l μ) μ.toNNReal + L.a * L.c l μ +
        min (L.a * L.b l μ) μ.toNNReal := by ring
    _ ≤ _ := add_le_add le_rfl hm
omit [Fact p.Prime] in
private theorem icoMembership_6 : ∀ᵐ μ ∂(logMeasure p), μ ∈ Set.Ico (1 : ℝ) p := by
  unfold logMeasure
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ico)

private theorem integrableGtMeasure_13 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hfB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ ≤ B) (hgB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, g μ ≤ B) :
    Integrable (fun μ => (ZeroFreeHalfPlane.aevalEqRange p f μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p g μ : ℝ)) (logMeasure p) := by
  obtain ⟨FInProof, hBf⟩ := hfB
  obtain ⟨KerIsOfFinAddOrderRangeKerData, hBg⟩ := hgB
  have memSupportIffCoeffSum : Measurable (ZeroFreeHalfPlane.aevalEqRange p f) := hf.indicator ZeroFreeHalfPlane.Cone.measurableSetInProof
  have lamBinEntropy : Measurable (ZeroFreeHalfPlane.aevalEqRange p g) := hg.indicator ZeroFreeHalfPlane.Cone.measurableSetInProof
  refine Integrable.of_bound (memSupportIffCoeffSum.coe_nnreal_real.mul lamBinEntropy.coe_nnreal_real).aestronglyMeasurable
    ((FInProof : ℝ) * KerIsOfFinAddOrderRangeKerData) ?_
  filter_upwards [icoMembership_6 (p := p)] with μ hμ
  have h1 : ZeroFreeHalfPlane.aevalEqRange p f μ ≤ FInProof := by
    unfold ZeroFreeHalfPlane.aevalEqRange
    exact (Set.indicator_le_self _ _ μ).trans (hBf μ hμ)
  have h2 : ZeroFreeHalfPlane.aevalEqRange p g μ ≤ KerIsOfFinAddOrderRangeKerData := by
    unfold ZeroFreeHalfPlane.aevalEqRange
    exact (Set.indicator_le_self _ _ μ).trans (hBg μ hμ)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' h1 h2

private theorem artinLSeriesEqZero (r : ℕ) : ∑ i : Fin (r + 1), ArtinLSeries.ProjectiveLineCones.matrixZMod r i = 0 := by
  have h2 : (∑ i : Fin (r + 1), ((i : ℕ) : ℝ)) * 2 = ((r : ℝ) + 1) * r := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)]
    have h := Finset.sum_range_id_mul_two (r + 1)
    rw [Nat.add_sub_cancel] at h
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h'
    linarith
  simp only [ArtinLSeries.ProjectiveLineCones.matrixZMod, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  linarith

private theorem artinLSeriesIdentity_5 (i : Fin (r + 1)) : ArtinLSeries.ProjectiveLineCones.matrixZMod r (Fin.rev i) = -ArtinLSeries.ProjectiveLineCones.matrixZMod r i := by
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
  have e : r + 1 - ((i : ℕ) + 1) = r - (i : ℕ) := by omega
  simp only [ArtinLSeries.ProjectiveLineCones.matrixZMod, Fin.val_rev, e, Nat.cast_sub hi]
  ring
theorem coneIdentity_105 (L : PolynomialAPosMeasurableCondition p n) :
    3 * (coneInProof_3 p n (minToNNReal_2 r L.a L.b L.c) (indicatorMatrixZMod r L.a L.b L.c) +
      coneRev_3 p n (toNNRealInProof_23 r L.a L.b) (indicatorMatrixZMod r L.a L.b L.c)) - matrixZModRange p n (indicatorMatrixZMod r L.a L.b L.c) =
      coneInProof_3 p n (indicatorMatrixZMod r L.a L.b L.c) (indicatorMatrixZMod r L.a L.b L.c) := by
  have hTendstoIdentity_2 : MeasurableConditionCondition n (minToNNReal_2 r L.a L.b L.c) := measurableInProof_33 L
  have algebraicClosureInProof_18 : MeasurableConditionCondition n (toNNRealInProof_23 r L.a L.b) := toNNRealInProof_24 L
  have hAevalGt_2 : MeasurableConditionCondition n (indicatorMatrixZMod r L.a L.b L.c) := CoeZeroMeasurableSetTheory.nNRealCoeNonneg_2 L
  set Y := minToNNReal_2 r L.a L.b L.c with hY
  set X := toNNRealInProof_23 r L.a L.b with hX
  set K := indicatorMatrixZMod r L.a L.b L.c with hK
  have logHeightBound : ∀ {T : FinSignTypeAttributeData r}, MeasurableConditionCondition n T → ∀ i j, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, T i j μ ≤ B :=
    fun hT i j => by
      obtain ⟨-, ⟨B, hB⟩, -, -⟩ := hT i
      exact ⟨B, fun μ _ => hB j μ⟩
  have hMeasurableIdentity_8 : ∀ {T : FinSignTypeAttributeData r}, MeasurableConditionCondition n T → ∀ i j, Measurable (T i j) := fun hT i j => (hT i).1 j
  have weightInProof : Measurable fun μ : ℝ => μ.toNNReal := measurable_real_toNNReal
  have hToOverEqSpecIdentity_2 : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, (fun μ : ℝ => μ.toNNReal) μ ≤ B :=
    ⟨(p : ℝ).toNNReal, fun μ hμ => Real.toNNReal_le_toNNReal hμ.2.le⟩
  have SubDegCondition : ∀ i j, Integrable (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (Y i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (K i j) μ : ℝ)) (logMeasure p) :=
    fun i j => integrableGtMeasure_13 (hMeasurableIdentity_8 hTendstoIdentity_2 i j) (hMeasurableIdentity_8 hAevalGt_2 i j) (logHeightBound hTendstoIdentity_2 i j) (logHeightBound hAevalGt_2 i j)
  have countInProof : ∀ i j, Integrable (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (X i j) μ : ℝ) *
      (ZeroFreeHalfPlane.aevalEqRange p (K (Fin.rev i) j) μ : ℝ)) (logMeasure p) :=
    fun i j => integrableGtMeasure_13 (hMeasurableIdentity_8 algebraicClosureInProof_18 i j) (hMeasurableIdentity_8 hAevalGt_2 _ j) (logHeightBound algebraicClosureInProof_18 i j) (logHeightBound hAevalGt_2 _ j)
  have matrixFromBlocks : ∀ i j, Integrable (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (K i j) μ : ℝ) *
      (ZeroFreeHalfPlane.aevalEqRange p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (logMeasure p) :=
    fun i j => integrableGtMeasure_13 (hMeasurableIdentity_8 hAevalGt_2 i j) weightInProof (logHeightBound hAevalGt_2 i j) hToOverEqSpecIdentity_2
  have hIndepEqIdealCondition : ∀ i j, Integrable (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (K i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (K i j) μ : ℝ)) (logMeasure p) :=
    fun i j => integrableGtMeasure_13 (hMeasurableIdentity_8 hAevalGt_2 i j) (hMeasurableIdentity_8 hAevalGt_2 i j) (logHeightBound hAevalGt_2 i j) (logHeightBound hAevalGt_2 i j)
  have hptImpl : ∀ j μ, ∑ i : Fin (r + 1), (3 * ((ZeroFreeHalfPlane.aevalEqRange p (Y i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (K i j) μ : ℝ)) +
      3 * ((ZeroFreeHalfPlane.aevalEqRange p (X i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (K (Fin.rev i) j) μ : ℝ)) -
      2 * (ArtinLSeries.ProjectiveLineCones.matrixZMod r i * ((ZeroFreeHalfPlane.aevalEqRange p (K i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) =
      ∑ i : Fin (r + 1), (ZeroFreeHalfPlane.aevalEqRange p (K i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (K i j) μ : ℝ) := by
    intro j μ
    by_cases hm : μ ∈ windowRange p
    swap
    · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hm]
    simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hm]
    by_cases hh : μ ∈ artinLSeries_5 (L.a : ℝ)
    swap
    · have h0 : ∀ i, K i j μ = 0 := fun i => by
        simp only [hK, indicatorMatrixZMod]
        exact Set.indicator_of_notMem hh _
      simp [h0]
    have ha' : (0 : ℝ) < L.a := NNReal.coe_pos.2 L.a_pos
    have hABound_4 : (0.76 : ℝ) * L.a ≤ μ := hh
    have hμ0 : 0 ≤ μ := by linarith
    have hB0 : (0 : ℝ) ≤ L.b j μ := NNReal.coe_nonneg _
    have hC0Impl : (0 : ℝ) ≤ L.c j μ := NNReal.coe_nonneg _
    obtain ⟨m, hmdImpl⟩ : ∃ m : ℝ, m = min ((L.a : ℝ) * (L.b j μ : ℝ)) μ := ⟨_, rfl⟩
    obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = max ((L.a : ℝ) * (L.b j μ : ℝ) - μ) 0 := ⟨_, rfl⟩
    obtain ⟨g, hgd⟩ : ∃ g : ℝ, g = toFunInvFun_3 (L.a : ℝ) L.b j μ := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + (r : ℝ) * (L.b j μ : ℝ) / 2) := ⟨_, rfl⟩
    have hg' : g = max 0 (6 * m - 3 * (L.a : ℝ) * (L.b j μ : ℝ) - 2 * μ) := by rw [hgd, hmdImpl]; rfl
    have hmxImpl : m + x = (L.a : ℝ) * (L.b j μ : ℝ) := by
      rw [hmdImpl, hxd]
      rcases le_total ((L.a : ℝ) * (L.b j μ : ℝ)) μ with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    have hgg : g * (6 * m - 3 * (L.a : ℝ) * (L.b j μ : ℝ) - 2 * μ) = g ^ 2 := by
      rw [hg']
      rcases le_total (6 * m - 3 * (L.a : ℝ) * (L.b j μ : ℝ) - 2 * μ) 0 with h | h
      · rw [max_eq_left h]; ring
      · rw [max_eq_right h]; ring
    have hg0 : 0 ≤ g := by rw [hg']; exact le_max_left _ _
    have hgleImpl : g ≤ 3 * (L.a : ℝ) * (L.b j μ : ℝ) := by
      rw [hg']
      refine max_le (by positivity) ?_
      have : m ≤ (L.a : ℝ) * (L.b j μ : ℝ) := by rw [hmdImpl]; exact min_le_left _ _
      linarith
    have hρ : ∀ i : Fin (r + 1), -((r : ℝ) / 2) ≤ ArtinLSeries.ProjectiveLineCones.matrixZMod r i ∧ ArtinLSeries.ProjectiveLineCones.matrixZMod r i ≤ (r : ℝ) / 2 := fun i => by
      have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
      have hi0Impl : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      simp only [ArtinLSeries.ProjectiveLineCones.matrixZMod]
      constructor <;> linarith
    have hKEqPeriodPair : ∀ i, (K i j μ : ℝ) = A + g * ArtinLSeries.ProjectiveLineCones.matrixZMod r i := fun i => by
      have e : K i j μ = (A + g * ArtinLSeries.ProjectiveLineCones.matrixZMod r i).toNNReal := by
        rw [hA, hgd]
        simp only [hK, indicatorMatrixZMod]
        exact Set.indicator_of_mem hh _
      obtain ⟨h1, -⟩ := hρ i
      rw [e, Real.coe_toNNReal]
      rw [hA]
      nlinarith [mul_nonneg (sub_nonneg.2 hgleImpl) (show (0 : ℝ) ≤ (r : ℝ) / 2 by positivity),
        mul_nonneg hg0 (show 0 ≤ ArtinLSeries.ProjectiveLineCones.matrixZMod r i + (r : ℝ) / 2 by linarith), mul_nonneg ha'.le hC0Impl]
    have topInProof_64 : ∀ i : Fin (r + 1), (Y i j μ : ℝ) = ((r : ℝ) / 2 + ArtinLSeries.ProjectiveLineCones.matrixZMod r i) * m + (L.a : ℝ) * L.c j μ :=
      fun i => by
        have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
        simp only [hY, minToNNReal_2, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_min,
          Real.coe_toNNReal _ hμ0, Nat.cast_sub hi, ← hmdImpl, ArtinLSeries.ProjectiveLineCones.matrixZMod]
        ring
    have hXv : ∀ i : Fin (r + 1), (X i j μ : ℝ) = ((r : ℝ) / 2 + ArtinLSeries.ProjectiveLineCones.matrixZMod r i) * x := fun i => by
      have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
      simp only [hX, toNNRealInProof_23, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_sub_def,
        Real.coe_toNNReal _ hμ0, Nat.cast_sub hi, ← hxd, ArtinLSeries.ProjectiveLineCones.matrixZMod]
      ring
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (g := fun i => (3 * m * A + 3 * ((r : ℝ) / 2 * m + (L.a : ℝ) * L.c j μ) * g +
        3 * x * A - 3 * ((r : ℝ) / 2) * x * g - 2 * μ * A - 2 * A * g) * ArtinLSeries.ProjectiveLineCones.matrixZMod r i) (fun i _ => by
        rw [topInProof_64 i, hXv i, hKEqPeriodPair i, hKEqPeriodPair (Fin.rev i), artinLSeriesIdentity_5, Real.coe_toNNReal _ hμ0]
        linear_combination (3 * ((r : ℝ) / 2) * A - 3 * g * ArtinLSeries.ProjectiveLineCones.matrixZMod r i ^ 2) * hmxImpl +
          ArtinLSeries.ProjectiveLineCones.matrixZMod r i ^ 2 * hgg - A * hA),
      ← Finset.mul_sum, artinLSeriesEqZero, mul_zero]
  have hL : 3 * (coneInProof_3 p n Y K + coneRev_3 p n X K) - matrixZModRange p n K = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (3 * ((ZeroFreeHalfPlane.aevalEqRange p (Y i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (K i j) μ : ℝ)) +
      3 * ((ZeroFreeHalfPlane.aevalEqRange p (X i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (K (Fin.rev i) j) μ : ℝ)) -
      2 * (ArtinLSeries.ProjectiveLineCones.matrixZMod r i * ((ZeroFreeHalfPlane.aevalEqRange p (K i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂logMeasure p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1),
        (3 * ((ZeroFreeHalfPlane.aevalEqRange p (Y i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (K i j) μ : ℝ)) +
        3 * ((ZeroFreeHalfPlane.aevalEqRange p (X i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (K (Fin.rev i) j) μ : ℝ)) -
        2 * (ArtinLSeries.ProjectiveLineCones.matrixZMod r i * ((ZeroFreeHalfPlane.aevalEqRange p (K i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂logMeasure p =
        ∑ i : Fin (r + 1), (3 * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (Y i j)) (ZeroFreeHalfPlane.aevalEqRange p (K i j)) +
          3 * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (X i j)) (ZeroFreeHalfPlane.aevalEqRange p (K (Fin.rev i) j)) -
          2 * (ArtinLSeries.ProjectiveLineCones.matrixZMod r i * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (K i j)) (ZeroFreeHalfPlane.aevalEqRange p fun μ : ℝ => μ.toNNReal))) := fun j => by
      have hI : ∀ i, Integrable (fun μ => 3 * ((ZeroFreeHalfPlane.aevalEqRange p (Y i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (K i j) μ : ℝ)) +
          3 * ((ZeroFreeHalfPlane.aevalEqRange p (X i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (K (Fin.rev i) j) μ : ℝ))) (logMeasure p) :=
        fun i => ((SubDegCondition i j).const_mul 3).add ((countInProof i j).const_mul 3)
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_sub (hI i) (((matrixFromBlocks i j).const_mul (ArtinLSeries.ProjectiveLineCones.matrixZMod r i)).const_mul 2),
          integral_add ((SubDegCondition i j).const_mul 3) ((countInProof i j).const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
        rfl
      · intro i _
        exact (hI i).sub (((matrixFromBlocks i j).const_mul (ArtinLSeries.ProjectiveLineCones.matrixZMod r i)).const_mul 2)
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    unfold coneRev_3 coneInProof_3 matrixZModRange ZeroFreeHalfPlane.Cone.cardEqT
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_add, Function.comp_apply]
  have hR : coneInProof_3 p n K K = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (ZeroFreeHalfPlane.aevalEqRange p (K i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (K i j) μ : ℝ) ∂logMeasure p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1), (ZeroFreeHalfPlane.aevalEqRange p (K i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (K i j) μ : ℝ) ∂logMeasure p =
        ∑ i : Fin (r + 1), weightInner p (ZeroFreeHalfPlane.aevalEqRange p (K i j)) (ZeroFreeHalfPlane.aevalEqRange p (K i j)) := fun j => by
      rw [integral_finsetSum]
      · rfl
      · intro i _
        exact hIndepEqIdealCondition i j
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun μ => hptImpl j μ)
private theorem submoduleMatrix_207 {Γ : Type} (Y : MixedSampleSpace → Γ) : IsFixedByStabilizer Y (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [RadialMetricAction.valueEqZero_3]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [RadialMetricAction.valueEqZero_3]

theorem coneRevLeMatrix (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : PolynomialAPosMeasurableCondition p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier)
    (hℓ : ∀ v, (ℓ v).idealInclusion p = v) {Δ : Type} {Z' : MixedSampleSpace → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, IsFixedByStabilizer Z' (y v)) (hZImpl : IsUniformLocal Z) (indepInProof_43 : Indep Z Z') (s : SpecAlgebraicClosureCarrier) :
    radius (coneRev S n (indicatorMatrixZMod r L.a L.b L.c) Z s) ^ 2 ≤
      conePairing (coneRevIdealInclusion S L r N ℓ y Z s) (coneRev S n (indicatorMatrixZMod r L.a L.b L.c) Z s) := by
  classical
  have hTendstoIdentity_2 : MeasurableConditionCondition n (minToNNReal_2 r L.a L.b L.c) := measurableInProof_33 L
  have algebraicClosureInProof_18 : MeasurableConditionCondition n (toNNRealInProof_23 r L.a L.b) := toNNRealInProof_24 L
  have hAevalGt_2 : MeasurableConditionCondition n (indicatorMatrixZMod r L.a L.b L.c) := CoeZeroMeasurableSetTheory.nNRealCoeNonneg_2 L
  have hIndexEqSubgroup : CastSuccSuccCondition p (indicatorMatrixZMod r L.a L.b L.c) := CoeZeroMeasurableSetTheory.nNRealCoeNonneg_4 L
  obtain ⟨u, hud⟩ : ∃ u : OnePoint (ZMod p) → W.M.F, u = fun v => if v ∈ N then y v else 0 := ⟨_, rfl⟩
  have hu : ∀ v, SubmoduleMatrixSubmoduleSize (u v) := by
    intro v
    rw [hud]
    dsimp only
    split_ifs with hvImpl
    · exact (hy v hvImpl).impMono indepInProof_43.2.1
    · exact ⟨∅, submoduleMatrix_207 _⟩
  have key := ArtinLSeries.ProjectiveLineCones.coneLeMatrix_2 S hW hn hZImpl hAevalGt_2 hIndexEqSubgroup N (fun _ => minToNNReal_2 r L.a L.b L.c)
    (fun _ => toNNRealInProof_23 r L.a L.b) (fun _ => hTendstoIdentity_2) (fun _ => algebraicClosureInProof_18) (fun _ => toNNRealInProof_22 L)
    (fun _ i l μ _ _ => castSuccLeSucc_2 L i l μ) ℓ ℓ hℓ hℓ (fun _ _ => succCastSucc_3 L) u hu s
  simp only [Finset.sum_const, hN, nsmul_eq_mul, Nat.cast_ofNat] at key
  have hlab : fibZMod p N (fun v => coneRev S n (minToNNReal_2 r L.a L.b L.c) Z (ℓ v) ⊞₂ coneRev S n (toNNRealInProof_23 r L.a L.b) Z (ℓ v) ⊞₂
      u v) (s.idealInclusion p) = coneRevIdealInclusion S L r N ℓ y Z s := by
    unfold coneRevIdealInclusion
    apply OnePointMeasurableRealToNNRealTheory.memMapInvFunEq
    intro v hvImpl
    rw [toNNRealIdentity_29, addIdentity_40 S hTendstoIdentity_2 algebraicClosureInProof_18 hZImpl]
    simp only [hud, if_pos hvImpl]
  have hn2 : radius (coneRev S n (indicatorMatrixZMod r L.a L.b L.c) Z s) ^ 2 = coneInProof_3 p n (indicatorMatrixZMod r L.a L.b L.c) (indicatorMatrixZMod r L.a L.b L.c) := by
    rw [← ArtinLSeries.ProjectiveLineCones.matrixIdentity_32 S hAevalGt_2 hAevalGt_2 hZImpl s]
    unfold conePairing
    rw [dist_self]
    ring
  rw [hn2, ← coneIdentity_105 L, ← hlab]
  exact key

end ArtinLSeries.IndicatorProfiles.ValRevAeRestrictMemTheory
