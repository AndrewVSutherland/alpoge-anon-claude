module

public import P.EntropyEstimates.ShiftedEntropyInequality.IndicatorToNNReal
public import P.LogMeasureWeights.WeightFamilyBounds.GamLeCard
public import P.GaloisPrimeEstimates.ScaleParameters.PowLeAdd

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.ToNNRealCoeCastSuccTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.SubalgebraAbsoluteValueCondition ArtinLSeries.Filter ArtinLSeries.Filter.SubfieldMassSubConeData

theorem measureEqIntegral_2 {p : ℕ} [Fact p.Prime] (hW : ZeroFreeHalfPlane.IooCondition) {U : Set ℝ} (hUInclusion_2 : U ⊆ windowRange p)
    {g : ℝ → ℝ} (hg : ∀ μ, μ ∉ U → g μ = 0) : ∫ μ, g μ ∂logMeasure p = ∫ μ in U, g μ / μ := by
  have hIoo : ∀ μ ∈ U, 1 < μ ∧ μ < p := fun μ hμ => ZeroFreeHalfPlane.Cone.oneStrictBound hW (hUInclusion_2 hμ)
  rw [ZeroFreeHalfPlane.measureEqIoi (fun μ hμ => hIoo μ (by by_contra h; exact hμ (hg μ h)))]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun μ hμ => show (0 : ℝ) < μ by linarith [(hIoo μ hμ).1]) (fun μ hμ => ?_)
  rw [hg μ hμ.2, zero_div]

theorem measurePrimeEqIntegral_3 {p : ℕ} [Fact p.Prime] (hW : ZeroFreeHalfPlane.IooCondition) {U : Set ℝ} (hU : MeasurableSet U)
    (hUInclusion_2 : U ⊆ windowRange p) (f : ℝ → ℝ≥0) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p f) (ZeroFreeHalfPlane.aevalEqRange p (U.indicator 1)) = ∫ μ in U, (f μ : ℝ) / μ := by
  unfold weightInner
  rw [measureEqIntegral_2 hW hUInclusion_2 (g := fun μ => (ZeroFreeHalfPlane.aevalEqRange p f μ : ℝ) * ZeroFreeHalfPlane.aevalEqRange p (U.indicator 1) μ)
    (fun μ hμ => by simp [ZeroFreeHalfPlane.aevalEqRange, hμ])]
  refine setIntegral_congr_fun hU (fun μ hμ => ?_)
  simp [ZeroFreeHalfPlane.aevalEqRange, hμ, hUInclusion_2 hμ]

theorem measurePrimeEqIntegral {p : ℕ} [Fact p.Prime] (hW : ZeroFreeHalfPlane.IooCondition) {U : Set ℝ} (hU : MeasurableSet U)
    (hUInclusion_2 : U ⊆ windowRange p) (f : ℝ → ℝ≥0) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p (U.indicator 1)) (ZeroFreeHalfPlane.aevalEqRange p f) = ∫ μ in U, (f μ : ℝ) / μ := by
  unfold weightInner
  rw [measureEqIntegral_2 hW hUInclusion_2 (g := fun μ => (ZeroFreeHalfPlane.aevalEqRange p (U.indicator 1) μ : ℝ) * ZeroFreeHalfPlane.aevalEqRange p f μ)
    (fun μ hμ => by simp [ZeroFreeHalfPlane.aevalEqRange, hμ])]
  refine setIntegral_congr_fun hU (fun μ hμ => ?_)
  simp [ZeroFreeHalfPlane.aevalEqRange, hμ, hUInclusion_2 hμ]

theorem measurePrimeEqIntegral_2 {p : ℕ} [Fact p.Prime] (hW : ZeroFreeHalfPlane.IooCondition) {U : Set ℝ} (hU : MeasurableSet U)
    (hUInclusion_2 : U ⊆ windowRange p) : weightMass p (ZeroFreeHalfPlane.aevalEqRange p (U.indicator 1)) = ∫ μ in U, 1 / μ := by
  unfold weightMass
  rw [measureEqIntegral_2 hW hUInclusion_2 (g := fun μ => (ZeroFreeHalfPlane.aevalEqRange p (U.indicator 1) μ : ℝ))
    (fun μ hμ => by simp [ZeroFreeHalfPlane.aevalEqRange, hμ])]
  refine setIntegral_congr_fun hU (fun μ hμ => ?_)
  simp [ZeroFreeHalfPlane.aevalEqRange, hμ, hUInclusion_2 hμ]

theorem rangeEqMul_12 {m n : ℕ} (h : m ≤ n) (c : ℝ) :
    ∑ j ∈ Finset.range n, (if j < m then c else 0) = m * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hf : (Finset.range n).filter (fun j => j < m) = Finset.range m := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf, Finset.card_range]

theorem rangeEqAdd_30 (r : ℕ) (a b c : ℝ) :
    ∑ i ∈ Finset.range (r + 1), (a + b * i + c * (i : ℝ) ^ 2) =
      a * (r + 1) + b * (r * (r + 1) / 2) + c * (r * (r + 1) * (2 * r + 1) / 6) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem subringEqAdd_3 (r : ℕ) : (subringInProof_13 r : ℝ) = r * (r + 1) * (r + 2) / 6 := by
  have e1 : (r + 1) * r = (r + 1).choose 2 * 2 := by
    have := Nat.add_one_mul_choose_eq r 1
    rwa [Nat.choose_one_right] at this
  have e2 : (r + 2) * (r + 1).choose 2 = (r + 2).choose 3 * 3 := Nat.add_one_mul_choose_eq (r + 1) 2
  have e1' : ((r : ℝ) + 1) * r = ((r + 1).choose 2 : ℝ) * 2 := by exact_mod_cast e1
  have e2' : ((r : ℝ) + 2) * ((r + 1).choose 2 : ℝ) = ((r + 2).choose 3 : ℝ) * 3 := by exact_mod_cast e2
  have hc2Impl : ((r + 1).choose 2 : ℝ) = ((r : ℝ) + 1) * r / 2 := by linarith
  rw [hc2Impl] at e2'
  unfold subringInProof_13
  linarith

theorem coneEqIntegral_2 {p : ℕ} [Fact p.Prime] (hW : ZeroFreeHalfPlane.IooCondition) {U : Set ℝ} (hU : MeasurableSet U)
    (hUInclusion_2 : U ⊆ windowRange p) {r n m k : ℕ} (hm : m ≤ r) (hmn : m ≤ n) (γ : ℝ → ℝ≥0) :
    ZeroFreeHalfPlane.Cone.cardEqT p n (k • ZeroFreeHalfPlane.Cone.coneInProof_2 r γ) (ZeroFreeHalfPlane.elimEqMatrix m U) =
      m * (k * ∫ μ in U, (γ μ : ℝ) / μ) := by
  unfold ZeroFreeHalfPlane.Cone.cardEqT
  rw [← rangeEqMul_12 hmn]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j < m
  · have hJNeR : j < r := lt_of_lt_of_le hj hm
    rw [if_pos hj]
    simp only [ZeroFreeHalfPlane.elimEqMatrix, if_pos hj, Pi.smul_apply, ZeroFreeHalfPlane.Cone.coneInProof_2, if_pos hJNeR]
    rw [measurePrimeEqIntegral_3 hW hU hUInclusion_2, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
    simp [nsmul_eq_mul, mul_div_assoc]
  · rw [if_neg hj]
    simp [ZeroFreeHalfPlane.elimEqMatrix, if_neg hj, weightInner, ZeroFreeHalfPlane.aevalEqRange]

theorem coneEqIntegral {p : ℕ} [Fact p.Prime] (hW : ZeroFreeHalfPlane.IooCondition) {U : Set ℝ} (hU : MeasurableSet U)
    (hUInclusion_2 : U ⊆ windowRange p) {n m : ℕ} (hmn : m ≤ n) :
    ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (ZeroFreeHalfPlane.elimEqMatrix m U) = m * ∫ μ in U, 1 / μ := by
  unfold ZeroFreeHalfPlane.Cone.eNNRealLeMetric
  rw [← rangeEqMul_12 hmn]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j < m
  · rw [if_pos hj]
    simp only [ZeroFreeHalfPlane.elimEqMatrix, if_pos hj]
    exact measurePrimeEqIntegral_2 hW hU hUInclusion_2
  · rw [if_neg hj]
    simp [ZeroFreeHalfPlane.elimEqMatrix, if_neg hj, weightMass, ZeroFreeHalfPlane.aevalEqRange]

theorem rangeEqIntegral {p : ℕ} [Fact p.Prime] (hW : ZeroFreeHalfPlane.IooCondition) {U : Set ℝ} (hU : MeasurableSet U)
    (hUInclusion_2 : U ⊆ windowRange p) {n m : ℕ} (hmn : m ≤ n) :
    ∑ j ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (ZeroFreeHalfPlane.elimEqMatrix m U j)) (ZeroFreeHalfPlane.aevalEqRange p fun μ => μ.toNNReal) =
      m * ∫ μ in U, μ / μ := by
  rw [← rangeEqMul_12 hmn]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j < m
  · rw [if_pos hj]
    simp only [ZeroFreeHalfPlane.elimEqMatrix, if_pos hj]
    rw [measurePrimeEqIntegral hW hU hUInclusion_2]
    refine setIntegral_congr_fun hU (fun μ hμ => ?_)
    have hμ0 : (0 : ℝ) < μ := by linarith [(ZeroFreeHalfPlane.Cone.oneStrictBound hW (hUInclusion_2 hμ)).1]
    simp only [Real.coe_toNNReal _ hμ0.le]
  · rw [if_neg hj]
    simp [ZeroFreeHalfPlane.elimEqMatrix, if_neg hj, weightInner, ZeroFreeHalfPlane.aevalEqRange]

theorem unfoldIfPosLe {U : Set ℝ} {m m' j j' : ℕ} (h : j < m → j' < m') (μ : ℝ) :
    ZeroFreeHalfPlane.elimEqMatrix m U j μ ≤ ZeroFreeHalfPlane.elimEqMatrix m' U j' μ := by
  unfold ZeroFreeHalfPlane.elimEqMatrix
  by_cases h1 : j < m
  · rw [if_pos h1, if_pos (h h1)]
  · rw [if_neg h1]
    exact zero_le

theorem coneEqSubring (hW : ZeroFreeHalfPlane.IooCondition) {p : ℕ} [Fact p.Prime] {r n : ℕ} (hrn : r ≤ n) {U : Set ℝ} (hU : MeasurableSet U)
    (hUInclusion_2 : U ⊆ windowRange p) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) :
    coneInProof_3 p n (coneInProof_6 r r γ) (artinLSeriesFilter_6 r U) =
        ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) + subringInProof_13 r) / 2 * ∫ μ in U, (γ μ : ℝ) / μ ∧
      coneRev_3 p n (coneInProof_6 r r γ) (artinLSeriesFilter_6 r U) =
        ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) - subringInProof_13 r) / 2 * ∫ μ in U, (γ μ : ℝ) / μ ∧
      matrixZModRange p n (artinLSeriesFilter_6 r U) = (subringInProof_13 r : ℝ) * ∫ μ in U, μ / μ ∧
      coneInProof_9 p n (artinLSeriesFilter_6 r U) = (r : ℝ) * (r + 1) / 2 * ∫ μ in U, 1 / μ ∧
      MeasurableConditionCondition n (artinLSeriesFilter_6 r U) ∧ CastSuccSuccCondition p (artinLSeriesFilter_6 r U) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold coneInProof_3
    have hi : ∀ i : Fin (r + 1), ZeroFreeHalfPlane.Cone.cardEqT p n (coneInProof_6 r r γ i) (artinLSeriesFilter_6 r U i) =
        ((r - (i : ℕ) : ℕ) : ℝ) * (((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) := fun i =>
      coneEqIntegral_2 hW hU hUInclusion_2 (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) hrn) γ
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => ((r - i : ℕ) : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ)) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show ((r - i : ℕ) : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) =
        ((r : ℝ) ^ 2 + (-2 * r) * i + 1 * (i : ℝ) ^ 2) * ∫ μ in U, (γ μ : ℝ) / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, rangeEqAdd_30, subringEqAdd_3]
    ring
  · unfold coneRev_3 coneInProof_3
    have hi : ∀ i : Fin (r + 1), ZeroFreeHalfPlane.Cone.cardEqT p n (coneInProof_6 r r γ i) ((artinLSeriesFilter_6 r U ∘ Fin.rev) i) =
        ((i : ℕ) : ℝ) * (((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) := by
      intro i
      have hlt := i.isLt
      have hAevalIdentity_8 : r - ((Fin.rev i : Fin (r + 1)) : ℕ) = i := by rw [Fin.val_rev]; omega
      rw [Function.comp_apply]
      unfold artinLSeriesFilter_6
      rw [hAevalIdentity_8]
      exact coneEqIntegral_2 hW hU hUInclusion_2 (by omega) (by omega) γ
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => (i : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ)) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show (i : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) =
        (0 + (r : ℝ) * i + (-1) * (i : ℝ) ^ 2) * ∫ μ in U, (γ μ : ℝ) / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, rangeEqAdd_30, subringEqAdd_3]
    ring
  · unfold matrixZModRange
    have hi : ∀ i : Fin (r + 1), matrixZMod r i * ∑ j ∈ Finset.range n,
        weightInner p (ZeroFreeHalfPlane.aevalEqRange p (artinLSeriesFilter_6 r U i j)) (ZeroFreeHalfPlane.aevalEqRange p fun μ => μ.toNNReal) =
        ((r : ℝ) / 2 - ((i : ℕ) : ℝ)) * (((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, μ / μ) := fun i =>
      congrArg (matrixZMod r i * ·) (rangeEqIntegral hW hU hUInclusion_2 (le_trans (Nat.sub_le _ _) hrn))
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => ((r : ℝ) / 2 - (i : ℝ)) * (((r - i : ℕ) : ℝ) * ∫ μ in U, μ / μ)) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show ((r : ℝ) / 2 - (i : ℝ)) * (((r - i : ℕ) : ℝ) * ∫ μ in U, μ / μ) =
        ((r : ℝ) ^ 2 / 2 + (-3 * r / 2) * i + 1 * (i : ℝ) ^ 2) * ∫ μ in U, μ / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, rangeEqAdd_30, subringEqAdd_3]
    ring
  · unfold coneInProof_9
    have hi : ∀ i : Fin (r + 1), ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (artinLSeriesFilter_6 r U i) =
        ((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, 1 / μ := fun i =>
      coneEqIntegral hW hU hUInclusion_2 (le_trans (Nat.sub_le _ _) hrn)
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((r - i : ℕ) : ℝ) * ∫ μ in U, 1 / μ) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show ((r - i : ℕ) : ℝ) * ∫ μ in U, 1 / μ =
        ((r : ℝ) + (-1) * i + 0 * (i : ℝ) ^ 2) * ∫ μ in U, 1 / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, rangeEqAdd_30]
    ring
  · exact fun i => measurableConditionCone (le_trans (Nat.sub_le _ _) hrn) hU
  · refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
    · exact unfoldIfPosLe (fun h => by simp only [Fin.val_succ, Fin.coe_castSucc] at h ⊢; omega) μ
    · exact unfoldIfPosLe (fun h => by simp only [Fin.val_succ, Fin.coe_castSucc] at h ⊢; omega) μ

end ArtinLSeries.Filter.ToNNRealCoeCastSuccTheory
