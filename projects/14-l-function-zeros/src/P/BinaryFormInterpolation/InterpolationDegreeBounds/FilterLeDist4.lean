module

public import P.BinaryFormInterpolation.InterpolationDegreeBounds.AbsAddLeGcongr
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.MinMax
public import P.Framework.SubmoduleSystems.L2Filtrations.MemLpGtMeasure
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import P.Framework.SubmoduleSystems.L2Filtrations.AddIdentity
public import P.Framework.SubmoduleSystems.L2Filtrations.JointRankMeasure
public import P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.PullEqFam
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SatTendstoAtTopCiSup
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.SetOfMemEqFloorLeIffTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction ArtinLSeries.NodeInterpolation.InfLeSupMinTheory ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem minMaxEqIccImage {κ : ℝ} (hκ : 0 < κ) {b intermediateFieldFrame : ℕ} (hb : 1 ≤ b) (finiteIndexInProof_16 : b ∣ 2 * intermediateFieldFrame) (θ x : ℝ) :
    minMax_5 κ b intermediateFieldFrame θ x ^ 2 = ∑ i ∈ iccImage intermediateFieldFrame b, (2 * (i : ℝ) * b - (b : ℝ) ^ 2) *
      (Set.Ici (κ * ((i : ℝ) - intermediateFieldFrame - θ))).indicator (fun _ => (1 : ℝ)) x := by
  obtain ⟨PriorityBleLeOfBleEqTrueBleClass, hK⟩ := finiteIndexInProof_16
  have hb0Impl : (0 : ℝ) < b := by exact_mod_cast hb
  have hMulEqMulDivCancelLeft : 2 * intermediateFieldFrame / b = PriorityBleLeOfBleEqTrueBleClass := by rw [hK]; exact Nat.mul_div_cancel_left PriorityBleLeOfBleEqTrueBleClass (by omega)
  have hMulDistinct_2 : (PriorityBleLeOfBleEqTrueBleClass : ℝ) * b = 2 * (intermediateFieldFrame : ℝ) := by
    have : ((2 * intermediateFieldFrame : ℕ) : ℝ) = ((b * PriorityBleLeOfBleEqTrueBleClass : ℕ) : ℝ) := by rw [hK]
    push_cast at this; linarith
  have hinj : Set.InjOn (· * b) (Finset.Icc 1 (2 * intermediateFieldFrame / b) : Set ℕ) := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_right (by omega) h
  unfold iccImage
  have hIccEqIco : Finset.Icc 1 PriorityBleLeOfBleEqTrueBleClass = Finset.Ico 1 (PriorityBleLeOfBleEqTrueBleClass + 1) := by ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [Finset.sum_image hinj, hMulEqMulDivCancelLeft, hIccEqIco, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  set y : ℝ := x / κ + intermediateFieldFrame + θ with hy
  set m : ℝ := min (max y 0) (2 * (intermediateFieldFrame : ℝ)) with hm
  set k : ℤ := ⌊m / b⌋ with hk
  have hm0 : 0 ≤ m := le_min (le_max_right _ _) (by positivity)
  have hMultiplicityEqBy : m ≤ 2 * (intermediateFieldFrame : ℝ) := min_le_right _ _
  have hk0Impl : 0 ≤ k := Int.floor_nonneg.2 (div_nonneg hm0 hb0Impl.le)
  have hKBound : k ≤ PriorityBleLeOfBleEqTrueBleClass := by
    rw [hk, Int.floor_le_iff]
    have : m / b ≤ PriorityBleLeOfBleEqTrueBleClass := by rw [div_le_iff₀ hb0Impl]; linarith
    push_cast; linarith
  have hSupIdentity : minMax_5 κ b intermediateFieldFrame θ x = b * k := rfl
  have key : ∀ t ∈ Finset.range PriorityBleLeOfBleEqTrueBleClass, (2 * (((1 + t) * b : ℕ) : ℝ) * b - (b : ℝ) ^ 2) *
      (Set.Ici (κ * ((((1 + t) * b : ℕ) : ℝ) - intermediateFieldFrame - θ))).indicator (fun _ => (1 : ℝ)) x =
      if (t : ℤ) < k then (((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2 else 0 := by
    intro t ht
    have htKImpl : t < PriorityBleLeOfBleEqTrueBleClass := Finset.mem_range.1 ht
    have hc0 : (0 : ℝ) < ((1 + t : ℕ) : ℝ) * b := by positivity
    have hcR : ((1 + t : ℕ) : ℝ) * b ≤ 2 * (intermediateFieldFrame : ℝ) := by
      rw [← hMulDistinct_2]
      have : ((1 + t : ℕ) : ℝ) ≤ PriorityBleLeOfBleEqTrueBleClass := by exact_mod_cast (by omega : 1 + t ≤ PriorityBleLeOfBleEqTrueBleClass)
      exact mul_le_mul_of_nonneg_right this hb0Impl.le
    have hiff : x ∈ Set.Ici (κ * ((((1 + t) * b : ℕ) : ℝ) - intermediateFieldFrame - θ)) ↔ (t : ℤ) < k := by
      rw [Set.mem_Ici]
      have e1 : κ * ((((1 + t) * b : ℕ) : ℝ) - intermediateFieldFrame - θ) ≤ x ↔ ((1 + t : ℕ) : ℝ) * b ≤ y := by
        rw [hy]
        push_cast
        constructor
        · intro h
          have := (le_div_iff₀ hκ).2 (by linarith : ((1 + (t : ℝ)) * b - intermediateFieldFrame - θ) * κ ≤ x)
          linarith
        · intro h
          have h' : (1 + (t : ℝ)) * b - intermediateFieldFrame - θ ≤ x / κ := by linarith
          have := (le_div_iff₀ hκ).1 h'
          linarith
      have e2 : (t : ℤ) < k ↔ ((1 + t : ℕ) : ℝ) * b ≤ m := by
        rw [hk, Int.lt_iff_add_one_le, Int.le_floor, le_div_iff₀ hb0Impl]
        push_cast
        constructor <;> intro h <;> linarith
      have e3Impl : ((1 + t : ℕ) : ℝ) * b ≤ m ↔ ((1 + t : ℕ) : ℝ) * b ≤ y := by
        rw [hm, le_min_iff, le_max_iff]
        constructor
        · rintro ⟨h | h, -⟩
          · exact h
          · linarith
        · intro h
          exact ⟨Or.inl h, hcR⟩
      rw [e1, e2, e3Impl]
    by_cases h : (t : ℤ) < k
    · rw [Set.indicator_of_mem (hiff.2 h), if_pos h]
      push_cast
      ring
    · rw [Set.indicator_of_notMem (fun hx => h (hiff.1 hx)), if_neg h]
      ring
  rw [Finset.sum_congr rfl key]
  set topEquivFin : ℕ := k.toNat with hknImpl
  have hSupportHouseEqBy_2 : (topEquivFin : ℤ) = k := Int.toNat_of_nonneg hk0Impl
  have hIciInProof : topEquivFin ≤ PriorityBleLeOfBleEqTrueBleClass := by omega
  rw [← Finset.sum_range_add_sum_Ico _ hIciInProof]
  have h1 : ∑ t ∈ Finset.range topEquivFin, (if (t : ℤ) < k then (((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2 else 0) =
      ∑ t ∈ Finset.range topEquivFin, ((((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2) :=
    Finset.sum_congr rfl fun t ht => if_pos (by have := Finset.mem_range.1 ht; omega)
  have h2 : ∑ t ∈ Finset.Ico topEquivFin PriorityBleLeOfBleEqTrueBleClass, (if (t : ℤ) < k then (((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun t ht => if_neg (by have := (Finset.mem_Ico.1 ht).1; omega)
  rw [h1, h2, add_zero, Finset.sum_range_sub (fun t : ℕ => ((t : ℝ) * b) ^ 2) topEquivFin, hSupIdentity]
  have : ((topEquivFin : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hSupportHouseEqBy_2
  rw [this]
  push_cast
  ring

theorem minMaxIdentity_2 {κ : ℝ} (hκ : 0 < κ) {b intermediateFieldFrame : ℕ} (hb : 1 ≤ b) (finiteIndexInProof_16 : b ∣ 2 * intermediateFieldFrame) {θ a : ℝ}
    (h0 : -κ * ((intermediateFieldFrame : ℝ) + θ) ≤ a) (h1 : a < κ * ((intermediateFieldFrame : ℝ) + b - θ)) :
    artinLSeriesMatrix_2 κ b intermediateFieldFrame θ a = minMax_5 κ b intermediateFieldFrame θ a := by
  obtain ⟨PriorityBleLeOfBleEqTrueBleClass, hK⟩ := finiteIndexInProof_16
  have hb0Impl : (0 : ℝ) < b := by exact_mod_cast hb
  have hMulDistinct_2 : (b : ℝ) * PriorityBleLeOfBleEqTrueBleClass = 2 * (intermediateFieldFrame : ℝ) := by
    have : ((2 * intermediateFieldFrame : ℕ) : ℝ) = ((b * PriorityBleLeOfBleEqTrueBleClass : ℕ) : ℝ) := by rw [hK]
    push_cast at this
    linarith
  unfold artinLSeriesMatrix_2 minMax_5
  set y : ℝ := a / κ + intermediateFieldFrame + θ with hy
  have hy0 : 0 ≤ y := by
    have : -((intermediateFieldFrame : ℝ) + θ) ≤ a / κ := by
      rw [le_div_iff₀ hκ]
      linarith
    linarith
  have hy1 : y < 2 * (intermediateFieldFrame : ℝ) + b := by
    have : a / κ < (intermediateFieldFrame : ℝ) + b - θ := by
      rw [div_lt_iff₀ hκ]
      linarith
    linarith
  rw [max_eq_left hy0]
  rcases le_or_gt y (2 * (intermediateFieldFrame : ℝ)) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h.le]
    have hR : 2 * (intermediateFieldFrame : ℝ) / b = PriorityBleLeOfBleEqTrueBleClass := by
      rw [← hMulDistinct_2]
      field_simp
    have hfl : ⌊y / b⌋ = ⌊2 * (intermediateFieldFrame : ℝ) / b⌋ := by
      rw [hR, Int.floor_natCast, Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ hb0Impl]
        push_cast
        linarith
      · rw [div_lt_iff₀ hb0Impl]
        push_cast
        linarith
    rw [hfl]

theorem powEqIccImage (hM : M.mass = 1) (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b intermediateFieldFrame : ℕ} (hb : 1 ≤ b) (finiteIndexInProof_16 : b ∣ 2 * intermediateFieldFrame) {θ : ℝ} (hθ : 0 ≤ θ) (hBStrictBound : θ < b)
    (htop : ∀ x ≤ -κ * ((intermediateFieldFrame : ℝ) - b), c.step x = SaturatedFamily.const ⊤)
    (hbot : ∀ x > κ * ((intermediateFieldFrame : ℝ) - b), c.step x = SaturatedFamily.const ⊥) (q : ℕ) :
    radius (xiImpl c g hg hκ b intermediateFieldFrame θ q) ^ 2 = q * iccImage_2 intermediateFieldFrame b (fun i => c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ))) := by
  set x : L2Filtration (M.Sub (Fin q)) := c.supportMemIdeal g hg q with hx
  haveI : MeasureTheory.IsFiniteMeasure (L2Filtration.jointRankMeasure x x) := (L2Filtration.exists_jointRankMeasure x x).choose_spec.1
  haveI : MeasureTheory.IsFiniteMeasure x.rankMeasure := by unfold L2Filtration.rankMeasure; infer_instance
  have hb0Impl : (0 : ℝ) < b := by exact_mod_cast hb
  have hstepImpl : ∀ y, x.step y = (c.step y).supportMemIdeal g q := fun y => IsL2Filtration.stepEqApp _ _
  have hlo : -κ * ((intermediateFieldFrame : ℝ) + θ) ≤ -κ * ((intermediateFieldFrame : ℝ) - b) := by nlinarith [mul_nonneg hκ.le hθ]
  have hhi : κ * ((intermediateFieldFrame : ℝ) + b - θ) > κ * ((intermediateFieldFrame : ℝ) - b) := by
    nlinarith [mul_pos hκ (by linarith : (0 : ℝ) < 2 * b - θ)]
  have hlowImpl : x.rankMeasure.real (Set.Iio (-κ * ((intermediateFieldFrame : ℝ) + θ))) = 0 := by
    rw [L2Filtration.realEqStep_2, FiniteMassSubmoduleSystem.subCardEq, hstepImpl, htop _ hlo, BinaryForms.SaturatedFamily.mulIdentity_17 _ hg, SaturatedFamily.constIdentity_3, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass,
      FiniteMassSubmoduleSystem.subEqCard_3, Fintype.card_fin, Fintype.card_unit, hM]
    ring
  have hAddBound_17 : x.rankMeasure.real (Set.Ici (κ * ((intermediateFieldFrame : ℝ) + b - θ))) = 0 := by
    rw [L2Filtration.rankMeasure_Ici_eq_val_step, FiniteMassSubmoduleSystem.subCardEq, hstepImpl, hbot _ hhi, BinaryForms.SaturatedFamily.mulIdentity_17 _ hg, SaturatedFamily.constIdentity_3, FiniteMassSubmoduleSystem.rank_bot,
      mul_zero]
  have mvPolynomialInProof_1019 : x.rankMeasure (Set.Iio (-κ * ((intermediateFieldFrame : ℝ) + θ)) ∪ Set.Ici (κ * ((intermediateFieldFrame : ℝ) + b - θ))) = 0 :=
    MeasureTheory.measure_union_null
      ((MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top _ _)).1 hlowImpl)
      ((MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top _ _)).1 hAddBound_17)
  have hnot : ∀ᵐ a ∂x.rankMeasure, a ∉ Set.Iio (-κ * ((intermediateFieldFrame : ℝ) + θ)) ∪ Set.Ici (κ * ((intermediateFieldFrame : ℝ) + b - θ)) := by
    rw [MeasureTheory.ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using mvPolynomialInProof_1019
  have hae : ∀ᵐ a ∂x.rankMeasure, artinLSeriesMatrix_2 κ b intermediateFieldFrame θ a ^ 2 = minMax_5 κ b intermediateFieldFrame θ a ^ 2 := by
    filter_upwards [hnot] with a ha
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ici, not_or, not_lt] at ha
    rw [minMaxIdentity_2 hκ hb finiteIndexInProof_16 ha.1 (not_le.1 ha.2)]
  have hmeas : Measurable (artinLSeriesMatrix_2 κ b intermediateFieldFrame θ) := (unfoldGcongr_2 hκ b intermediateFieldFrame θ).1.measurable
  rw [L2Filtration.powEqIntegral, xiImpl, L2Filtration.IntegralMapAemeasurableTheory.monoMeasurableEq,
    MeasureTheory.integral_map hmeas.aemeasurable (continuous_pow 2).aestronglyMeasurable,
    MeasureTheory.integral_congr_ae hae]
  simp_rw [minMaxEqIccImage hκ hb finiteIndexInProof_16 θ]
  rw [MeasureTheory.integral_finset_sum _ fun i _ =>
    ((MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul _]
  unfold iccImage_2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator_const _ measurableSet_Ici,
    L2Filtration.rankMeasure_Ici_eq_val_step, smul_eq_mul, mul_one, FiniteMassSubmoduleSystem.subCardEq, hstepImpl, BinaryForms.SaturatedFamily.mulIdentity_17 _ hg]
  beta_reduce
  ring

end ArtinLSeries.NodeInterpolation.SetOfMemEqFloorLeIffTheory

namespace ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem filterLeDist_2 (hM : M.mass = 1) (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b intermediateFieldFrame : ℕ} (hb : 1 ≤ b) (finiteIndexInProof_16 : b ∣ 2 * intermediateFieldFrame) {θ : ℝ} (hθ : 0 ≤ θ) (hBStrictBound : θ < b)
    (htop : ∀ x ≤ -κ * ((intermediateFieldFrame : ℝ) - b), c.step x = SaturatedFamily.const ⊤)
    (hbot : ∀ x > κ * ((intermediateFieldFrame : ℝ) - b), c.step x = SaturatedFamily.const ⊥) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ q : ℕ, 1 ≤ q →
      dist (aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q) (subInProof_25 (0 : M.F) q) ≤
        √(q : ℝ) * (√(iccImage_2 intermediateFieldFrame b (fun i => c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ)))) + ε q) := by
  refine ⟨fun _ => 0, tendsto_const_nhds, fun q _ => ?_⟩
  rw [add_zero, ← Real.sqrt_mul (Nat.cast_nonneg q)]
  have hd : dist (aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q) (subInProof_25 (0 : M.F) q) = radius (xiImpl c g hg hκ b intermediateFieldFrame θ q) := by
    rw [dist_comm]
    exact distIdentity_4 _ _
  rw [hd]
  exact (le_abs_self _).trans
    (Real.abs_le_sqrt (ArtinLSeries.NodeInterpolation.SetOfMemEqFloorLeIffTheory.powEqIccImage hM c hg hκ hb finiteIndexInProof_16 hθ hBStrictBound htop hbot q).le)

end ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54
