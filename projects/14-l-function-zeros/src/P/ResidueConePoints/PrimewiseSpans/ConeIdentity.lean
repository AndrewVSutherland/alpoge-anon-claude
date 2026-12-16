module

public import P.ResidueConePoints.PrimewiseSpans.OnePointZMod

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

open scoped NNReal BigOperators
open MeasureTheory

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.ToNNRealLeToNNRealConeTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem icoMembership_2 : ∀ᵐ μ ∂(logMeasure p), μ ∈ Set.Ico (1 : ℝ) p := by
  unfold logMeasure
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ico)

private theorem integrableGtProd_2 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hfB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ ≤ B) (hgB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, g μ ≤ B) :
    Integrable (fun μ => (ZeroFreeHalfPlane.aevalEqRange p f μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p g μ : ℝ)) (logMeasure p) := by
  obtain ⟨FInProof, hBf⟩ := hfB
  obtain ⟨KerIsOfFinAddOrderRangeKerData, hBg⟩ := hgB
  have memSupportIffCoeffSum : Measurable (ZeroFreeHalfPlane.aevalEqRange p f) := hf.indicator ZeroFreeHalfPlane.Cone.measurableSetInProof
  have lamBinEntropy : Measurable (ZeroFreeHalfPlane.aevalEqRange p g) := hg.indicator ZeroFreeHalfPlane.Cone.measurableSetInProof
  refine Integrable.of_bound (memSupportIffCoeffSum.coe_nnreal_real.mul lamBinEntropy.coe_nnreal_real).aestronglyMeasurable
    ((FInProof : ℝ) * KerIsOfFinAddOrderRangeKerData) ?_
  filter_upwards [icoMembership_2 (p := p)] with μ hμ
  have h1 : ZeroFreeHalfPlane.aevalEqRange p f μ ≤ FInProof := by
    unfold ZeroFreeHalfPlane.aevalEqRange
    exact (Set.indicator_le_self _ _ μ).trans (hBf μ hμ)
  have h2 : ZeroFreeHalfPlane.aevalEqRange p g μ ≤ KerIsOfFinAddOrderRangeKerData := by
    unfold ZeroFreeHalfPlane.aevalEqRange
    exact (Set.indicator_le_self _ _ μ).trans (hBg μ hμ)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' h1 h2

private theorem rangeEqSum_2 (r : ℕ) : ∑ i : Fin (r + 1), ProjectiveLineCones.matrixZMod r i = 0 := by
  have h2 : (∑ i : Fin (r + 1), ((i : ℕ) : ℝ)) * 2 = ((r : ℝ) + 1) * r := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)]
    have h := Finset.sum_range_id_mul_two (r + 1)
    rw [Nat.add_sub_cancel] at h
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h'
    linarith
  simp only [ProjectiveLineCones.matrixZMod, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

theorem coneIdentity_60 {n r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0}
    (hb : ZeroFreeHalfPlane.MeasurableCondition n b) (hc : ZeroFreeHalfPlane.MeasurableCondition n c) (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ windowRange p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) :
    3 * coneInProof_3 p n (a • artinLSeries_2 r b c) ((3 * a) • matrixZModToNNReal r a b c) - matrixZModRange p n ((3 * a) • matrixZModToNNReal r a b c) =
      coneInProof_3 p n ((3 * a) • matrixZModToNNReal r a b c) ((3 * a) • matrixZModToNNReal r a b c) := by
  set K := a • artinLSeries_2 r b c with hK
  set onePoint_31 := (3 * a) • matrixZModToNNReal r a b c with depInProof_136
  obtain ⟨hbmImpl, ⟨BbImpl, hBBound_6⟩, -, -⟩ := hb
  obtain ⟨hcmImpl, ⟨Bc, hBc⟩, -, -⟩ := hc
  set t : Fin (r + 1) → ℝ → ℝ≥0 := fun i μ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * ProjectiveLineCones.matrixZMod r i).toNNReal with ht
  have hAddIdentity_381 : ∀ i j μ, K i j μ = a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ) := fun _ _ _ => rfl
  have hAddIdentity_269 : ∀ i j μ, onePoint_31 i j μ = 3 * a * (c j μ + t i μ * b j μ) := fun _ _ _ => rfl
  have tm : ∀ i, Continuous (t i) := fun i => by simp only [ht]; fun_prop
  have tB : ∀ i, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, t i μ ≤ B := fun i => by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := (p : ℝ))).bddAbove_image (tm i).continuousOn
    exact ⟨B, fun μ hμ => hB ⟨μ, Set.Ico_subset_Icc_self hμ, rfl⟩⟩
  have submoduleMatrix_50 : ∀ i j, Measurable (K i j) := fun i j => by
    have e : K i j = fun μ => a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ) := funext (hAddIdentity_381 i j)
    rw [e]
    exact measurable_const.mul ((measurable_const.mul (hbmImpl j)).add (hcmImpl j))
  have existsSingle_2 : ∀ i j, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, K i j μ ≤ B := fun i j =>
    ⟨a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * BbImpl + Bc), fun μ _ => by
      rw [hAddIdentity_381]
      gcongr
      · exact hBBound_6 j μ
      · exact hBc j μ⟩
  have hMeasurableIdentity_12 : ∀ i j, Measurable (onePoint_31 i j) := fun i j => by
    have e : onePoint_31 i j = fun μ => 3 * a * (c j μ + t i μ * b j μ) := funext (hAddIdentity_269 i j)
    rw [e]
    exact measurable_const.mul ((hcmImpl j).add ((tm i).measurable.mul (hbmImpl j)))
  have hIcoIdentity_7 : ∀ i j, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, onePoint_31 i j μ ≤ B := fun i j => by
    obtain ⟨BtImpl, hBt⟩ := tB i
    exact ⟨3 * a * (Bc + BtImpl * BbImpl), fun μ hμ => by
      rw [hAddIdentity_269]
      gcongr
      · exact hBc j μ
      · exact hBt μ hμ
      · exact hBBound_6 j μ⟩
  have weightInProof : Measurable fun μ : ℝ => μ.toNNReal := measurable_real_toNNReal
  have hToOverEqSpecIdentity_2 : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, (fun μ : ℝ => μ.toNNReal) μ ≤ B :=
    ⟨(p : ℝ).toNNReal, fun μ hμ => Real.toNNReal_le_toNNReal hμ.2.le⟩
  have hIntegrableIdentity_12 : ∀ i j, Integrable (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (K i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (onePoint_31 i j) μ : ℝ)) (logMeasure p) :=
    fun i j => integrableGtProd_2 (submoduleMatrix_50 i j) (hMeasurableIdentity_12 i j) (existsSingle_2 i j) (hIcoIdentity_7 i j)
  have hIntegrableGt_4 : ∀ i j, Integrable (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (onePoint_31 i j) μ : ℝ) *
      (ZeroFreeHalfPlane.aevalEqRange p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (logMeasure p) :=
    fun i j => integrableGtProd_2 (hMeasurableIdentity_12 i j) weightInProof (hIcoIdentity_7 i j) hToOverEqSpecIdentity_2
  have hIntegrableIdentity_16 : ∀ i j, Integrable (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (onePoint_31 i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (onePoint_31 i j) μ : ℝ)) (logMeasure p) :=
    fun i j => integrableGtProd_2 (hMeasurableIdentity_12 i j) (hMeasurableIdentity_12 i j) (hIcoIdentity_7 i j) (hIcoIdentity_7 i j)
  have hptImpl : ∀ j μ, ∑ i : Fin (r + 1), (3 * ((ZeroFreeHalfPlane.aevalEqRange p (K i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (onePoint_31 i j) μ : ℝ)) -
      2 * (ProjectiveLineCones.matrixZMod r i * ((ZeroFreeHalfPlane.aevalEqRange p (onePoint_31 i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) =
      ∑ i : Fin (r + 1), (ZeroFreeHalfPlane.aevalEqRange p (onePoint_31 i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (onePoint_31 i j) μ : ℝ) := by
    intro j μ
    by_cases hm : μ ∈ windowRange p
    swap
    · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hm]
    simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hm]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    rcases hb01 j μ with h0 | h1
    · rw [Finset.sum_congr rfl (g := fun i => (-(6 * (a : ℝ) * (c j μ : ℝ) * ((μ.toNNReal : ℝ≥0) : ℝ))) * ProjectiveLineCones.matrixZMod r i)
        (fun i _ => by
          simp only [hAddIdentity_381, hAddIdentity_269, h0, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat,
            NNReal.coe_zero]
          ring), ← Finset.mul_sum, rangeEqSum_2, mul_zero]
    · obtain ⟨-, hABound_4, arithmeticEffectiveForm_60⟩ := hbs j μ (by rw [h1]; exact one_ne_zero)
      have ha' : (0 : ℝ) < a := NNReal.coe_pos.2 ha
      have hμ0 : 0 ≤ μ := ha'.le.trans hABound_4
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
      have hic : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast hi
      have hi0Impl : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      have algebraMapInProof_148 : -((r : ℝ) / 2) ≤ ProjectiveLineCones.matrixZMod r i := by simp only [ProjectiveLineCones.matrixZMod]; linarith
      have hk0Impl : 0 ≤ 1 - 2 * μ / (3 * a) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have hk1Impl : 1 - 2 * μ / (3 * a) ≤ 1 := by
        have : 0 ≤ 2 * μ / (3 * a) := by positivity
        linarith
      have hnn : 0 ≤ (r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * ProjectiveLineCones.matrixZMod r i := by
        nlinarith [mul_nonneg hk0Impl (show 0 ≤ ProjectiveLineCones.matrixZMod r i + (r : ℝ) / 2 by linarith),
          mul_nonneg (sub_nonneg.2 hk1Impl) (show (0 : ℝ) ≤ r by positivity)]
      have hk : 3 * (a : ℝ) * (1 - 2 * μ / (3 * a)) = 3 * a - 2 * μ := by
        field_simp
      simp only [hAddIdentity_381, hAddIdentity_269, ht, h1, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat,
        NNReal.coe_one, Real.coe_toNNReal _ hnn, Real.coe_toNNReal _ hμ0, Nat.cast_sub hi]
      simp only [ProjectiveLineCones.matrixZMod] at hk ⊢
      linear_combination (-(3 * (a : ℝ) * ((c j μ : ℝ) + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) *
        ((r : ℝ) / 2 - ((i : ℕ) : ℝ))) * 1)) * ((r : ℝ) / 2 - ((i : ℕ) : ℝ))) * hk
  have hL : 3 * coneInProof_3 p n K onePoint_31 - matrixZModRange p n onePoint_31 = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (3 * ((ZeroFreeHalfPlane.aevalEqRange p (K i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (onePoint_31 i j) μ : ℝ)) -
      2 * (ProjectiveLineCones.matrixZMod r i * ((ZeroFreeHalfPlane.aevalEqRange p (onePoint_31 i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂logMeasure p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1),
        (3 * ((ZeroFreeHalfPlane.aevalEqRange p (K i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (onePoint_31 i j) μ : ℝ)) -
        2 * (ProjectiveLineCones.matrixZMod r i * ((ZeroFreeHalfPlane.aevalEqRange p (onePoint_31 i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂logMeasure p =
        ∑ i : Fin (r + 1), (3 * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (K i j)) (ZeroFreeHalfPlane.aevalEqRange p (onePoint_31 i j)) -
          2 * (ProjectiveLineCones.matrixZMod r i * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (onePoint_31 i j)) (ZeroFreeHalfPlane.aevalEqRange p fun μ : ℝ => μ.toNNReal))) := fun j => by
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_sub ((hIntegrableIdentity_12 i j).const_mul 3) (((hIntegrableGt_4 i j).const_mul (ProjectiveLineCones.matrixZMod r i)).const_mul 2),
          integral_const_mul, integral_const_mul, integral_const_mul]
        rfl
      · intro i _
        exact ((hIntegrableIdentity_12 i j).const_mul 3).sub (((hIntegrableGt_4 i j).const_mul (ProjectiveLineCones.matrixZMod r i)).const_mul 2)
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    unfold coneInProof_3 matrixZModRange ZeroFreeHalfPlane.Cone.cardEqT
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  have hR : coneInProof_3 p n onePoint_31 onePoint_31 = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (ZeroFreeHalfPlane.aevalEqRange p (onePoint_31 i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (onePoint_31 i j) μ : ℝ) ∂logMeasure p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1), (ZeroFreeHalfPlane.aevalEqRange p (onePoint_31 i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (onePoint_31 i j) μ : ℝ) ∂logMeasure p =
        ∑ i : Fin (r + 1), weightInner p (ZeroFreeHalfPlane.aevalEqRange p (onePoint_31 i j)) (ZeroFreeHalfPlane.aevalEqRange p (onePoint_31 i j)) := fun j => by
      rw [integral_finsetSum]
      · rfl
      · intro i _
        exact hIntegrableIdentity_16 i j
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun μ => hptImpl j μ)

end ArtinLSeries.GaloisConjugateShifts.ToNNRealLeToNNRealConeTheory
