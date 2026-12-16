module

public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoiLeMul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MeasurableSetIocIndicatorTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

private theorem iocExp_3 {g : TendstoFinsetSumCondition} {a b : ℕ → ℝ → ℝ≥0} (ht : g.LamCondition a)
    (h1 : ∀ m μ, a m μ ≤ 1) (h1Impl : ∀ m μ, b m μ ≤ 1) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    |(a m μ : ℝ) * b m μ / μ| ≤
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun μ : ℝ => μ⁻¹) μ := by
  by_cases hI : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hI]
    have h0 : (0 : ℝ) ≤ a m μ := (a m μ).2
    have h0Impl : (0 : ℝ) ≤ b m μ := (b m μ).2
    have ha1Impl : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
    have hb1 : (b m μ : ℝ) ≤ 1 := by exact_mod_cast h1Impl m μ
    rw [abs_of_nonneg (by positivity), div_eq_mul_inv]
    have : (a m μ : ℝ) * b m μ ≤ 1 := by nlinarith
    have hinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ.le
    nlinarith
  · rw [Set.indicator_of_notMem hI, g.valueEqZero_76 ht m hI]
    simp

private theorem integrableOnEqMul (g : TendstoFinsetSumCondition) :
    IntegrableOn ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun μ : ℝ => μ⁻¹) (Set.Ioi 0) ∧
      ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun μ : ℝ => μ⁻¹) μ =
        g.K * g.η := by
  set B := g.β * Real.exp (g.K * g.η) with hB
  have hβ := g.hValuePos
  have expInProof_153 : g.β ≤ B := le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.hValuePos_2; positivity))
  have hon : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc g.β B) := by
    have hcont : ContinuousOn (fun μ : ℝ => μ⁻¹) (Set.Icc g.β B) :=
      continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le hβ hx.1)
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  refine ⟨(hon.integrable_indicator measurableSet_Ioc).integrableOn, ?_⟩
  calc ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β B).indicator (fun μ : ℝ => μ⁻¹) μ
      = ∫ μ in Set.Ioc g.β B, μ⁻¹ := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
        congr 1
        rw [Set.inter_eq_left.mpr]
        exact fun x hx => lt_trans hβ hx.1
    _ = Real.log (B / g.β) := by
        rw [← intervalIntegral.integral_of_le expInProof_153, integral_inv_of_pos hβ (lt_of_lt_of_le hβ expInProof_153)]
    _ = g.K * g.η := by
        rw [hB, mul_div_cancel_left₀ _ (ne_of_gt hβ), Real.log_exp]

private theorem integrableOnGtIoi_18 {g : TendstoFinsetSumCondition} {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m))
    (hb : ∀ m, Measurable (b m)) (ht : g.LamCondition a) (h1 : ∀ m μ, a m μ ≤ 1) (h1Impl : ∀ m μ, b m μ ≤ 1)
    (m : ℕ) : IntegrableOn (fun μ : ℝ => (a m μ : ℝ) * b m μ / μ) (Set.Ioi 0) := by
  have hmeas : Measurable fun μ : ℝ => (a m μ : ℝ) * b m μ / μ := by
    have := ha m
    have := hb m
    fun_prop
  refine Integrable.mono' (integrableOnEqMul g).1 hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
  rw [Real.norm_eq_abs]
  exact iocExp_3 ht h1 h1Impl m hμ

private theorem ioiLePow_3 {g : TendstoFinsetSumCondition} {a a' : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m))
    (ha' : ∀ m, Measurable (a' m)) (ht : g.LamCondition a) (ht' : g.LamCondition a') (h1 : ∀ m μ, a m μ ≤ 1)
    (h1Impl : ∀ m μ, a' m μ ≤ 1) {δ : ℝ} (hδ : ∀ m μ, |(a m μ : ℝ) - a' m μ| ≤ δ) (m : ℕ) :
    (∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ) + (∫ μ in Set.Ioi (0 : ℝ), (a' m μ : ℝ) * a' m μ / μ) -
        2 * ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a' m μ / μ ≤ g.K * g.η * δ ^ 2 := by
  set u := (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun μ : ℝ => μ⁻¹ with hu
  have i1Impl := integrableOnGtIoi_18 ha ha ht h1 h1 m
  have i2Impl := integrableOnGtIoi_18 ha' ha' ht' h1Impl h1Impl m
  have i3Impl := integrableOnGtIoi_18 ha ha' ht h1 h1Impl m
  obtain ⟨valuationEqOne_8, hUEqTwo⟩ := integrableOnEqMul g
  have oneBound_20 : IntegrableOn (fun μ : ℝ => (a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ) (Set.Ioi 0) :=
    i1Impl.add i2Impl
  rw [← integral_add i1Impl i2Impl, ← integral_const_mul, ← integral_sub oneBound_20 (i3Impl.const_mul 2)]
  have hbound : ∀ μ ∈ Set.Ioi (0 : ℝ),
      (a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ - 2 * ((a m μ : ℝ) * a' m μ / μ) ≤ δ ^ 2 * u μ := by
    intro μ hμ
    have hμ0 : (0 : ℝ) < μ := hμ
    have heq : (a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ - 2 * ((a m μ : ℝ) * a' m μ / μ) =
        ((a m μ : ℝ) - a' m μ) ^ 2 / μ := by
      field_simp
      ring
    rw [heq]
    by_cases hI : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
    · rw [hu, Set.indicator_of_mem hI, ← div_eq_mul_inv]
      have hd := hδ m μ
      have hsq : ((a m μ : ℝ) - a' m μ) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hd 2
      exact div_le_div_of_nonneg_right hsq hμ0.le
    · rw [hu, Set.indicator_of_notMem hI, g.valueEqZero_76 ht m hI,
        g.valueEqZero_76 ht' m hI]
      simp
  calc ∫ μ in Set.Ioi (0 : ℝ),
        ((a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ - 2 * ((a m μ : ℝ) * a' m μ / μ))
      ≤ ∫ μ in Set.Ioi (0 : ℝ), δ ^ 2 * u μ :=
        setIntegral_mono_on (oneBound_20.sub (i3Impl.const_mul 2)) (valuationEqOne_8.const_mul _) measurableSet_Ioi hbound
    _ = g.K * g.η * δ ^ 2 := by
        rw [integral_const_mul, hUEqTwo]
        ring

theorem rangeIoiLePow_2 {g : TendstoFinsetSumCondition} {n : ℕ} {a a' : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m))
    (ha' : ∀ m, Measurable (a' m)) (ht : g.LamCondition a) (ht' : g.LamCondition a') (h1 : ∀ m μ, a m μ ≤ 1)
    (h1Impl : ∀ m μ, a' m μ ≤ 1) {δ : ℝ} (hδ : ∀ m μ, |(a m μ : ℝ) - a' m μ| ≤ δ) :
    rangeIoi n a a + rangeIoi n a' a' - 2 * rangeIoi n a a' ≤ n * g.K * g.η * δ ^ 2 := by
  unfold rangeIoi
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  calc ∑ m ∈ Finset.range n, ((∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ) +
          (∫ μ in Set.Ioi (0 : ℝ), (a' m μ : ℝ) * a' m μ / μ) -
          2 * ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a' m μ / μ)
      ≤ ∑ _m ∈ Finset.range n, (g.K * g.η * δ ^ 2 : ℝ) :=
        Finset.sum_le_sum fun m _ => ioiLePow_3 ha ha' ht ht' h1 h1Impl hδ m
    _ = n * g.K * g.η * δ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

theorem distLeRangeIoi_2 (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q a)
    (J' : w.AtTopMeasureCondition sc q a') {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) :
    dist (J.Y X) (J'.Y X) ^ 2 ≤
      rangeIoi sc.n a a + rangeIoi sc.n a' a' - 2 * rangeIoi sc.n a a' + 400 * sc.e * sc.T := by
  rw [RadialMetricAction.integrableOnEqIoi]
  have h1 := abs_le.1 (J.rangeIoiLeMul w hX)
  have h2 := abs_le.1 (J'.rangeIoiLeMul w hX)
  have h3 := abs_le.1 (J.matrixLeDist_2 w J' hX)
  have he := sc.valuePos
  have hT := sc.tEqLeSelfPowLe
  nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end ArtinLSeries.MeasurableSetIocIndicatorTheory

end
