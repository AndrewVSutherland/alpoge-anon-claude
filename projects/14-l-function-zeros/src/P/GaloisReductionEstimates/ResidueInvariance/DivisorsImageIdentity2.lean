module
public import P.GaloisReductionEstimates.ResidueInvariance.CurToExt
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoiLeMul

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.ResidueInvariance.HfMeasHuIntTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field ZeroFreeHalfPlane ZeroFreeHalfPlane.Field.QuantitativeImpl ArtinLSeries.ResidueInvariance

theorem integrableOnGtIoi_5 {g : TendstoFinsetSumCondition} {a : ℕ → ℝ → ℝ≥0} (ht : g.LamCondition a)
    (h1 : ∀ m μ, a m μ ≤ 1) (hm : ∀ m, Measurable (a m)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (a m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ := g.hValuePos
  set u : ℝ → ℝ := (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun μ => μ⁻¹ with hu
  have hu_int : IntegrableOn u (Set.Ioi 0) := by
    have : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))) := by
      have hcont : ContinuousOn (fun μ : ℝ => μ⁻¹) (Set.Icc g.β (g.β * Real.exp (g.K * g.η))) :=
        continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le hβ hx.1)
      exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (this.integrable_indicator measurableSet_Ioc).integrableOn
  have hf_meas : Measurable fun μ : ℝ => (a m μ : ℝ) / μ := by
    have := hm m
    fun_prop
  refine Integrable.mono' hu_int hf_meas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
  have hμ0 : (0 : ℝ) < μ := hμ
  have h0 : (0 : ℝ) ≤ a m μ := (a m μ).2
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 hμ0.le)]
  by_cases hI : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [hu, Set.indicator_of_mem hI]
    have h1Impl : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
    rw [div_eq_mul_inv]
    have hinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ0.le
    nlinarith
  · rw [hu, Set.indicator_of_notMem hI, g.valueEqZero_76 ht m hI]
    simp

theorem rangeIoiIdentity_3 (n : ℕ) {A : ℝ} (hA : 0 ≤ A) (a : ℕ → ℝ → ℝ≥0) :
    rangeIoi_2 n (fun m μ => A.toNNReal * a m μ) = A * rangeIoi_2 n a := by
  unfold rangeIoi_2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hA, mul_div_assoc]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C]
  {cp : ExtSpecSubgroupEquivToExtData w.toExt} {p : valuationSubringInProof L}
  {S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p} (D : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S)

theorem divisorsImageIdentity (t : ℝ) (ht0Impl : 0 ≤ t) (ht : t ≤ D.lo) : D.divisorsImage.singleIdentityLeD t ∅ = t * D.divisorsImage.matrixInProof_19 * D.rangeIoiDivisorsImage := by
  have isCoprimeAlgebraMap_2 : 0 ≤ D.divisorsImage.matrixInProof_19 := le_trans g.hValuePos.le D.divisorsImage.hMatrixBound_3
  have hint : ∀ i m, IntegrableOn (fun μ : ℝ => (D.divisorsImage.a i m μ : ℝ) / μ) (Set.Ioi 0) := fun i m =>
    integrableOnGtIoi_5 (D.divisorsImage.lamCondition i) (D.divisorsImage.le_one i) (D.divisorsImage.of_applyInProof i).1 m
  have hCutEqMin : ∀ m, (∫ μ in Set.Ioi (0 : ℝ),
      ((D.divisorsImage.b (none, D.divisorsImage.τ) m μ : ℝ) - D.divisorsImage.b (some (.inr D.divisorsImage.j), D.divisorsImage.τ) m μ) * min t μ / μ) =
      t * D.divisorsImage.matrixInProof_19 * ((∫ μ in Set.Ioi (0 : ℝ), (D.divisorsImage.a (none, D.divisorsImage.τ) m μ : ℝ) / μ) -
        ∫ μ in Set.Ioi (0 : ℝ), (D.divisorsImage.a (some (.inr D.divisorsImage.j), D.divisorsImage.τ) m μ : ℝ) / μ) := by
    intro m
    rw [← integral_sub (hint _ m) (hint _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    simp only [NeZeroAlgebraicNumbersNoneData.b, NNReal.coe_mul, Real.coe_toNNReal _ isCoprimeAlgebraMap_2]
    by_cases hd : (D.divisorsImage.a (none, D.divisorsImage.τ) m μ : ℝ) - D.divisorsImage.a (some (.inr D.divisorsImage.j), D.divisorsImage.τ) m μ = 0
    · rw [sub_eq_zero.mp hd]
      ring
    · rw [min_eq_left (le_trans ht (D.subInProof m μ hd).1)]
      ring
  have hsum : (∑ m ∈ Finset.range sc.n, ∫ μ in Set.Ioi (0 : ℝ),
      ((D.divisorsImage.b (none, D.divisorsImage.τ) m μ : ℝ) - D.divisorsImage.b (some (.inr D.divisorsImage.j), D.divisorsImage.τ) m μ) * min t μ / μ) =
      t * D.divisorsImage.matrixInProof_19 * (rangeIoi_2 sc.n (D.divisorsImage.a (none, D.divisorsImage.τ)) -
        rangeIoi_2 sc.n (D.divisorsImage.a (some (.inr D.divisorsImage.j), D.divisorsImage.τ))) := by
    rw [Finset.sum_congr rfl fun m _ => hCutEqMin m, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rfl
  have hdiff : ∑ τ', (rangeIoi_2 sc.n (D.divisorsImage.a (some (.inr D.divisorsImage.j), τ')) - rangeIoi_2 sc.n (D.divisorsImage.a (none, τ'))) =
      rangeIoi_2 sc.n (D.divisorsImage.a (some (.inr D.divisorsImage.j), D.divisorsImage.τ)) - rangeIoi_2 sc.n (D.divisorsImage.a (none, D.divisorsImage.τ)) :=
    Finset.sum_eq_single D.divisorsImage.τ (fun τ' _ h => by simp [D.divisorsImage.eq τ' h])
      (fun h => absurd (Finset.mem_univ _) h)
  rw [Finset.sum_sub_distrib] at hdiff
  have hENNRealGt : ∀ i, rangeIoi_2 sc.n (D.divisorsImage.b i) = D.divisorsImage.matrixInProof_19 * rangeIoi_2 sc.n (D.divisorsImage.a i) := fun i =>
    rangeIoiIdentity_3 sc.n isCoprimeAlgebraMap_2 (D.divisorsImage.a i)
  unfold NeZeroAlgebraicNumbersNoneData.singleIdentityLeD NeZeroAlgebraicNumbersCurData.rangeIoiDivisorsImage
  rw [hsum, Finset.sum_empty, mul_zero, add_zero]
  simp only [hENNRealGt]
  rw [← Finset.mul_sum]
  linear_combination t * D.divisorsImage.matrixInProof_19 * hdiff

end ArtinLSeries.ResidueInvariance.HfMeasHuIntTheory
