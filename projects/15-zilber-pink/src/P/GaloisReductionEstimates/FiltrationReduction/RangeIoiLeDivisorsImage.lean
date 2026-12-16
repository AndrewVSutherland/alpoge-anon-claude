module
public import P.GaloisReductionEstimates.FiltrationReduction.ErrToF
public import P.GaloisReductionEstimates.FiltrationReduction.OnePointLeMax
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoiLeMul

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.InrApplyIntegrableOnIocTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace InrApplyIntegrableOnIocTheory_2

theorem integrableOnGtDivisorsImage {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
    {N : ℕ} [NeZero N] {AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl)
    (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (divisorsImage.b i m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ : 0 < g.β := g.hValuePos
  set C : ℝ := (divisorsImage.matrixInProof_19.toNNReal : ℝ) with hC
  have hC0Impl : 0 ≤ C := NNReal.coe_nonneg _
  have hg : Integrable ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ : ℝ => C / g.β)) :=
    (continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hmeas : Measurable fun μ : ℝ => (divisorsImage.b i m μ : ℝ) / μ :=
    ((measurable_const.mul ((divisorsImage.of_applyInProof i).1 m)).coe_nnreal_real).div measurable_id
  refine (hg.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun μ => ?_)).integrableOn
  have hUseIdentity : (divisorsImage.b i m μ : ℝ) = C * divisorsImage.a i m μ := by simp [NeZeroAlgebraicNumbersNoneData.b, hC]
  by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_div]
    have hμ0 : 0 < μ := lt_trans hβ hμ.1
    rw [abs_of_pos hμ0, abs_of_nonneg (NNReal.coe_nonneg _), div_le_div_iff₀ hμ0 hβ, hUseIdentity]
    have ha1Impl : (divisorsImage.a i m μ : ℝ) ≤ 1 := by exact_mod_cast divisorsImage.le_one i m μ
    have ha0 : (0 : ℝ) ≤ divisorsImage.a i m μ := NNReal.coe_nonneg _
    have h1 : (divisorsImage.a i m μ : ℝ) * g.β ≤ 1 * μ := mul_le_mul ha1Impl hμ.1.le hβ.le zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left h1 hC0Impl]
  · have h0 : divisorsImage.a i m μ = 0 := g.valueEqZero_76 (divisorsImage.lamCondition i) m hμ
    rw [hUseIdentity, h0, NNReal.coe_zero, mul_zero, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => div_nonneg hC0Impl hβ.le) _

end InrApplyIntegrableOnIocTheory_2

theorem rangeIoiLeDivisorsImage {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
    {N : ℕ} [NeZero N] {AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl)
    (isCoprimeAlgebraMap_2 : 0 < divisorsImage.matrixInProof_19) {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) (hIcoInclusion : divisorsImage.AddMonoidAlgebraCondition lo hi) :
    hi * rangeIoi_3 sc.n divisorsImage.b ≤
      divisorsImage.singleIdentityLeD hi ((Finset.univ.erase divisorsImage.j).map Function.Embedding.inr) - divisorsImage.D₁ +
        hi / lo * divisorsImage.singleIdentityLeD lo (Finset.univ.map Function.Embedding.inl) := by
  classical
  have finiteIndexInProof_16 : ∀ i m μ, (divisorsImage.b i m μ : ℝ) = (divisorsImage.matrixInProof_19.toNNReal : ℝ) * divisorsImage.a i m μ := fun i m μ => by
    simp [NeZeroAlgebraicNumbersNoneData.b]
  have hd : ∀ m μ, ((divisorsImage.b (none, divisorsImage.τ) m μ : ℝ) - divisorsImage.b (some (.inr divisorsImage.j), divisorsImage.τ) m μ) ≠ 0 →
      lo ≤ μ ∧ μ ≤ hi := by
    intro m μ h
    refine hIcoInclusion m μ fun h' => h ?_
    rw [finiteIndexInProof_16, finiteIndexInProof_16, ← mul_sub, h', mul_zero]
  have hint := fun i m => InrApplyIntegrableOnIocTheory_2.integrableOnGtDivisorsImage divisorsImage i m
  have hSumMemRange_10 : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((divisorsImage.b (none, divisorsImage.τ) m μ : ℝ) - divisorsImage.b (some (.inr divisorsImage.j), divisorsImage.τ) m μ) * min hi μ / μ) = divisorsImage.D₁ := by
    unfold NeZeroAlgebraicNumbersNoneData.D₁ rangeIoi_7
    refine Finset.sum_congr rfl fun m _ => ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    have hμ0 : (0 : ℝ) < μ := hμ
    by_cases h : ((divisorsImage.b (none, divisorsImage.τ) m μ : ℝ) - divisorsImage.b (some (.inr divisorsImage.j), divisorsImage.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div]
    · rw [min_eq_right (hd m μ h).2, mul_div_assoc, div_self hμ0.ne', mul_one]
  have hSumMemRange_9 : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((divisorsImage.b (none, divisorsImage.τ) m μ : ℝ) - divisorsImage.b (some (.inr divisorsImage.j), divisorsImage.τ) m μ) * min lo μ / μ) =
      lo * (rangeIoi_2 sc.n (divisorsImage.b (none, divisorsImage.τ)) - rangeIoi_2 sc.n (divisorsImage.b (some (.inr divisorsImage.j), divisorsImage.τ))) := by
    unfold rangeIoi_2
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_sub (hint _ m) (hint _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    rw [← sub_div]
    by_cases h : ((divisorsImage.b (none, divisorsImage.τ) m μ : ℝ) - divisorsImage.b (some (.inr divisorsImage.j), divisorsImage.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div, mul_zero]
    · rw [min_eq_left (hd m μ h).1]
      ring
  have hDivisorsImageIdentity_8 : divisorsImage.singleIdentityLeD hi ((Finset.univ.erase divisorsImage.j).map Function.Embedding.inr) - divisorsImage.D₁ =
      hi * ∑ τ', rangeIoi_2 sc.n (divisorsImage.b (some (.inr divisorsImage.j), τ')) +
        hi * ∑ b' ∈ Finset.univ.erase divisorsImage.j, ∑ τ', rangeIoi_2 sc.n (divisorsImage.b (some (.inr b'), τ')) := by
    unfold NeZeroAlgebraicNumbersNoneData.singleIdentityLeD
    rw [hSumMemRange_10, Finset.sum_map]
    simp only [Function.Embedding.inr_apply]
    ring
  have hq : hi / lo * lo = hi := div_mul_cancel₀ hi hlo.ne'
  have hDivisorsImageIdentity_7 : hi / lo * divisorsImage.singleIdentityLeD lo (Finset.univ.map Function.Embedding.inl) =
      hi * ∑ τ', rangeIoi_2 sc.n (divisorsImage.b (some (.inr divisorsImage.j), τ')) +
        hi * (rangeIoi_2 sc.n (divisorsImage.b (none, divisorsImage.τ)) - rangeIoi_2 sc.n (divisorsImage.b (some (.inr divisorsImage.j), divisorsImage.τ))) +
        hi * ∑ a', ∑ τ', rangeIoi_2 sc.n (divisorsImage.b (some (.inl a'), τ')) := by
    unfold NeZeroAlgebraicNumbersNoneData.singleIdentityLeD
    rw [hSumMemRange_9, Finset.sum_map]
    simp only [Function.Embedding.inl_apply]
    linear_combination (∑ τ', rangeIoi_2 sc.n (divisorsImage.b (some (.inr divisorsImage.j), τ')) +
        (rangeIoi_2 sc.n (divisorsImage.b (none, divisorsImage.τ)) - rangeIoi_2 sc.n (divisorsImage.b (some (.inr divisorsImage.j), divisorsImage.τ))) +
        ∑ a', ∑ τ', rangeIoi_2 sc.n (divisorsImage.b (some (.inl a'), τ'))) * hq
  have hsplit : ∑ b', ∑ τ', rangeIoi_2 sc.n (divisorsImage.b (some (.inr b'), τ')) =
      ∑ τ', rangeIoi_2 sc.n (divisorsImage.b (some (.inr divisorsImage.j), τ')) +
        ∑ b' ∈ Finset.univ.erase divisorsImage.j, ∑ τ', rangeIoi_2 sc.n (divisorsImage.b (some (.inr b'), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun b' => ∑ τ', rangeIoi_2 sc.n (divisorsImage.b (some (.inr b'), τ')))
      (Finset.mem_univ divisorsImage.j)).symm
  have hENNRealGt : rangeIoi_3 sc.n divisorsImage.b =
      ∑ τ', rangeIoi_2 sc.n (divisorsImage.b (none, τ')) + ∑ a', ∑ τ', rangeIoi_2 sc.n (divisorsImage.b (some (.inl a'), τ')) +
        (∑ τ', rangeIoi_2 sc.n (divisorsImage.b (some (.inr divisorsImage.j), τ')) +
          ∑ b' ∈ Finset.univ.erase divisorsImage.j, ∑ τ', rangeIoi_2 sc.n (divisorsImage.b (some (.inr b'), τ'))) := by
    unfold rangeIoi_3
    simp only [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
    linarith [hsplit]
  have hInrIdentity_6 : ∑ τ', rangeIoi_2 sc.n (divisorsImage.b (none, τ')) = rangeIoi_2 sc.n (divisorsImage.b (none, divisorsImage.τ)) +
      ∑ τ' ∈ Finset.univ.erase divisorsImage.τ, rangeIoi_2 sc.n (divisorsImage.b (some (.inr divisorsImage.j), τ')) := by
    rw [← Finset.add_sum_erase Finset.univ (fun τ' => rangeIoi_2 sc.n (divisorsImage.b (none, τ')))
      (Finset.mem_univ divisorsImage.τ)]
    congr 1
    refine Finset.sum_congr rfl fun τ' hτ' => ?_
    have h := divisorsImage.eq τ' (Finset.ne_of_mem_erase hτ')
    have hb : divisorsImage.b (none, τ') = divisorsImage.b (some (.inr divisorsImage.j), τ') := by
      funext m μ
      show divisorsImage.matrixInProof_19.toNNReal * divisorsImage.a (none, τ') m μ = divisorsImage.matrixInProof_19.toNNReal * divisorsImage.a (some (.inr divisorsImage.j), τ') m μ
      rw [h]
    exact congrArg (rangeIoi_2 sc.n) hb
  have hDivisorsImageIdentity_5 : ∑ τ', rangeIoi_2 sc.n (divisorsImage.b (some (.inr divisorsImage.j), τ')) =
      rangeIoi_2 sc.n (divisorsImage.b (some (.inr divisorsImage.j), divisorsImage.τ)) +
        ∑ τ' ∈ Finset.univ.erase divisorsImage.τ, rangeIoi_2 sc.n (divisorsImage.b (some (.inr divisorsImage.j), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun τ' => rangeIoi_2 sc.n (divisorsImage.b (some (.inr divisorsImage.j), τ')))
      (Finset.mem_univ divisorsImage.τ)).symm
  refine le_of_eq ?_
  linear_combination hi * hENNRealGt - hDivisorsImageIdentity_8 - hDivisorsImageIdentity_7 + hi * hInrIdentity_6 - hi * hDivisorsImageIdentity_5

end ZeroFreeHalfPlane.Field.QuantitativeImpl.InrApplyIntegrableOnIocTheory
