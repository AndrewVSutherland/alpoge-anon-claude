module
public import P.GaloisReductionEstimates.FiltrationReduction.CurRes2
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoiLeMul

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CurToNNRealTheory.IntegrableOnIocInlApplyTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CurToNNRealTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {p : valuationSubringInProof L}
  (D : DataImpl w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C p)

theorem integrableOnGtDivisorsImage (i : Option (σ₀ ⊕ Unit) × (L ≃ₐ[ℚ] L)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (D.divisorsImage.b i m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ : 0 < g.β := g.hValuePos
  set K : ℝ := (D.divisorsImage.matrixInProof_19.toNNReal : ℝ) with hK
  have hK0 : 0 ≤ K := NNReal.coe_nonneg _
  have hg : Integrable ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ : ℝ => K / g.β)) :=
    (continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hmeas : Measurable fun μ : ℝ => (D.divisorsImage.b i m μ : ℝ) / μ :=
    ((measurable_const.mul ((D.divisorsImage.of_applyInProof i).1 m)).coe_nnreal_real).div measurable_id
  refine (hg.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun μ => ?_)).integrableOn
  have hUseIdentity : (D.divisorsImage.b i m μ : ℝ) = K * D.divisorsImage.a i m μ := by simp [NeZeroAlgebraicNumbersNoneData.b, hK]
  by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_div]
    have hμ0 : 0 < μ := lt_trans hβ hμ.1
    rw [abs_of_pos hμ0, abs_of_nonneg (NNReal.coe_nonneg _), div_le_div_iff₀ hμ0 hβ, hUseIdentity]
    have ha1Impl : (D.divisorsImage.a i m μ : ℝ) ≤ 1 := by exact_mod_cast D.divisorsImage.le_one i m μ
    have ha0 : (0 : ℝ) ≤ D.divisorsImage.a i m μ := NNReal.coe_nonneg _
    have h1 : (D.divisorsImage.a i m μ : ℝ) * g.β ≤ 1 * μ := mul_le_mul ha1Impl hμ.1.le hβ.le zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left h1 hK0]
  · have h0 : D.divisorsImage.a i m μ = 0 := g.valueEqZero_76 (D.divisorsImage.lamCondition i) m hμ
    rw [hUseIdentity, h0, NNReal.coe_zero, mul_zero, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => div_nonneg hK0 hβ.le) _

theorem divisorsImageIdentity_5 (i : Option (σ₀ ⊕ Unit) × (L ≃ₐ[ℚ] L)) :
    rangeIoi_2 sc.n (D.divisorsImage.b i) = D.divisorsImage.matrixInProof_19 * rangeIoi_2 sc.n (D.divisorsImage.a i) := by
  have hMatrixNonneg_3 : 0 ≤ D.divisorsImage.matrixInProof_19 := le_trans g.hValuePos.le D.divisorsImage.hMatrixBound_3
  unfold rangeIoi_2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
  simp only [NeZeroAlgebraicNumbersNoneData.b, NNReal.coe_mul, Real.coe_toNNReal _ hMatrixNonneg_3]
  ring

theorem divisorsImageIdentity_6 (A : Finset (σ₀ ⊕ Unit)) :
    D.divisorsImage.singleIdentityLeD D.lo A = D.lo * ∑ τ', rangeIoi_2 sc.n (D.divisorsImage.b (none, τ')) +
      D.lo * ∑ γ ∈ A, ∑ τ', rangeIoi_2 sc.n (D.divisorsImage.b (some γ, τ')) := by
  classical
  have hd : ∀ m μ, ((D.divisorsImage.b (none, D.divisorsImage.τ) m μ : ℝ) - D.divisorsImage.b (some (.inr D.divisorsImage.j), D.divisorsImage.τ) m μ) ≠ 0 →
      D.lo ≤ μ := by
    intro m μ h
    refine (D.subInProof m μ fun h' => h ?_).1
    simp only [NeZeroAlgebraicNumbersNoneData.b, NNReal.coe_mul]
    rw [← mul_sub, h', mul_zero]
  have hCutEqMin : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((D.divisorsImage.b (none, D.divisorsImage.τ) m μ : ℝ) - D.divisorsImage.b (some (.inr D.divisorsImage.j), D.divisorsImage.τ) m μ) * min D.lo μ / μ) =
      D.lo * (rangeIoi_2 sc.n (D.divisorsImage.b (none, D.divisorsImage.τ)) - rangeIoi_2 sc.n (D.divisorsImage.b (some (.inr D.divisorsImage.j), D.divisorsImage.τ))) := by
    unfold rangeIoi_2
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_sub (integrableOnGtDivisorsImage D _ m) (integrableOnGtDivisorsImage D _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
    rw [← sub_div]
    by_cases h : ((D.divisorsImage.b (none, D.divisorsImage.τ) m μ : ℝ) - D.divisorsImage.b (some (.inr D.divisorsImage.j), D.divisorsImage.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div, mul_zero]
    · rw [min_eq_left (hd m μ h)]
      ring
  have hb : ∀ τ', τ' ≠ D.divisorsImage.τ → D.divisorsImage.b (none, τ') = D.divisorsImage.b (some (.inr D.divisorsImage.j), τ') := fun τ' h => by
    funext m μ
    show D.divisorsImage.matrixInProof_19.toNNReal * D.divisorsImage.a (none, τ') m μ = D.divisorsImage.matrixInProof_19.toNNReal * D.divisorsImage.a (some (.inr D.divisorsImage.j), τ') m μ
    rw [D.divisorsImage.eq τ' h]
  have hInrIdentity_6 : ∑ τ', rangeIoi_2 sc.n (D.divisorsImage.b (none, τ')) = rangeIoi_2 sc.n (D.divisorsImage.b (none, D.divisorsImage.τ)) +
      ∑ τ' ∈ Finset.univ.erase D.divisorsImage.τ, rangeIoi_2 sc.n (D.divisorsImage.b (some (.inr D.divisorsImage.j), τ')) := by
    rw [← Finset.add_sum_erase Finset.univ (fun τ' => rangeIoi_2 sc.n (D.divisorsImage.b (none, τ')))
      (Finset.mem_univ D.divisorsImage.τ)]
    congr 1
    exact Finset.sum_congr rfl fun τ' hτ' => by rw [hb τ' (Finset.ne_of_mem_erase hτ')]
  have hDivisorsImageIdentity_5 : ∑ τ', rangeIoi_2 sc.n (D.divisorsImage.b (some (.inr D.divisorsImage.j), τ')) =
      rangeIoi_2 sc.n (D.divisorsImage.b (some (.inr D.divisorsImage.j), D.divisorsImage.τ)) +
        ∑ τ' ∈ Finset.univ.erase D.divisorsImage.τ, rangeIoi_2 sc.n (D.divisorsImage.b (some (.inr D.divisorsImage.j), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun τ' => rangeIoi_2 sc.n (D.divisorsImage.b (some (.inr D.divisorsImage.j), τ')))
      (Finset.mem_univ D.divisorsImage.τ)).symm
  unfold NeZeroAlgebraicNumbersNoneData.singleIdentityLeD
  rw [hCutEqMin]
  linear_combination D.lo * hDivisorsImageIdentity_5 - D.lo * hInrIdentity_6

theorem divisorsImageIdentity_2 : D.divisorsImage.singleIdentityLeD D.lo (Finset.univ.map Function.Embedding.inl) = D.lo * D.divisorsImage.matrixInProof_19 * D.gMemIdeal := by
  rw [divisorsImageIdentity_6, Finset.sum_map]
  simp only [Function.Embedding.inl_apply, divisorsImageIdentity_5, ← Finset.mul_sum]
  unfold DataImpl.gMemIdeal DataImpl.rangeIoiDivisorsImage
  ring

theorem divisorsImageIdentity : D.divisorsImage.singleIdentityLeD D.lo ∅ = D.lo * D.divisorsImage.matrixInProof_19 * D.rangeIoiDivisorsImage := by
  rw [divisorsImageIdentity_6]
  simp only [Finset.sum_empty, mul_zero, add_zero, divisorsImageIdentity_5, ← Finset.mul_sum]
  unfold DataImpl.rangeIoiDivisorsImage
  ring

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CurToNNRealTheory.IntegrableOnIocInlApplyTheory
