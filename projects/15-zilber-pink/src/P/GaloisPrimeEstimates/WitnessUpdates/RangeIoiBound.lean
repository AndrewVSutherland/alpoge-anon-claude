module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.MeasurableConditionAlgebraic
public import P.GaloisPrimeEstimates.WitnessUpdates.LogBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace VolumeRealIocSetIntegralLeIntegralTheory

theorem valueEqZero_628 (g : TendstoFinsetSumCondition) (iA : ℕ) (Q : ℝ) {m : ℕ} (hm : m ≠ 0) (μ : ℝ) :
    icoIndicatorLog g iA Q m μ = 0 := by
  simp [icoIndicatorLog, TendstoFinsetSumCondition.icoIndicator, hm]

theorem rangeIoiLeQ (g : TendstoFinsetSumCondition) (iA n : ℕ) {Q : ℝ} (hQ : 1 ≤ Q) :
    rangeIoi_2 n (icoIndicatorLog g iA Q) ≤ Q := by
  obtain ⟨-, -, hle, hsupp⟩ := expStrictBound g iA hQ
  set lo := expInProof_20 g (iA + 1) with hlo
  set hi := expInProof_20 g iA * Q * Real.exp (-g.η) with hhi
  have hb := g.hValuePos
  have hLoNonneg_2 : 0 < lo := mul_pos hb (Real.exp_pos _)
  have hAevalGtElim : (0 : ℝ) ≤ Q := by linarith
  have hMulEqBy_109 : hi ≤ lo * Q := by
    have h1 : Real.exp ((iA : ℝ) * g.η) * Real.exp (-g.η) ≤ Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [g.hValuePos_2]
    have hBMemRoots : 0 ≤ g.β * Q := mul_nonneg hb.le hAevalGtElim
    simp only [hhi, hlo, expInProof_20]
    calc g.β * Real.exp ((iA : ℝ) * g.η) * Q * Real.exp (-g.η)
        = g.β * Q * (Real.exp ((iA : ℝ) * g.η) * Real.exp (-g.η)) := by ring
      _ ≤ g.β * Q * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) := mul_le_mul_of_nonneg_left h1 hBMemRoots
      _ = g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) * Q := by ring
  set G : ℝ → ℝ := (Set.Ioc lo hi).indicator (fun _ => lo⁻¹) with hGdef
  have hG0Impl : ∀ μ, 0 ≤ G μ := fun μ => Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr hLoNonneg_2.le) μ
  have hnn : ∀ μ, 0 ≤ (icoIndicatorLog g iA Q 0 μ : ℝ) / μ := by
    intro μ
    by_cases h0 : icoIndicatorLog g iA Q 0 μ = 0
    · simp [h0]
    · have hμ : 0 < μ := hLoNonneg_2.trans (hsupp 0 μ h0).1
      exact div_nonneg (NNReal.coe_nonneg _) hμ.le
  have hptImpl : ∀ μ, (icoIndicatorLog g iA Q 0 μ : ℝ) / μ ≤ G μ := by
    intro μ
    by_cases h0 : icoIndicatorLog g iA Q 0 μ = 0
    · simpa [h0] using hG0Impl μ
    · obtain ⟨h1, h2⟩ := hsupp 0 μ h0
      have hμ : 0 < μ := hLoNonneg_2.trans h1
      have hmem : μ ∈ Set.Ioc lo hi := ⟨h1, h2⟩
      rw [hGdef, Set.indicator_of_mem hmem]
      have ha : (icoIndicatorLog g iA Q 0 μ : ℝ) ≤ 1 := by exact_mod_cast hle 0 μ
      calc (icoIndicatorLog g iA Q 0 μ : ℝ) / μ ≤ 1 / μ := div_le_div_of_nonneg_right ha hμ.le
        _ ≤ 1 / lo := one_div_le_one_div_of_le hLoNonneg_2 h1.le
        _ = lo⁻¹ := one_div lo
  have hSubringIdentity_3 : Integrable G := by
    rw [hGdef]
    exact (integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc
  have hGval : ∫ μ, G μ = volume.real (Set.Ioc lo hi) * lo⁻¹ := by
    rw [hGdef, integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
  have hvol : volume.real (Set.Ioc lo hi) ≤ lo * Q := by
    rw [Real.volume_real_Ioc]
    exact max_le (by linarith) (mul_nonneg hLoNonneg_2.le hAevalGtElim)
  have hIoiEqBy : ∫ μ in Set.Ioi (0 : ℝ), (icoIndicatorLog g iA Q 0 μ : ℝ) / μ ≤ Q := by
    calc ∫ μ in Set.Ioi (0 : ℝ), (icoIndicatorLog g iA Q 0 μ : ℝ) / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), G μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) hSubringIdentity_3.integrableOn
            (Filter.Eventually.of_forall hptImpl)
      _ ≤ ∫ μ, G μ := setIntegral_le_integral hSubringIdentity_3 (Filter.Eventually.of_forall hG0Impl)
      _ = volume.real (Set.Ioc lo hi) * lo⁻¹ := hGval
      _ ≤ lo * Q * lo⁻¹ := mul_le_mul_of_nonneg_right hvol (inv_nonneg.mpr hLoNonneg_2.le)
      _ = Q := by field_simp
  unfold rangeIoi_2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hAevalGtElim
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
    · exact hIoiEqBy
    · intro m _ hm
      simp [valueEqZero_628 g iA Q hm]

end VolumeRealIocSetIntegralLeIntegralTheory

namespace quantitativeInProof_30

theorem rangeIoiBound {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) (α : κ) :
    rangeIoi_2 sc.n (icoIndicatorLog g (K.iA α) (quantitativeInProof_2 p)) ≤ realInProof := by
  obtain ⟨-, hQ1Impl, hLogLePow_11, -⟩ := TEqLoLeTheory.logBound_42 K
  exact (VolumeRealIocSetIntegralLeIntegralTheory.rangeIoiLeQ g (K.iA α) sc.n hQ1Impl).trans hLogLePow_11

end quantitativeInProof_30

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
