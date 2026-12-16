module

public import P.ResidueBoxFamilies.CoefficientNets.IcoRowLeIcoIndicator
public import P.ResidueBoxFamilies.CoefficientNets.NumberFieldFinrankCondition
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.CoefficientNormLeTrans

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2.RowMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem leTransLeSelfPow_3 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {i₀ kl hMap m Q : ℕ} [NeZero Q] (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc)
    (hAddLeFoldl : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) (hmn : m ≤ sc.n)
    (hK : i₀ + hMap ≤ g.K) (hSMemQ : NumberFieldFinrankCondition_9 w sc g i₀ kl hMap m Q) (hQ : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ)) (d row : ℕ)
    {a a' : ℕ → ℝ → ℝ≥0} (ha : a = icoRow g i₀ kl hMap m d row) (haaImpl : a' = a) (z : NeZeroFamZModCellData w sc Q a)
    (z' : NeZeroFamZModCellData w sc Q a') : FamilyOperations.CondSuccCondition z.toFamImpl z'.toFamImpl (2 / sc.T) := by
  subst haaImpl
  subst ha
  have hT2Impl : (2 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)))
      hT.1
  have hT0Impl : 0 < sc.T := by linarith
  have hl2Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set s : ℝ := sc.T ^ (1 / 2000 : ℝ) with hs_defImpl
  have hs0 : 0 ≤ s := Real.rpow_nonneg hT0Impl.le _
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = ⌈s / Real.log 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ⌈sc.T⌉₊ := ⟨_, rfl⟩
  have hLogEqBy_75 : s ≤ (A : ℝ) * Real.log 2 := by
    have h := Nat.le_ceil (s / Real.log 2)
    rw [← hA] at h
    exact (div_le_iff₀ hl2Impl).1 h
  have hLogEqBy_110 : (A : ℝ) * Real.log 2 ≤ s + Real.log 2 := by
    have h := Nat.ceil_lt_add_one (div_nonneg hs0 hl2Impl.le)
    rw [← hA] at h
    have h2 := mul_le_mul_of_nonneg_right h.le hl2Impl.le
    rwa [add_mul, div_mul_cancel₀ _ hl2Impl.ne', one_mul] at h2
  have hLeCeilIdentity_3 : sc.T ≤ (B : ℝ) := hB ▸ Nat.le_ceil _
  have hMulEqBy_128 : (B : ℝ) ≤ 2 * sc.T := by
    have h := Nat.ceil_lt_add_one hT0Impl.le
    rw [← hB] at h
    linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have hLogEqLogNonneg_115 : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have hLogEqBy_243 : Real.log B ≤ Real.log 2 + Real.log sc.T := by
    rw [← Real.log_mul (by norm_num) hT0Impl.ne']
    exact Real.log_le_log hB0 hMulEqBy_128
  have hLogEqLogLeLog_9 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) hT2Impl
  obtain ⟨valuationSubringInProof_4, hQ2Impl⟩ : ∃ valuationSubringInProof_4 : ℕ, valuationSubringInProof_4 = 2 ^ A * B ^ 10 := ⟨_, rfl⟩
  have hConstantZeroEqNormNonneg : 0 < B := by exact_mod_cast hB0
  have hValuationSubringIdentity_6 : 0 < valuationSubringInProof_4 := by rw [hQ2Impl]; positivity
  haveI : NeZero valuationSubringInProof_4 := ⟨hValuationSubringIdentity_6.ne'⟩
  have hValuationSubringEqPow : (valuationSubringInProof_4 : ℝ) = 2 ^ A * (B : ℝ) ^ 10 := by rw [hQ2Impl]; push_cast; ring
  have hLogIdentity_140 : Real.log valuationSubringInProof_4 = A * Real.log 2 + 10 * Real.log B := by
    rw [hValuationSubringEqPow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlo : s ≤ Real.log valuationSubringInProof_4 := by rw [hLogIdentity_140]; linarith
  have hhi : Real.log valuationSubringInProof_4 ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hLogIdentity_140]; linarith
  have hbig : (Q : ℝ) * sc.T ^ 10 ≤ valuationSubringInProof_4 := by
    have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have h1 : (Q : ℝ) ≤ 2 ^ A := by
      calc (Q : ℝ) = Real.exp (Real.log Q) := (Real.exp_log hQPos).symm
        _ ≤ Real.exp (A * Real.log 2) := Real.exp_le_exp.2 (hQ.trans hLogEqBy_75)
        _ = 2 ^ A := by rw [← Real.log_pow, Real.exp_log (by positivity)]
    have h2 : sc.T ^ 10 ≤ (B : ℝ) ^ 10 := pow_le_pow_left₀ hT0Impl.le hLeCeilIdentity_3 10
    rw [hValuationSubringEqPow]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  obtain ⟨hst, htlImpl, hle⟩ :=
    measurableConditionLeIcoRow (g := g) (i₀ := i₀) (kl := kl) (hMap := hMap) (m := m) hK (n := m) le_rfl d row
  have hsigImpl : ∀ j μ, icoRow_2 g i₀ kl hMap m row j μ = 0 ∨ icoRow_2 g i₀ kl hMap m row j μ = 1 :=
    (measurableConditionEqIcoRow (g := g) (i₀ := i₀) (kl := kl) (hMap := hMap) hK (n := m) (k := m) (row := row) le_rfl).2.2
  have hle1 : ∀ j μ, icoRow g i₀ kl hMap m d row j μ ≤ 1 := fun j μ =>
    (hle j μ).trans (by rcases hsigImpl j μ with h | h <;> simp [h])
  have hsupp : ∀ j μ, icoRow g i₀ kl hMap m d row j μ ≠ 0 →
      ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + hMap), μ ∈ g.tendstoGtElimDistinct i := by
    intro j μ h0
    have hs : icoRow_2 g i₀ kl hMap m row j μ ≠ 0 := fun h =>
      h0 (le_antisymm ((hle j μ).trans h.le) (by positivity))
    simp only [icoRow_2] at hs
    obtain ⟨i, hi, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨i, hi, ?_⟩
    by_contra hμ
    split_ifs at hNeInProof with hc
    · exact hNeInProof (Set.indicator_apply_eq_zero.2 fun h => absurd h hμ)
    · exact hNeInProof rfl
  obtain ⟨J⟩ := (hSMemQ _ hst htlImpl hle1 hsupp).1 valuationSubringInProof_4 hlo hhi
  exact ArtinLSeries.ResidueFamilyEstimates.coefficientNormLeTrans hbig hhi J z z'

end ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2.RowMeasureTheoryTheory
