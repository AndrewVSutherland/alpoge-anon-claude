module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.RpowOneZMod
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsTop
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsPrimeExp
public import P.GaloisReductionEstimates.EquivariantFamilies.DistLeSqrt
public import P.EntropyEstimates.ScaleWindowEstimates.DistLeMul
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleMatrix2
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.EntropyEstimates.ScaleWindowEstimates.BinEntropyLeMul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.HgoalCoprimeOneLeftTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

private theorem iEqJ_2 {g : TendstoFinsetSumCondition} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.tendstoGtElimDistinct i) (h' : μ ∈ g.tendstoGtElimDistinct i') : i = i' := by
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at h h'
  have hβ := g.hValuePos
  have hη := g.hValuePos_2
  by_contra hNeInProof
  rcases Nat.lt_or_gt_of_ne hNeInProof with hlt | hlt
  · have hle : ((i : ℝ) + 1) * g.η ≤ (i' : ℝ) * g.η := by
      have : (i : ℝ) + 1 ≤ i' := by exact_mod_cast hlt
      nlinarith
    have := Real.exp_le_exp.2 hle
    nlinarith [h.2, h'.1]
  · have hle : ((i' : ℝ) + 1) * g.η ≤ (i : ℝ) * g.η := by
      have : (i' : ℝ) + 1 ≤ i := by exact_mod_cast hlt
      nlinarith
    have := Real.exp_le_exp.2 hle
    nlinarith [h'.2, h.1]

private theorem icoIdentity_4 {g : TendstoFinsetSumCondition} {κ m : ℕ} {i₀ kl hMap : ℕ} (α : matrixInProof_2 κ m) (j : ℕ) {i : ℕ} {μ : ℝ}
    (hμ : μ ∈ g.tendstoGtElimDistinct i) :
    icoIndicator_2 g i₀ kl hMap α j μ = if i ∈ Finset.Ico (i₀ - kl) (i₀ + hMap) ∧
      ((i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m)) then 1 else 0 := by
  unfold icoIndicator_2
  by_cases hi : i ∈ Finset.Ico (i₀ - kl) (i₀ + hMap)
  · rw [Finset.sum_eq_single_of_mem i hi]
    · by_cases hc : (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m)
      · rw [if_pos hc, if_pos ⟨hi, hc⟩, Set.indicator_of_mem hμ]; rfl
      · rw [if_neg hc, if_neg (fun h => hc h.2)]
    · intro b _ hb
      split_ifs
      · exact Set.indicator_of_notMem (fun h => hb (iEqJ_2 h hμ)) _
      · rfl
  · rw [if_neg (fun h => hi h.1)]
    refine Finset.sum_eq_zero (fun b hb => ?_)
    split_ifs
    · exact Set.indicator_of_notMem (fun h => hi (iEqJ_2 h hμ ▸ hb)) _
    · rfl

private theorem oneBound_103 {g : TendstoFinsetSumCondition} {κ m : ℕ} {i₀ kl hMap : ℕ} (α : matrixInProof_2 κ m) (j : ℕ) (μ : ℝ) :
    icoIndicator_2 g i₀ kl hMap α j μ ≤ 1 := by
  by_cases h : ∃ i, μ ∈ g.tendstoGtElimDistinct i
  · obtain ⟨i, hi⟩ := h
    rw [icoIdentity_4 α j hi]
    split_ifs <;> simp
  · push_neg at h
    unfold icoIndicator_2
    rw [Finset.sum_eq_zero (fun b _ => by split_ifs <;> simp [Set.indicator_of_notMem (h b)])]
    exact zero_le_one

private theorem measurableCondition_64 {g : TendstoFinsetSumCondition} {κ m : ℕ} {i₀ kl hMap : ℕ} (α : matrixInProof_2 κ m) :
    MeasurableCondition m (icoIndicator_2 g i₀ kl hMap α) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => oneBound_103 α j μ⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold icoIndicator_2
    refine Finset.measurable_sum _ (fun i _ => ?_)
    split_ifs
    · exact measurable_const.indicator measurableSet_Ioc
    · exact measurable_const
  · unfold icoIndicator_2
    refine Finset.sum_le_sum (fun i _ => ?_)
    by_cases h1 : (i₀ ≤ i ∧ (α.2 : ℕ) + (j + 1) < m) ∨ (i < i₀ ∧ j + 1 < m)
    · have h2 : (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m) := by omega
      rw [if_pos h1, if_pos h2]
    · rw [if_neg h1]; positivity
  · funext μ
    unfold icoIndicator_2
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [if_neg (by omega)]

private theorem icoIdentityUnfold {g : TendstoFinsetSumCondition} {κ m : ℕ} {i₀ kl hMap : ℕ} (hK : i₀ + hMap ≤ g.K) (α : matrixInProof_2 κ m) :
    g.LamCondition (icoIndicator_2 g i₀ kl hMap α) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => by rw [icoIdentity_4 α j hμ, icoIdentity_4 α j hμ'], fun j μ h => ?_⟩
  unfold icoIndicator_2
  refine Finset.sum_eq_zero (fun i hi => ?_)
  have hILeK : i < g.K := by
    have := (Finset.mem_Ico.1 hi).2
    omega
  split_ifs
  · exact Set.indicator_of_notMem (h i hILeK) _
  · rfl

private theorem existsIco_5 {g : TendstoFinsetSumCondition} {κ m : ℕ} {i₀ kl hMap : ℕ} (existsDenCast : kl ≤ i₀) (α : matrixInProof_2 κ m) (j : ℕ) (μ : ℝ)
    (h : icoIndicator_2 g i₀ kl hMap α j μ ≠ 0) :
    ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ - kl + (kl + hMap)), μ ∈ g.tendstoGtElimDistinct i := by
  unfold icoIndicator_2 at h
  obtain ⟨i, hi, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have heq : i₀ - kl + (kl + hMap) = i₀ + hMap := by omega
  refine ⟨i, heq ▸ hi, ?_⟩
  split_ifs at hNeInProof
  · by_contra hμ
    exact hNeInProof (Set.indicator_of_notMem hμ _)
  · exact absurd rfl hNeInProof

private theorem expBound_160 : Real.exp (1 / 5) ≤ 5 / 4 := by
  have h1 : Real.exp (1 / 5) ^ 5 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 < (5 / 4 : ℝ) ^ 5 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  by_contra hlt
  push_neg at hlt
  have : (5 / 4 : ℝ) ^ 5 ≤ Real.exp (1 / 5) ^ 5 := pow_le_pow_left₀ (by norm_num) hlt.le 5
  linarith

theorem artinLSeries_37 {C c c₀ : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (hE : padicAlgCl c sc g) {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0}
    {i₀ kl hMap : ℕ} (hS : PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap) (hC : 10 ≤ C) (hc : c₀ + 2 ≤ c) {q₀ : ℕ}
    (hq₀ : q₀.Prime) (hLe_120 : 4 / ε ≤ q₀) (realInProof_141 : (q₀ : ℝ) ≤ 10 / ε) (α : matrixInProof_2 κ m) :
    ArtinLSeries.InvAntiPowLeOfLeOneTheory.UltrafilterTendstoTendstoCharZero c₀ sc g q₀ (i₀ - kl) (kl + hMap) m (icoIndicator_2 g i₀ kl hMap α) N := by
  obtain ⟨hR, hbig, -, -⟩ := hE
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hε := hS.ε_pos
  have hMulLeOfLeOneLeftIdentity := hS.cardDepLe
  have hΘ := hS.leTransLe
  have hcc : c₀ ≤ c := by omega
  have hTBound_3 : Θ ^ 2 ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Θ := by linarith
    exact (pow_le_pow_right₀ h1 (by omega : 2 ≤ c)).trans hS.hPowBound_7
  have hPowBound_3 : 10 * Θ ≤ sc.T := by nlinarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hR.2.2.2.1
  have hMulLeMulOfNonnegLeftIdentity_3 : (q₀ : ℝ) ≤ sc.T := by
    have : 10 / ε ≤ 10 * Θ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hS.hLe_36 (by norm_num)
    linarith
  have existsDenCast := hS.nBound_2
  have hAddBound_23 := hS.hAddBound_4
  refine ⟨ParWidthFactorialBoundTestData.mono hcc hR, (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ coefficientNormInProof) hcc).trans hbig, hq₀,
    hMulLeMulOfNonnegLeftIdentity_3, by omega, ?_, hS.hMLeR.trans hS.r_le_n, measurableCondition_64 α, oneBound_103 α, icoIdentityUnfold hAddBound_23 α,
    existsIco_5 existsDenCast α, ?_, ?_⟩
  ·
    have hη := g.hValuePos_2
    have hLe_71 := hS.hLe_3
    have hLogNonneg : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hε]; linarith)
    have hKlEqLog : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
      rw [hS.finCasesEq]; exact Nat.ceil_lt_add_one (div_nonneg hLogNonneg hη.le)
    have hLogIdentity_39 : (hMap : ℝ) < Real.log 2 / g.η + 1 := by
      rw [hS.hLogIdentity]; exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
    have hL : ((kl + hMap : ℕ) : ℝ) * g.η ≤ Real.log ε⁻¹ + Real.log 2 + 1 / 5 := by
      push_cast
      have e1 : (kl : ℝ) * g.η ≤ Real.log ε⁻¹ + g.η := by
        have := mul_le_mul_of_nonneg_right hKlEqLog.le hη.le
        rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      have e2 : (hMap : ℝ) * g.η ≤ Real.log 2 + g.η := by
        have := mul_le_mul_of_nonneg_right hLogIdentity_39.le hη.le
        rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      nlinarith
    calc Real.exp (((kl + hMap : ℕ) : ℝ) * g.η) ≤ Real.exp (Real.log ε⁻¹ + Real.log 2 + 1 / 5) :=
          Real.exp_le_exp.2 hL
      _ = ε⁻¹ * 2 * Real.exp (1 / 5) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by norm_num)]
      _ ≤ ε⁻¹ * 2 * (5 / 4) := by gcongr; exact expBound_160
      _ ≤ q₀ * (1 - 1 / sc.T) := by
          have h1 : 1 - 1 / sc.T ≥ 99 / 100 := by
            rw [ge_iff_le, le_sub_comm, div_le_iff₀ (by linarith)]; nlinarith
          have h2 : 4 * ε⁻¹ ≤ q₀ := by rw [← div_eq_mul_inv]; exact hLe_120
          have h3 : 0 ≤ ε⁻¹ := by positivity
          nlinarith
  ·
    have hq1Impl : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀.one_lt.le
    have hValueNonneg_48 : (q₀ : ℝ) ≤ C / ε := by
      refine realInProof_141.trans (div_le_div_of_nonneg_right ?_ hε.le)
      exact_mod_cast hC
    have hLeDivIffIdentity_4 : (1 : ℝ) ≤ C / ε := hq1Impl.trans hValueNonneg_48
    calc (q₀ : ℝ) ^ m * sc.T ^ c₀ ≤ (C / ε) ^ r * sc.T ^ c := by
          gcongr
          · exact (pow_le_pow_left₀ (by linarith) hValueNonneg_48 m).trans (pow_le_pow_right₀ hLeDivIffIdentity_4 hS.hMLeR)
      _ ≤ N := hS.posCardLe
  · have := hS.hLogBound_19
    nlinarith


theorem cardLePow_41 {ι : Type} [Fintype ι] {T e' τ H : ℝ} (y : ι → ℝ) (hT : (10 : ℝ) ^ 12 ≤ T)
    (he'0 : 0 ≤ e') (heImpl : e' ≤ (T ^ 21)⁻¹) (inlInProof_57 : 0 ≤ τ) (hτ : τ ≤ (T ^ 84)⁻¹) (hy0 : ∀ i, 0 ≤ y i)
    (hy : ∀ i, y i ≤ (T ^ 100)⁻¹) (hM : (Fintype.card ι : ℝ) ≤ T) (hH : H ≤ T ^ 2) :
    2 * (∑ i, (70 * e' + 20 * binEntropyBound (2 * y i + 2 * τ) (4 * T)) +
      √(2 * ((Fintype.card ι : ℝ) * (T ^ 100)⁻¹) +
        (2 * ∑ i, (70 * e' + 20 * binEntropyBound (2 * y i + 2 * τ) (4 * T))) * √H)) ≤
      T ^ (-((1 / 3 : ℝ) ^ 5)) := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have hT0Impl : (0 : ℝ) < T := lt_of_lt_of_le one_pos coefficientNormInProof
  set u := T⁻¹ with starProjectionInProof
  have hu0 : 0 < u := inv_pos.2 hT0Impl
  have logNumberField_3 : u * T = 1 := inv_mul_cancel₀ hT0Impl.ne'
  have hu1 : u ≤ ((10 : ℝ) ^ 12)⁻¹ := by
    rw [starProjectionInProof]
    exact inv_anti₀ (by positivity) hT
  have hu : u ≤ 1 / 1000 := by
    refine hu1.trans ?_
    norm_num
  have hpowImpl : ∀ k : ℕ, (T ^ k)⁻¹ = u ^ k := fun k => by rw [starProjectionInProof, inv_pow]
  simp only [hpowImpl] at heImpl hτ hy
  have hgoal : u ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
    have h1 : T ^ (-1 : ℝ) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) :=
      Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    rw [Real.rpow_neg_one] at h1
    exact h1
  refine le_trans ?_ hgoal
  have hCardEqBy : ∀ i, binEntropyBound (2 * y i + 2 * τ) (4 * T) ≤ 3 * u ^ 21 := by
    intro i
    have hx0 : 0 ≤ 2 * y i + 2 * τ := by linarith [hy0 i]
    have hPowEqPowLePowOfLeOne_13 : u ^ 100 ≤ u ^ 84 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have hx : 2 * y i + 2 * τ ≤ 4 * u ^ 84 := by linarith [hy i]
    have hPowEqBy_677 : 4 * u ^ 84 ≤ 1 / 2 := by
      have : u ^ 84 ≤ u := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
      linarith
    have hb := ZeroFreeHalfPlane.binEntropyLeMul_2 hx0 (hx.trans hPowEqBy_677)
    have hsq : √(2 * y i + 2 * τ) ≤ 2 * u ^ 42 := by
      rw [Real.sqrt_le_left (by positivity)]
      · nlinarith [hx]
    have hxTImpl : (2 * y i + 2 * τ) * (4 * T) ≤ u ^ 42 := by
      have h1 : (2 * y i + 2 * τ) * (4 * T) ≤ 4 * u ^ 84 * (4 * T) :=
        mul_le_mul_of_nonneg_right hx (by positivity)
      have h2 : 4 * u ^ 84 * (4 * T) = 16 * u ^ 83 := by
        have : u ^ 84 = u ^ 83 * u := pow_succ u 83
        rw [this]
        calc 4 * (u ^ 83 * u) * (4 * T) = 16 * u ^ 83 * (u * T) := by ring
          _ = 16 * u ^ 83 := by rw [logNumberField_3, mul_one]
      have h3 : 16 * u ^ 83 ≤ u ^ 42 := by
        have h5 : u ^ 83 = u ^ 42 * u ^ 41 := by rw [← pow_add]
        have h6Impl : u ^ 41 ≤ u := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
        have h7 : 0 ≤ u ^ 42 := by positivity
        rw [h5]
        nlinarith
      linarith
    unfold binEntropyBound
    rw [Real.sqrt_le_left (by positivity)]
    · have : (3 * u ^ 21) ^ 2 = 9 * u ^ 42 := by ring
      rw [this]
      have h8Impl : 0 ≤ u ^ 42 := by positivity
      linarith
  have hPlaceIdentity_3 : u ≤ 1 := by linarith
  have hAddEqSqrtNonneg : ∀ i, 0 ≤ binEntropyBound (2 * y i + 2 * τ) (4 * T) := fun i => by unfold binEntropyBound; positivity
  set E := ∑ i, (70 * e' + 20 * binEntropyBound (2 * y i + 2 * τ) (4 * T)) with polynomialAeval_29
  have hE0 : 0 ≤ E := Finset.sum_nonneg (fun i _ => by have := hAddEqSqrtNonneg i; positivity)
  have boundedDegree_139 : (Fintype.card ι : ℝ) * u ≤ 1 := by
    calc (Fintype.card ι : ℝ) * u ≤ T * u := mul_le_mul_of_nonneg_right hM hu0.le
      _ = 1 := by rw [mul_comm]; exact logNumberField_3
  have hM0Impl : (0 : ℝ) ≤ Fintype.card ι := by positivity
  have hE : E ≤ 130 * u ^ 20 := by
    have h1 : E ≤ ∑ _i : ι, 130 * u ^ 21 := Finset.sum_le_sum (fun i _ => by
      have := hCardEqBy i
      linarith)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h2 : (Fintype.card ι : ℝ) * (130 * u ^ 21) = 130 * u ^ 20 * ((Fintype.card ι : ℝ) * u) := by ring
    have h3 : 0 ≤ 130 * u ^ 20 := by positivity
    nlinarith
  have realInProof_43 : √H ≤ T := by
    rw [Real.sqrt_le_left hT0Impl.le]
    exact hH
  rw [hpowImpl 100]
  have hinImpl : 2 * ((Fintype.card ι : ℝ) * u ^ 100) + 2 * E * √H ≤ u ^ 18 := by
    have h1 : E * √H ≤ 130 * u ^ 20 * T := mul_le_mul hE realInProof_43 (Real.sqrt_nonneg _) (by positivity)
    have h2 : 130 * u ^ 20 * T = 130 * u ^ 19 := by
      calc 130 * u ^ 20 * T = 130 * u ^ 19 * (u * T) := by ring
        _ = 130 * u ^ 19 := by rw [logNumberField_3, mul_one]
    have h3 : (Fintype.card ι : ℝ) * u ^ 100 ≤ u ^ 99 := by
      have : (Fintype.card ι : ℝ) * u ^ 100 = u ^ 99 * ((Fintype.card ι : ℝ) * u) := by ring
      rw [this]
      have : 0 ≤ u ^ 99 := by positivity
      nlinarith
    have h4 : u ^ 99 ≤ u ^ 19 := pow_le_pow_of_le_one hu0.le hPlaceIdentity_3 (by norm_num)
    have h5 : u ^ 19 = u ^ 18 * u := pow_succ u 18
    have h6Impl : 0 ≤ u ^ 18 := by positivity
    have h7 : u ^ 18 * u ≤ u ^ 18 * (1 / 1000) := mul_le_mul_of_nonneg_left hu h6Impl
    nlinarith
  have hs : √(2 * ((Fintype.card ι : ℝ) * u ^ 100) + 2 * E * √H) ≤ u ^ 9 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc _ ≤ u ^ 18 := hinImpl
      _ = (u ^ 9) ^ 2 := by ring
  have h9Impl : u ^ 9 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hPlaceIdentity_3 (by norm_num)
  have memComplSingletonIff : u ^ 20 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hPlaceIdentity_3 (by norm_num)
  have h2 : u ^ 2 ≤ u * (1 / 1000) := by
    have : u ^ 2 = u * u := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hu hu0.le
  nlinarith

end ArtinLSeries.HgoalCoprimeOneLeftTheory
