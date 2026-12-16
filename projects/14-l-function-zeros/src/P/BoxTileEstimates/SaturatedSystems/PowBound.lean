module
public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.BoxTileEstimates.SaturatedSystems.ZModGtCone
public import P.BoxTileEstimates.SaturatedSystems.SysOnePoint

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.ArrowCongrApplyProdCongrApplyTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.FullImpl

theorem iEqJ_2 {g : TendstoFinsetSumCondition} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.tendstoGtElimDistinct i) (hj : μ ∈ g.tendstoGtElimDistinct j) : i = j := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.tendstoGtElimDistinct a → μ ∈ g.tendstoGtElimDistinct b → False := by
    intro a b hab ha hb
    unfold TendstoFinsetSumCondition.tendstoGtElimDistinct at ha hb
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have h1 : Real.exp (((a : ℝ) + 1) * g.η) ≤ Real.exp ((b : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hab' g.hValuePos_2.le)
    have h2 := mul_le_mul_of_nonneg_left h1 g.hValuePos.le
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key h hi hj).elim
  · exact h
  · exact (key h hj hi).elim

theorem unfoldSumCongr_2 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) : g.LamCondition (rangeIndicator_2 g f) := by
  refine ⟨fun m i₀ _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold rangeIndicator_2
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · by_cases hi : i = i₀
      · subst hi
        rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ']
        rfl
      · rw [Set.indicator_of_notMem (fun h => hi (iEqJ_2 h hμ)),
          Set.indicator_of_notMem (fun h => hi (iEqJ_2 h hμ'))]
    · rfl
  · unfold rangeIndicator_2
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · exact Set.indicator_of_notMem (hμ i (Finset.mem_range.1 hi)) _
    · rfl

theorem oneBound_39 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : rangeIndicator_2 g f j μ ≤ 1 := by
  rw [ArtinLSeries.SomeEqIffExistsFinSuccTheory.rangeIndicatorEqIsSaturated]
  unfold IsSaturatedImpl.adjoinEqTop
  split_ifs <;> simp

theorem isSaturated_8 (hW : ZeroFreeHalfPlane.IooCondition) (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) {n : ℕ} (hfnImpl : ∀ i, f i ≤ n) {ϖ : ℝ≥0}
    (ht : ∀ i, f i ≠ 0 → i < g.K ∧ g.tendstoGtElimDistinct i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) (P : Nat.Primes)
    (h1 : 1 < 3 * (ϖ : ℝ)) (hP : 4 * (ϖ : ℝ) < ((P : ℕ) : ℝ)) : IsSaturatedImpl.OfSupportFiniteCoeCondition (P : ℕ) n ϖ (rangeInProof_7 g f) := by
  refine ⟨SysMeasurableSumTheory.measurableInProof_16 g f, SysMeasurableSumTheory.nBound_9 g hfnImpl, fun μ hμ => ?_, ?_⟩
  · unfold rangeInProof_7
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h
    · by_contra hNeInProof
      exact hμ ((ht i hNeInProof).2 h)
    · rfl
  · rw [hW.1 (P : ℕ)]
    intro μ hμ
    exact ⟨by linarith [hμ.1], by linarith [hμ.2]⟩

theorem addBound_325 {Θ a δ r L : ℝ} (hΘ : 100 ≤ Θ) (ha : 1 ≤ a) (hr0 : 0 ≤ r) (hr : r ≤ Θ)
    (hL : L ≤ (r + 1) * Θ) (hValueNonneg : 0 ≤ δ) (hδ : δ ≤ 62 * (a ^ 2 * Θ ^ 10)⁻¹) :
    100 * (r + 1) * (δ + √(δ * (r * √L + r * √L + r + 1))) ≤ a⁻¹ := by
  have hFrameIdentity_4 : 0 < Θ := by linarith
  have ha0 : 0 < a := by linarith
  set u : ℝ := (a * Θ ^ 4)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hsL : √L ≤ 2 * Θ := by
    rw [show 2 * Θ = √((2 * Θ) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hLogNonnegIdentity_5 : 0 ≤ √L := Real.sqrt_nonneg _
  have hB0 : 0 ≤ r * √L + r * √L + r + 1 := by positivity
  have hB : r * √L + r * √L + r + 1 ≤ 5 * Θ ^ 2 := by nlinarith [mul_le_mul hr hsL hLogNonnegIdentity_5 hFrameIdentity_4.le]
  have hPowEqPowPos_2 : (Θ ^ 2) * (a ^ 2 * Θ ^ 10)⁻¹ = u ^ 2 := by
    rw [hu]; field_simp
  have hAlgebraMapEqAeval_3 : δ * (r * √L + r * √L + r + 1) ≤ (18 * u) ^ 2 := by
    calc δ * (r * √L + r * √L + r + 1) ≤ 62 * (a ^ 2 * Θ ^ 10)⁻¹ * (5 * Θ ^ 2) :=
          mul_le_mul hδ hB hB0 (by positivity)
      _ = 310 * u ^ 2 := by rw [← hPowEqPowPos_2]; ring
      _ ≤ (18 * u) ^ 2 := by nlinarith
  have hs : √(δ * (r * √L + r * √L + r + 1)) ≤ 18 * u := by
    rw [show 18 * u = √((18 * u) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt hAlgebraMapEqAeval_3
  have hPowEqPowLePowRight_13 : 62 ≤ a * Θ ^ 6 := by
    have : (62 : ℝ) ≤ Θ ^ 6 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 6]
    nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ Θ) (n := 6)]
  have hIsUnitIdentity_3 : δ ≤ u := by
    refine hδ.trans ?_
    rw [hu, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    rw [show (a * Θ ^ 4)⁻¹ * (a ^ 2 * Θ ^ 10) = a * Θ ^ 6 by field_simp]
    exact hPowEqPowLePowRight_13
  have hfin : 100 * (Θ + 1) * (19 * u) ≤ a⁻¹ := by
    rw [hu, show a⁻¹ = (a * Θ ^ 4)⁻¹ * Θ ^ 4 by field_simp]
    have : 100 * (Θ + 1) * 19 ≤ Θ ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 3]
    nlinarith [inv_pos.2 (by positivity : (0 : ℝ) < a * Θ ^ 4)]
  calc 100 * (r + 1) * (δ + √(δ * (r * √L + r * √L + r + 1))) ≤ 100 * (Θ + 1) * (u + 18 * u) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = 100 * (Θ + 1) * (19 * u) := by ring
    _ ≤ a⁻¹ := hfin

theorem powBoundInProof_228 {Θ T m : ℝ} {c k : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ c ≤ T) (hm : 0 < m) (hk : (k : ℝ) * m ≤ c) :
    Θ ^ k ≤ T ^ (1 / m) := by
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith
  have h1 : Θ ^ ((k : ℝ) * m) ≤ T := by
    calc Θ ^ ((k : ℝ) * m) ≤ Θ ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le hΘ hk
      _ = Θ ^ c := Real.rpow_natCast Θ c
      _ ≤ T := hT
  calc Θ ^ k = (Θ ^ ((k : ℝ) * m)) ^ (1 / m) := by
        rw [← Real.rpow_mul hFrameIdentity_4, mul_assoc, mul_one_div_cancel hm.ne', mul_one, Real.rpow_natCast]
    _ ≤ T ^ (1 / m) := Real.rpow_le_rpow (Real.rpow_nonneg hFrameIdentity_4 _) h1 (one_div_pos.mpr hm).le

theorem powBoundInProof_855 {T : ℝ} (hT : 1 ≤ T) {j : ℕ} (hj : j ≤ 6) :
    T ^ (-((1 / 3 : ℝ) ^ j)) ≤ T ^ (-(1 / 729 : ℝ)) := by
  apply Real.rpow_le_rpow_of_exponent_le hT
  have : (1 / 3 : ℝ) ^ 6 ≤ (1 / 3) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  norm_num at this ⊢
  linarith

theorem powBoundInProof_686 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    10 * T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ T ^ (-(1 / 400 : ℝ)) := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hT0Impl : 0 < T := lt_of_lt_of_le one_pos coefficientNormInProof
  have h10Impl : (10 : ℝ) ≤ T ^ ((5000 : ℕ)⁻¹ : ℝ) := by
    calc (10 : ℝ) = ((10 : ℝ) ^ 5000) ^ ((5000 : ℕ)⁻¹ : ℝ) :=
          (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
      _ ≤ T ^ ((5000 : ℕ)⁻¹ : ℝ) := Real.rpow_le_rpow (by positivity) hT (by positivity)
  have h2 : T ^ ((5000 : ℕ)⁻¹ : ℝ) ≤ T ^ (157 / 97200 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  calc 10 * T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ T ^ (157 / 97200 : ℝ) * T ^ (-((1 / 3 : ℝ) ^ 5)) :=
        mul_le_mul_of_nonneg_right (h10Impl.trans h2) (Real.rpow_nonneg hT0Impl.le _)
    _ = T ^ (-(1 / 400 : ℝ)) := by
        rw [← Real.rpow_add hT0Impl]
        norm_num

theorem powBoundInProof_318 {Θ a r s : ℝ} (hΘ : 100 ≤ Θ) (ha : 1 ≤ a) (hr : r ≤ Θ) (hs0 : 0 ≤ s)
    (hs : s ≤ (a ^ 2 * Θ ^ 10)⁻¹) : (r + 1) * (a ^ 2 * Θ ^ 10)⁻¹ + 21 * s ≤ a⁻¹ := by
  have hFrameIdentity_4 : 0 < Θ := by linarith
  have ha0 : 0 < a := by linarith
  have hv0Impl : 0 < (a ^ 2 * Θ ^ 10)⁻¹ := by positivity
  have h1 : (r + 1) * (a ^ 2 * Θ ^ 10)⁻¹ + 21 * s ≤ (Θ + 22) * (a ^ 2 * Θ ^ 10)⁻¹ := by nlinarith
  refine h1.trans ?_
  rw [show a⁻¹ = (a * Θ ^ 10) * (a ^ 2 * Θ ^ 10)⁻¹ by field_simp]
  refine mul_le_mul_of_nonneg_right ?_ hv0Impl.le
  have hPowEqInvAnti : Θ + 22 ≤ Θ ^ 10 := by
    have : Θ ^ 2 ≤ Θ ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ Θ) (n := 10)]

end ArtinLSeries.FullImpl.ArrowCongrApplyProdCongrApplyTheory
