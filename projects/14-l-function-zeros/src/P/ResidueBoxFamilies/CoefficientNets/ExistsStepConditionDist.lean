module
public import P.EntropyEstimates.ScaleWindowEstimates.CoeffConditionFam
public import P.EntropyEstimates.ScaleWindowEstimates.LogBound
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2.DivDivEqMulDivOneLeInvTheory

open ArtinLSeries.Filter
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem aLePow_15 {a T : ℝ} (ha : 0 ≤ a) (h : a ^ 1000 ≤ T) : a ≤ T ^ (1 / 1000 : ℝ) := by
  calc a = (a ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
    _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)

theorem sqrtAbsLeSqrtLe (sc : UltrafilterTendstoAtTopRepData) (hT : 62500 ≤ sc.T) : 250 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 6 := by
  have hT0Impl : 0 < sc.T := by linarith
  have hs : (250 : ℝ) ≤ Real.sqrt sc.T := by
    have := Real.abs_le_sqrt (show (250 : ℝ) ^ 2 ≤ sc.T by norm_num; linarith)
    rwa [abs_of_pos (by norm_num)] at this
  have hspImpl : 0 < Real.sqrt sc.T := by linarith
  have h1 : sc.T ^ (-(1 / 2 : ℝ)) ≤ ResidueFamilyEstimates.oneInProof sc 6 := by
    unfold ResidueFamilyEstimates.oneInProof
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2 : 250 / sc.T ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hT0Impl.le, ← Real.sqrt_eq_rpow, div_le_iff₀ hT0Impl]
    have hsTImpl : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt hT0Impl.le
    calc (250 : ℝ) ≤ Real.sqrt sc.T := hs
      _ = (Real.sqrt sc.T)⁻¹ * sc.T := by
        rw [eq_inv_mul_iff_mul_eq₀ hspImpl.ne']; exact hsTImpl
  exact h2.trans h1

theorem powBoundInProof_834 (sc : UltrafilterTendstoAtTopRepData) (hT : 100 ≤ sc.T) : 2 * (sc.T ^ 2)⁻¹ ≤ ResidueFamilyEstimates.oneInProof sc 7 := by
  have hT0Impl : 0 < sc.T := by linarith
  have hi : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have hi0Impl : 0 ≤ sc.T⁻¹ := inv_nonneg.mpr hT0Impl.le
  have h1 : sc.T ^ (-1 : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 7 := by
    unfold ResidueFamilyEstimates.oneInProof
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_neg_one] at h1
  have e : (sc.T ^ 2)⁻¹ = sc.T⁻¹ * sc.T⁻¹ := by rw [sq, mul_inv]
  rw [e]
  nlinarith

theorem logLePow_67 {o a Θ : ℝ} (ho : 0 < o) (ha : 1 ≤ a) (hlo : Real.log o⁻¹ ≤ Θ)
    (realInProof_87 : a ≤ Θ ^ 2 / 2) (hΘ : 100 ≤ Θ) : Real.log (o / a)⁻¹ ≤ Θ ^ 2 := by
  have ha0 : 0 < a := by linarith
  rw [inv_div, div_eq_mul_inv, Real.log_mul ha0.ne' (inv_pos.mpr ho).ne']
  have : Real.log a ≤ a - 1 := Real.log_le_sub_one_of_pos ha0
  nlinarith

theorem oneLeLog_33 {A κ Θ : ℝ} {j C : ℕ} (hΘ : 100 ≤ Θ) (hA : 1 ≤ A) (hlAImpl : Real.log A ≤ Θ) (hcomapImpl : 1 ≤ C)
    (realInProof_72 : (C : ℝ) ≤ Θ) (hOneStrictBound_3 : 1 ≤ κ) (hLe_51 : κ ≤ Θ) (hj1 : 1 ≤ j) (realInProof_170 : (j : ℝ) ≤ Θ) :
    1 ≤ A * (C : ℝ) ^ j * (κ * j) ^ C ∧ Real.log (3 * (A * (C : ℝ) ^ j * (κ * j) ^ C)) ≤ 4 * Θ ^ 3 := by
  have hAbsNonnegIdentity : (1 : ℝ) ≤ C := by exact_mod_cast hcomapImpl
  have hCardEqMulLeMul_2 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hPowerSeriesIdentity_7 : 1 ≤ κ * j := one_le_mul_of_one_le_of_one_le hOneStrictBound_3 hCardEqMulLeMul_2
  have hP1 : 1 ≤ (C : ℝ) ^ j := one_le_pow₀ hAbsNonnegIdentity
  have hP2 : 1 ≤ (κ * j) ^ C := one_le_pow₀ hPowerSeriesIdentity_7
  have setInProof_2 : 1 ≤ A * (C : ℝ) ^ j := one_le_mul_of_one_le_of_one_le hA hP1
  refine ⟨one_le_mul_of_one_le_of_one_le setInProof_2 hP2, ?_⟩
  have n1 : A * (C : ℝ) ^ j ≠ 0 := (lt_of_lt_of_le one_pos setInProof_2).ne'
  have n2Impl : (κ * j) ^ C ≠ 0 := (lt_of_lt_of_le one_pos hP2).ne'
  have toNNRealSubmodule : A * (C : ℝ) ^ j * (κ * j) ^ C ≠ 0 := mul_ne_zero n1 n2Impl
  have powBoundInProof_3 : A ≠ 0 := by linarith
  have addLePow : (C : ℝ) ^ j ≠ 0 := (lt_of_lt_of_le one_pos hP1).ne'
  rw [Real.log_mul (by norm_num) toNNRealSubmodule, Real.log_mul n1 n2Impl, Real.log_mul powBoundInProof_3 addLePow, Real.log_pow, Real.log_pow]
  have expLeNorm : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hLinearMapEqInfLeLeft : Real.log C ≤ Θ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLogEqBy_226 : Real.log (κ * j) ≤ Θ ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < κ * j by linarith)
    have : κ * j ≤ Θ * Θ := mul_le_mul hLe_51 realInProof_170 (by linarith) (by linarith)
    nlinarith
  have hLogEqLogNonneg_122 : 0 ≤ Real.log C := Real.log_nonneg hAbsNonnegIdentity
  have hLogEqLogNonneg_124 : 0 ≤ Real.log (κ * j) := Real.log_nonneg hPowerSeriesIdentity_7
  have e1 : (j : ℝ) * Real.log C ≤ Θ * Θ := mul_le_mul realInProof_170 hLinearMapEqInfLeLeft hLogEqLogNonneg_122 (by linarith)
  have e2 : (C : ℝ) * Real.log (κ * j) ≤ Θ * Θ ^ 2 := mul_le_mul realInProof_72 hLogEqBy_226 hLogEqLogNonneg_124 (by linarith)
  have q1Impl : Θ * Θ ≤ Θ ^ 3 := by nlinarith
  have q2Impl : Θ ≤ Θ ^ 3 := by nlinarith
  have q3Impl : Θ * Θ ^ 2 = Θ ^ 3 := by ring
  have q4Impl : (2 : ℝ) ≤ Θ ^ 3 := by nlinarith
  linarith

theorem distLeMul_14 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (matrixInProof_2 κ m → ℤ)}
    (hinj : Function.Injective (matrixInProof_47 𝓔 N)) {qInProof Θ δ : ℝ} (h1 : 1 ≤ qInProof)
    (hR : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) (hΘ : 100 ≤ Θ) (realInProof_62 : (κ : ℝ) * (m + 1) ≤ 2 * Θ ^ 2)
    (logInProof_159 : Real.log (3 * qInProof) ≤ 4 * Θ ^ 3) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hLogLePow_21 : Real.log δ⁻¹ ≤ Θ ^ 2)
    (X : MixedSampleSpace → CoeffEvalCondition 𝓔 N) (hX : IsUniformLocal X) :
    ∃ u : w.A.M.F, StepCondition u (Θ ^ 8) ∧ dist u (entropyFiltration w.A.toGaussianGeometry X) ≤ δ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 2 * Θ ^ 3 := ⟨_, rfl⟩
  have hPowEqLeTrans : (100 : ℝ) ≤ Θ ^ 3 := by nlinarith
  have hσ1 : 1 ≤ σ := by rw [hσ]; linarith
  have algebraMapInProof_146 : 0 < σ := by linarith
  have hH : ArithmeticProofFramework.ResidueGeometry.H X ≤ σ ^ 2 := by
    have hb := ArtinLSeries.Filter.FloorNonnegCardIccTheory.logBound_91 hinj h1 hR X hX
    have hAlgebraMapNeZero : 0 ≤ Real.log (3 * qInProof) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) * Real.log (3 * qInProof) ≤ 2 * Θ ^ 2 * (4 * Θ ^ 3) :=
      mul_le_mul realInProof_62 logInProof_159 hAlgebraMapNeZero (by positivity)
    have e2 : σ ^ 2 = Θ * (4 * Θ ^ 5) := by rw [hσ]; ring
    have e3Impl : 2 * Θ ^ 2 * (4 * Θ ^ 3) = 8 * Θ ^ 5 := by ring
    have h5 : 0 ≤ Θ ^ 5 := by positivity
    nlinarith
  obtain ⟨y, hy, distInProof_13, -⟩ := isRatLePrimes w.bGt (Z := X) hX.1 hσ1 hδ hδ1 hH
  refine ⟨y, hy.range.mono ?_, distInProof_13⟩
  have hL : Real.log (σ / δ) = Real.log σ + Real.log δ⁻¹ := by
    rw [div_eq_mul_inv, Real.log_mul algebraMapInProof_146.ne' (inv_pos.mpr hδ).ne']
  have hLogEqLogNonneg_14 : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos algebraMapInProof_146
  have hA : 1 + Real.log (σ / δ) ≤ 3 * Θ ^ 3 := by
    rw [hL]
    have : Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
    linarith
  have h6Impl : 0 ≤ Θ ^ 6 := by positivity
  calc 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (3 * Θ ^ 3) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ = 120 * Θ ^ 6 := by rw [hσ]; ring
    _ ≤ Θ ^ 2 * Θ ^ 6 := mul_le_mul_of_nonneg_right (by nlinarith) h6Impl
    _ = Θ ^ 8 := by ring

theorem existsStepConditionDist {w : ZeroFreeHalfPlane.PairMemDomUpperData} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (matrixInProof_2 κ m → ℤ)}
    (hinj : Function.Injective (matrixInProof_47 𝓔 N)) {qInProof Θ δ : ℝ} (h1 : 1 ≤ qInProof)
    (hR : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) (hΘ : 100 ≤ Θ) (hm1 : 1 ≤ m) (hMBound_6 : (m : ℝ) ≤ Θ)
    (realInProof_62 : (κ : ℝ) * (m + 1) ≤ 2 * Θ ^ 2) (logInProof_159 : Real.log (3 * qInProof) ≤ 4 * Θ ^ 3) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hLogLePow_21 : Real.log δ⁻¹ ≤ Θ ^ 2) (v : SpecAlgebraicClosureCarrier) (X : MixedSampleSpace → CoeffEvalCondition 𝓔 N) (hX : IsUniformLocal X) :
    ∃ u : w.A.M.F, StepCondition u (Θ ^ 10) ∧ dist u ((famInProof (w := w) m v (matrixInProof_47 𝓔 N)).Y X) ≤ δ := by
  have hAStrictBound : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 2 * Θ ^ 3 := ⟨_, rfl⟩
  have hPowEqLeTrans : (100 : ℝ) ≤ Θ ^ 3 := by nlinarith
  have hσ1 : 1 ≤ σ := by rw [hσ]; linarith
  have algebraMapInProof_146 : 0 < σ := by linarith
  have hPowIdentity_13 : (κ : ℝ) * (m + 1) * Real.log (3 * qInProof) ≤ σ ^ 2 := by
    have hAlgebraMapNeZero : 0 ≤ Real.log (3 * qInProof) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) * Real.log (3 * qInProof) ≤ 2 * Θ ^ 2 * (4 * Θ ^ 3) :=
      mul_le_mul realInProof_62 logInProof_159 hAlgebraMapNeZero (by positivity)
    have e2 : σ ^ 2 = Θ * (4 * Θ ^ 5) := by rw [hσ]; ring
    have e3Impl : 2 * Θ ^ 2 * (4 * Θ ^ 3) = 8 * Θ ^ 5 := by ring
    have h5 : 0 ≤ Θ ^ 5 := by positivity
    nlinarith
  have hValueNonneg : 0 < δ / m := div_pos hδ hm0
  have hMinLeLeftIdentity_3 : δ / m ≤ 1 := (div_le_one hm0).mpr (by linarith)
  have h := ArtinLSeries.BelowInProof.coeffConditionFam_2 (w := w) hinj h1 hR v 1 hσ1 hPowIdentity_13 hValueNonneg hMinLeLeftIdentity_3
  obtain ⟨u, hu, hd⟩ := h X hX
  have hL : Real.log (σ / (δ / m)) = Real.log σ + Real.log m + Real.log δ⁻¹ := by
    rw [div_div_eq_mul_div, div_eq_mul_inv, Real.log_mul (mul_pos algebraMapInProof_146 hm0).ne' (inv_pos.mpr hδ).ne',
      Real.log_mul algebraMapInProof_146.ne' hm0.ne']
  have hLogEqLogNonneg_14 : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos algebraMapInProof_146
  have hlm : Real.log m ≤ m - 1 := Real.log_le_sub_one_of_pos hm0
  have hA : 1 + Real.log (σ / (δ / m)) ≤ 3 * Θ ^ 3 := by
    rw [hL]
    have : Θ + Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
    linarith
  have hr : ((1 : ℝ≥0) : ℝ) * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / (δ / m))))) ≤ Θ ^ 10 := by
    rw [NNReal.coe_one, one_mul]
    have k1Impl : 20 * σ * (1 + Real.log (σ / (δ / m))) ≤ 20 * σ * (3 * Θ ^ 3) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have hA0Impl : 0 ≤ 20 * σ * (1 + Real.log (σ / (δ / m))) := by
      have : 0 ≤ Real.log (σ / (δ / m)) := by
        rw [hL]
        have a1 : 0 ≤ Real.log σ := Real.log_nonneg hσ1
        have a2 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hAStrictBound
        have a3 : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg (one_le_inv₀ hδ |>.mpr hδ1)
        linarith
      positivity
    have k2Impl : (m : ℝ) * (20 * σ * (1 + Real.log (σ / (δ / m)))) ≤ Θ * (20 * σ * (3 * Θ ^ 3)) :=
      mul_le_mul hMBound_6 k1Impl hA0Impl (by linarith)
    have k3 : Θ * (20 * σ * (3 * Θ ^ 3)) = 120 * Θ ^ 7 := by rw [hσ]; ring
    have h7 : 0 ≤ Θ ^ 7 := by positivity
    have k4 : 120 * Θ ^ 7 ≤ Θ ^ 10 := by
      have subNeZero : Θ ^ 10 = Θ ^ 3 * Θ ^ 7 := by ring
      have h120 : (120 : ℝ) ≤ Θ ^ 3 := by nlinarith
      rw [subNeZero]; exact mul_le_mul_of_nonneg_right h120 h7
    linarith
  refine ⟨u, hu.mono hr, ?_⟩
  change dist u ((1 : ℝ≥0) • (famInProof (w := w) m v (matrixInProof_47 𝓔 N)).Y X) ≤ ((1 : ℝ≥0) : ℝ) * ((m : ℝ) * (δ / m)) at hd
  have e : (m : ℝ) * (δ / m) = δ := by field_simp
  rw [one_smul, NNReal.coe_one, one_mul, e] at hd
  exact hd

end ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2.DivDivEqMulDivOneLeInvTheory

