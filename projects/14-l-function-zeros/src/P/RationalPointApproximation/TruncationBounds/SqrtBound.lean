module

public import P.BinaryFormInterpolation.NodePolynomials.NodePolynomial
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.StepConst
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.LimUnderLeMatrix
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms RadialMetricAction

theorem sqrtBound_10 {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInterpolation.NodeInjInjectiveNodeData A k) {ϱ : ℝ} (hLamBound_3 : ∀ v, radius (F.E.z v) ≤ ϱ) :
    F.endInProof ≤ (k * ϱ - radius (F.E.saturatedFiltration.fiber ((1 : ℚ), 0))) * radius (F.E.saturatedFiltration.fiber ((1 : ℚ), 0)) +
      (k * ϱ - radius (F.E.saturatedFiltration.fiber ((1 : ℚ), 0))) ^ 2 / (2 * k) := by
  have hk2Impl : (2 : ℝ) ≤ k := by exact_mod_cast F.two_le
  have hkInProof : (0 : ℝ) < k := by linarith
  have hSLeUniv : ∀ s : ℚ, radius (F.E.saturatedFiltration.fiber (s, 1)) = radius (F.E.saturatedFiltration.fiber ((1 : ℚ), 0)) := fun s => by
    rw [F.E.saturatedFiltration.oneMulSqrtSqEq (p := (s, 1)) (by simp), F.E.saturatedFiltration.oneMulSqrtSqEq (p := ((1 : ℚ), 0)) (by simp)]
  have hPowIdentityIdentity_2 : F.E.saturatedFiltration.limUnderCofinite F.E.saturatedFiltration = radius (F.E.saturatedFiltration.fiber ((1 : ℚ), 0)) ^ 2 :=
    F.E.saturatedFiltration.powIdentity_8 (p := ((1 : ℚ), 0)) (by simp)
  set η' := radius (F.E.saturatedFiltration.fiber ((1 : ℚ), 0)) with existsCongr
  have hValueNonneg_21 : 0 ≤ η' := valueNonneg _
  have hz0Impl : ∀ v, 0 ≤ radius (F.E.z v) := fun v => valueNonneg _
  have hip : ∀ v, conePairing (F.E.z v) (F.E.saturatedFiltration.fiber ((F.node v : ℚ), 1)) ≤ ϱ * η' := fun v => by
    refine (le_abs_self _).trans ((matrixLeMul _ _).trans ?_)
    rw [hSLeUniv]
    exact mul_le_mul_of_nonneg_right (hLamBound_3 v) hValueNonneg_21
  have hsq : ∀ v, radius (F.E.z v) ^ 2 ≤ ϱ ^ 2 := fun v => pow_le_pow_left₀ (hz0Impl v) (hLamBound_3 v) 2
  have hs1 : ∑ v, conePairing (F.E.z v) (F.E.saturatedFiltration.fiber ((F.node v : ℚ), 1)) ≤ k * (ϱ * η') := by
    refine (Finset.sum_le_sum fun v _ => hip v).trans ?_
    simp
  have hs2Impl : ∑ v, radius (F.E.z v) ^ 2 ≤ k * ϱ ^ 2 := by
    refine (Finset.sum_le_sum fun v _ => hsq v).trans ?_
    simp
  have hc : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one hkInProof]
    linarith
  have t1 := mul_le_mul_of_nonneg_left hs1 hc
  have t2 : 1 / 2 * ∑ v, radius (F.E.z v) ^ 2 ≤ 1 / 2 * (k * ϱ ^ 2) := by linarith
  have hidImpl : (1 - 1 / (k : ℝ)) * (k * (ϱ * η')) - (1 - 1 / (2 * k : ℝ)) * η' ^ 2 + 1 / 2 * (k * ϱ ^ 2) =
      (k * ϱ - η') * η' + (k * ϱ - η') ^ 2 / (2 * k) := by
    field_simp
    ring
  simp only [NodeInterpolation.NodeInjInjectiveNodeData.endInProof]
  rw [hPowIdentityIdentity_2]
  linarith

theorem sqrtBound_17 {k lam P P' E₁ E₂ K η' : ℝ} (hk : 1 ≤ k) (hlam : 0 ≤ lam) (hP' : 3 / 4 * P ≤ P') (logHeightInProof_11 : P' ≤ P)
    (hCoeffMemExpBound : 0 ≤ E₁) (monicInProof_35 : 0 ≤ E₂) (hValueNonneg_21 : 0 ≤ η') (hKBound_6 : η' ≤ K) (hK : K ≤ lam * P + E₁) (hη : lam * P' - E₂ ≤ η') :
    (K - η') * η' + (K - η') ^ 2 / (2 * k) ≤
      lam ^ 2 * ((P - P') * P' + (P - P') ^ 2 / (2 * k)) + 4 * (E₁ + E₂) * (lam * P + E₁ + E₂) := by
  have hP0 : 0 ≤ P := by linarith
  have hPolynomialDistinct : 0 ≤ P' := by linarith
  have hValueNonneg_30 : 0 ≤ lam * P := mul_nonneg hlam hP0
  have hk0Impl : 0 < 2 * k := by linarith
  have hMatrixIdentity_3 : (2 * k) ≠ 0 := hk0Impl.ne'
  set E := E₁ + E₂ with hE
  have hE0 : 0 ≤ E := by linarith
  have hOneBound_24 : 0 ≤ lam ^ 2 * ((P - P') * P' + (P - P') ^ 2 / (2 * k)) :=
    mul_nonneg (sq_nonneg lam) (add_nonneg (mul_nonneg (by linarith) hPolynomialDistinct) (div_nonneg (sq_nonneg _) hk0Impl.le))
  have numInProof_6 : 0 ≤ E * (lam * P + E₁ + E₂) := mul_nonneg hE0 (by linarith)
  by_cases hExpBound_9 : lam * P + E₁ ≤ 2 * (lam * P' - E₂)
  · set m := lam * P' - E₂ with hm
    have hm0 : 0 ≤ m := by linarith
    have hExpBound_11 : K ≤ 2 * m := hK.trans hExpBound_9
    have h1 : (η' - m) * (K - η' - m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h2 : 0 ≤ (η' - m) * (2 * K - η' - m) / (2 * k) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hk0Impl.le
    have key : (K - η') * η' + (K - η') ^ 2 / (2 * k) - ((K - m) * m + (K - m) ^ 2 / (2 * k)) =
        (η' - m) * (K - η' - m) - (η' - m) * (2 * K - η' - m) / (2 * k) := by
      field_simp
      ring
    have s1 : (K - η') * η' + (K - η') ^ 2 / (2 * k) ≤ (K - m) * m + (K - m) ^ 2 / (2 * k) := by linarith
    set D₀ := lam * (P - P') + E with hFactorialIdentity
    have hd0Impl : 0 ≤ K - m := by linarith
    have hDBound : K - m ≤ D₀ := by linarith
    have s2 : (K - m) * m ≤ D₀ * m := mul_le_mul_of_nonneg_right hDBound hm0
    have s3Impl : (K - m) ^ 2 / (2 * k) ≤ D₀ ^ 2 / (2 * k) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hd0Impl hDBound 2) hk0Impl.le
    have hD0 : 0 ≤ D₀ := hd0Impl.trans hDBound
    have s4Impl : D₀ * m ≤ D₀ * (lam * P') := mul_le_mul_of_nonneg_left (by linarith) hD0
    have hx : 0 ≤ 2 * (lam * (P - P')) * E + E ^ 2 :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hlam (by linarith))) hE0) (sq_nonneg E)
    have cardGt : D₀ ^ 2 / (2 * k) =
        (lam * (P - P')) ^ 2 / (2 * k) + (2 * (lam * (P - P')) * E + E ^ 2) / (2 * k) := by
      rw [hFactorialIdentity]; ring
    have synthInstanceCheckSynthOrder : (2 * (lam * (P - P')) * E + E ^ 2) / (2 * k) ≤ (2 * (lam * (P - P')) * E + E ^ 2) / 2 :=
      div_le_div_of_nonneg_left hx (by norm_num) (by linarith)
    have valuationSubringMembership : (lam * (P - P')) ^ 2 / (2 * k) = lam ^ 2 * ((P - P') ^ 2 / (2 * k)) := by ring
    have hLamIdentity_5 : D₀ * (lam * P') = lam ^ 2 * ((P - P') * P') + E * (lam * P') := by rw [hFactorialIdentity]; ring
    have hLamEqBy_2 : E * (lam * P') + (2 * (lam * (P - P')) * E + E ^ 2) / 2 ≤ E * (lam * P + E₁ + E₂) := by
      have : E ^ 2 = E * E := sq E
      nlinarith
    have hLamIdentity_54 : lam ^ 2 * ((P - P') * P' + (P - P') ^ 2 / (2 * k)) =
        lam ^ 2 * ((P - P') * P') + lam ^ 2 * ((P - P') ^ 2 / (2 * k)) := by ring
    linarith
  · push_neg at hExpBound_9
    have hLamEqMulLeMulOfNonnegLeft : lam * (3 / 4 * P) ≤ lam * P' := mul_le_mul_of_nonneg_left hP' hlam
    have extInProof_14 : K ≤ 4 * E := by linarith
    have hK0 : 0 ≤ K := hValueNonneg_21.trans hKBound_6
    have t1 : (K - η') ^ 2 / (2 * k) ≤ (K - η') ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
    have t2 : (K - η') * η' + (K - η') ^ 2 / 2 ≤ K ^ 2 / 2 := by nlinarith
    have t3Impl : K ^ 2 ≤ 4 * E * (lam * P + E₁ + E₂) := by nlinarith
    nlinarith

end ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition
