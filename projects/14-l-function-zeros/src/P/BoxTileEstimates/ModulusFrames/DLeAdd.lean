module
public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.BoxTileEstimates.ModulusFrames.ParWidthFactorialBoundTestData
import P.GaloisPrimeEstimates.ScaleParameters.DistHS

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.SqrtFrameTheory.SqrtPosOneDivLeOneDivOfLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries

theorem logBound_9 {T β z : ℝ} (hT : 100 ≤ T) (hβ : T ^ 35 ≤ β) (hz : 0 < z) (hzT : z ≤ T) :
    2 * 10 ^ 8 * (4 * T ^ 2) ^ 5 * Real.log ((β * T) ^ 2) ≤ β / z := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hPowEqBy_464 : T ≤ T ^ 35 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 35 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hPowBound_72 : T ≤ β := hPowEqBy_464.trans hβ
  have filterInProof_54 : 0 < β := by linarith
  set s := Real.sqrt β with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr filterInProof_54
  have hss : s ^ 2 = β := Real.sq_sqrt filterInProof_54.le
  have hLogBound_52 : Real.log β = 2 * Real.log s := by
    rw [← hss, Real.log_pow]; push_cast; ring
  have logInProof_155 : Real.log s ≤ s := by
    have := Real.log_le_sub_one_of_pos hs0
    linarith
  have hLogIdentity_32 : Real.log (β * T) ≤ 2 * Real.log β := by
    have h1 : Real.log (β * T) ≤ Real.log (β * β) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hPowBound_72 filterInProof_54.le)
    rw [Real.log_mul filterInProof_54.ne' filterInProof_54.ne'] at h1
    linarith
  have differentiableOnEqExp : Real.log ((β * T) ^ 2) ≤ 8 * s := by
    rw [Real.log_pow]
    push_cast
    linarith
  have hPowEqBy_139 : (10 : ℝ) ^ 26 ≤ T ^ 13 := by
    calc (10 : ℝ) ^ 26 = 100 ^ 13 := by norm_num
      _ ≤ T ^ 13 := pow_le_pow_left₀ (by norm_num) hT 13
  have hK : 16384 * 10 ^ 8 * T ^ 11 ≤ s := by
    have h2 : (16384 * 10 ^ 8 * T ^ 11) ^ 2 ≤ β := by
      have e : (16384 * 10 ^ 8 * T ^ 11 : ℝ) ^ 2 = 16384 ^ 2 * 10 ^ 16 * T ^ 22 := by ring
      have e2 : T ^ 35 = T ^ 13 * T ^ 22 := by ring
      have hPowEqLeTrans_25 : 0 ≤ T ^ 22 := by positivity
      rw [e]
      nlinarith
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (by positivity)] at h3
  rw [le_div_iff₀ hz]
  have e4 : (4 * T ^ 2) ^ 5 = 1024 * T ^ 10 := by ring
  rw [e4]
  have hExpBound_10 : 0 ≤ T ^ 10 := by positivity
  calc 2 * 10 ^ 8 * (1024 * T ^ 10) * Real.log ((β * T) ^ 2) * z
      ≤ 2 * 10 ^ 8 * (1024 * T ^ 10) * (8 * s) * T := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity)) hzT hz.le (by positivity)
    _ = (16384 * 10 ^ 8 * T ^ 11) * s := by ring
    _ ≤ s * s := mul_le_mul_of_nonneg_right hK hs0.le
    _ = β := by rw [← hss]; ring

theorem dLeAdd_2 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (S z : ℝ),
    SubmoduleSubmoduleConditionCondition c sc g S z → ∀ (M : ℝ), 1 ≤ M → ∀ {Γ : Type} [Fintype Γ] (Z : MixedSampleSpace → Γ), IsUniformLocal Z →
    ∀ (x : w.A.M.F) (R D o : ℝ), w.IsHomogeneousSubalgebraCondition x R D o → R ≤ 4 * sc.T ^ 2 → D ≤ 2 * g.β * sc.T →
      w.IsHomogeneousSubalgebraCondition (projFixedByStabilizer Z x) (R + 1 / (2 * sc.T)) (D + M * g.β / z) (o + 1 / sc.T) := by
  refine ⟨280, fun c hc w sc g S z hm M hM Γ _ Z hZImpl x R D o hx hR hD => ?_⟩
  obtain ⟨⟨-, -⟩, -, -, hPowBound_72, -, hΛ, -⟩ := hm.logBound
  have hT := sc.tEqLeSelfPowLe
  have hz := hm.hOneLeZ
  have hCoeffMemS := hm.mulLeDim
  have hSc := hm.hPowBound_19
  have filterInProof_54 := g.hValuePos
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have logInProof_164 : (10 : ℝ) ^ 10 ≤ sc.T := by
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ S ^ c := pow_le_pow_left₀ (by norm_num) (by linarith) c
      _ ≤ sc.T := hSc
  have hPowEqLeTrans_116 : sc.T ^ 35 ≤ g.β := le_trans (pow_le_pow_right₀ coefficientNormInProof (by omega)) hPowBound_72
  have hPowLeH_2 : sc.T ^ 15 ≤ g.β := le_trans (pow_le_pow_right₀ coefficientNormInProof (by omega)) hPowBound_72
  have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hPowLeH_2
  have logInProof_149 : 2 ≤ g.β * sc.T := by nlinarith
  have hr : ArtinLSeries.FamilyOperations.OneDivLeOneDivOfLeCoeNonnegTheory.ParWidthFactorialBoundTestData ((g.β * sc.T) ^ 2) (4 * sc.T ^ 2) 1 := by
    refine ⟨by nlinarith, ?_, ?_, le_refl _, ⟨sc.ω, ?_⟩⟩
    · have depCondition_6 : 0 ≤ sc.T ^ 14 := by positivity
      have hb : 65536 * sc.T ^ 14 ≤ g.β   := by
        calc 65536 * sc.T ^ 14 ≤ sc.T     * sc.T ^ 14 := by
              apply mul_le_mul_of_nonneg_right _ depCondition_6; linarith
          _ = sc.T ^ 15 := by ring
          _ ≤ g.β := hPowLeH_2
      have e1 : (4 * sc.T ^ 2) ^ 8 = (65536 * sc.T ^ 14) * sc.T ^ 2 := by ring
      have e2 : (g.β * sc.T) ^ 2 = (g.β   * g.β) * sc.T ^ 2 := by ring
      rw [e1, e2]
      apply mul_le_mul_of_nonneg_right    _ (by positivity)
      nlinarith
    · rw [div_le_one (by positivity)]
      nlinarith
    · rw [← pow_mul]
      exact le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hΛ
  have hη : 1 / (8 * (4 * sc.T ^ 2)) ≤ 1 / (2 * sc.T) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hOneBound_22 : 1 / (2 * sc.T) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hP := ArtinLSeries.FamilyOperations.OneDivLeOneDivOfLeCoeNonnegTheory.logInProof_76 hr hx hR (by nlinarith) hZImpl.1 hη hOneBound_22
  have hST : S ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hSc
  have hMaxEqPowLePowLeft := logBound_9 hT hPowEqLeTrans_116 (by linarith) (by linarith : z ≤ sc.T)
  have cardInProof_128 : g.β / z ≤ M * g.β / z := by
    apply div_le_div_of_nonneg_right _ (by linarith)
    nlinarith
  have e3Impl : 2 * (1 / (2 * sc.T)) = 1 / sc.T := by
    field_simp
  refine PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono _ hP le_rfl (by linarith) (by linarith)

end ArtinLSeries.SqrtFrameTheory.SqrtPosOneDivLeOneDivOfLeTheory
