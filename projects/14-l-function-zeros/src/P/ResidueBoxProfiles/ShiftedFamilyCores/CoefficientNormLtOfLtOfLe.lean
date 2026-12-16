module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.CorePrimes
public import P.ResidueBoxProfiles.ShiftedFamilyCores.LogLePow
public import P.ResidueBoxProfiles.ShiftedFamilyCores.LogEqExp
public import P.ResidueBoxProfiles.ShiftedFamilyCores.RationalPoint
public import P.RationalPointApproximation.RationalPointSteps.RationalPointFamZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.DivLeDivIffNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies ArtinLSeries.ShiftedCoefficientFamilies.SysCoreTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem coefficientNormLtOfLtOfLe {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0)
    (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (g α)) (differentiableOnEqExp : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : MixedSampleSpace → ∀ α, ZMod (Q' α)) (A : MixedSampleSpace → ∀ α, ZMod (Q α)) (eqvInProof_52 : IsUniformLocal (pairVariables X A)) :
    w.IsHomogeneousSubalgebraCondition (zModLift v ρ₀ (famZMod_11 ρ₀ J) (pairVariables X A)) (2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ((2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ^ 9 / 10 ^ 9) (2 / sc.T) := by
  have coefficientNormInProof_3 : (10 : ℝ) ^ 5000 ≤ sc.T := hscImpl.1
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity) coefficientNormInProof_3
  set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with mvPowerSeriesSlice
  have ha0 : 0 < a := Real.rpow_pos_of_pos hT0Impl _
  have haTImpl : a ^ 1000 = sc.T := by
    rw [mvPowerSeriesSlice, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hb : sc.T ^ (1 / 100 : ℝ) = a ^ 10 := by
    rw [mvPowerSeriesSlice, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hPowIdentity_35 : 10 ^ 5 ≤ a := by
    by_contra hlt
    push_neg at hlt
    have h : a ^ 1000 < (10 ^ 5) ^ 1000 := pow_lt_pow_left₀ hlt ha0.le (by norm_num)
    rw [haTImpl, ← pow_mul] at h
    exact absurd coefficientNormInProof_3 (not_le.2 h)
  clear coefficientNormInProof_3
  have ha1Impl : 1 ≤ a := le_trans (by norm_num) hPowIdentity_35
  have hIndepGt : a ^ 1000 ≤ sc.G := by rw [haTImpl]; exact sc.maxBound
  have hG1Impl : 1 ≤ sc.G := le_trans (one_le_pow₀ ha1Impl) hIndepGt
  have kInProof : (0 : ℝ) ≤ ρ₀ := ρ₀.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hLamBound_4 : (r : ℝ) + ρ₀ ≤ a := hρ
  obtain ⟨-, hDn⟩ := AddSqExistsInfinitePrimesTheory.logBound_212 (K := (r : ℝ) + ρ₀) hPowIdentity_35 hIndepGt (by positivity) hr0 (by linarith) hLamBound_4
  have idealAbsNorm_16 := DivInvEqMulLogDivTheory.logLePow_51 hPowIdentity_35 hIndepGt hr0 kInProof hLamBound_4
  rw [hb]
  set S₁ : ℝ := 2 * a ^ 10 * sc.G with hS₁
  have hPowEqBy_301 : a ^ 10 ≤ S₁ := by
    have h := mul_le_mul_of_nonneg_left hG1Impl (pow_nonneg ha0.le 10)
    rw [hS₁]
    nlinarith [pow_nonneg ha0.le 10]
  have h10Impl : (10 : ℝ) ^ 50 ≤ a ^ 10 := by
    calc (10 : ℝ) ^ 50 = (10 ^ 5) ^ 10 := by norm_num
      _ ≤ a ^ 10 := pow_le_pow_left₀ (by norm_num) hPowIdentity_35 10
  have hS1 : 10 ^ 9 ≤ S₁ := le_trans (by norm_num) (le_trans h10Impl hPowEqBy_301)
  have extInProof_4 : 1 ≤ S₁ := le_trans (by norm_num) hS1
  have hS0 : 0 < S₁ := by linarith
  obtain ⟨ω, hω⟩ := AddSqExistsInfinitePrimesTheory.lBound_5 ((S₁ ^ 9) ^ 140)
  have hAddLeFoldl : ElimBoundHRData (S₁ ^ 9) S₁ S₁⁻¹ :=
    { hPowLeS := le_trans (by norm_num) (le_trans hS1 (le_self_pow₀ extInProof_4 (by norm_num)))
      hPowBound_6 := hS1
      hSBound := le_self_pow₀ extInProof_4 (by norm_num)
      hPowLeS_2 := pow_le_pow_right₀ extInProof_4 (by norm_num)
      hLe_9 := by rw [one_div]
      hOneBound := inv_le_one_of_one_le₀ extInProof_4
      elimBound := ⟨ω, hω⟩ }
  have hH : Real.log (∏ α, (Q α : ℝ)) ≤ a ^ 2 := by
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Φ × Fin (r + 1), a := Finset.sum_le_sum fun α _ => differentiableOnEqExp α
      _ = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * a := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ a * a := mul_le_mul_of_nonneg_right hnm ha0.le
      _ = a ^ 2 := by ring
  have hRatEqDivLeOne : RationalPointInProof (famZMod_11 ρ₀ J) (a ^ 10 * sc.G) (a ^ 10 * sc.G ^ 2) (1 / sc.T) := by
    have h := HinnerLengthToListTheory.rationalPoint_4 hscImpl ρ₀ hρ J hnm
    rw [hb] at h
    exact h
  have haS : a ≤ S₁ := le_trans (le_self_pow₀ ha1Impl (by norm_num)) hPowEqBy_301
  have hLogBound_44 : 0 ≤ Real.log (S₁ ^ 9) := Real.log_nonneg (one_le_pow₀ extInProof_4)
  have hD : a ^ 10 * sc.G ^ 2 + (r + 1) * S₁ ^ 6 * Real.log (S₁ ^ 9) ≤ S₁ ^ 9 / 10 ^ 9 := by
    have h1 : (r + 1) * S₁ ^ 6 * Real.log (S₁ ^ 9) ≤ (r + 2) * S₁ ^ 6 * Real.log (S₁ ^ 9) := by
      have : 0 ≤ S₁ ^ 6 * Real.log (S₁ ^ 9) := mul_nonneg (by positivity) hLogBound_44
      nlinarith
    linarith
  have logHeightLeNum := LengthToListLengthMapTheory.rationalPointFamZMod_3 (q' := Q') hAddLeFoldl v ρ₀ (by linarith) ha1Impl haS hH idealAbsNorm_16 hD hRatEqDivLeOne
  have happ := logHeightLeNum (pairVariables X A) eqvInProof_52
  refine ZeroFreeHalfPlane.PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono _ happ idealAbsNorm_16 hD ?_
  have hcoefImpl : 2 * ((r : ℝ) + ρ₀) + r + 1 ≤ 4 * a := by linarith
  have h4 : 4 * a * sc.T ≤ S₁ := by
    rw [← haTImpl, hS₁]
    have h9Impl : (2 : ℝ) ≤ a ^ 9 := le_trans (by linarith) (le_self_pow₀ ha1Impl (by norm_num))
    have e : 2 * a ^ 10 * a ^ 1000 = (2 * a ^ 9) * (a * a ^ 1000) := by ring
    have hA : 0 ≤ a * a ^ 1000 := by positivity
    have h5 : 4 * a * a ^ 1000 ≤ 2 * a ^ 10 * a ^ 1000 := by
      rw [e]
      nlinarith
    have h6Impl : 2 * a ^ 10 * a ^ 1000 ≤ 2 * a ^ 10 * sc.G := mul_le_mul_of_nonneg_left hIndepGt (by positivity)
    linarith
  have h7 : (2 * ((r : ℝ) + ρ₀) + r + 1) * S₁⁻¹ ≤ 1 / sc.T := by
    have h8Impl : (2 * ((r : ℝ) + ρ₀) + r + 1) * S₁⁻¹ ≤ 4 * a * S₁⁻¹ :=
      mul_le_mul_of_nonneg_right hcoefImpl (inv_nonneg.2 hS0.le)
    have h9Impl : 4 * a * S₁⁻¹ ≤ 1 / sc.T := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hS0 hT0Impl]
      linarith
    linarith
  have e2 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
  rw [e2]
  linarith

end ArtinLSeries.ShiftedCoefficientFamilies.DivLeDivIffNeZeroTheory
