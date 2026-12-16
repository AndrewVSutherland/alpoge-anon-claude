module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ToExt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.ToExtSuffixConsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalResolutionData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existsLocalResolutionDataNeZero : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m q : ℕ) [NeZero q] (a : MeasurableBddAboveCarrier L) (X : MixedSampleSpace → expIdentity E.w.D q), E.MatrixPosCardBitsData m a q → IsUniformLocal X →
      subringPadicAlgCl E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (E.ℛ.fractionRingAlgebraMap a q X) := by
  refine ⟨44, fun E hE m q _ a X hF hX => ?_⟩
  obtain ⟨hcR, hPowLePowIffLeft, -⟩ := hE
  obtain ⟨hm1, hmn, realInProof_34, hdiscInProof_2, hAdm⟩ := hF
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) ≤ E.Z := le_trans zero_le_one hZ1
  have hZT : E.Z ^ 12 ≤ E.sc.T := (pow_le_pow_right₀ hZ1 (by norm_num)).trans hPowLePowIffLeft
  have primeFactorsInProof_6 : lamInProof E.w E.sc E.matrixInProof_11 E.B m a := ⟨hm1, hmn, E.g, E.logBound, E.hMulLeB, hdiscInProof_2⟩
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card E.w.D)).le
    have hP2 : (2 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by
      have h5 := E.mBound
      exact_mod_cast (by omega : 2 ≤ (E.p.1.P : ℕ))
    calc (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := h2
      _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_left₀ (by norm_num) hP2 _
      _ ≤ E.Z := E.pow_le
  have hsq : Real.sqrt E.Z ≤ E.Z :=
    (Real.sqrt_le_sqrt (by nlinarith : E.Z ≤ E.Z ^ 2)).trans_eq (Real.sqrt_sq hZ0)
  have hPowEqLeTrans_7 : E.Z ^ 3 ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have hs : 0 ≤ E.sc.T ^ (1 / 4 : ℝ) := Real.rpow_nonneg hT0Impl.le _
    have h4 : (E.sc.T ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = E.sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
      norm_num
    rw [← pow_le_pow_iff_left₀ (pow_nonneg hZ0 3) hs (by norm_num : (4 : ℕ) ≠ 0), h4, ← pow_mul]
    exact hZT
  have hm : (Fintype.card E.w.D : ℝ) * m * Real.log E.sc.Y ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have hMaxBound_2 : 0 ≤ (Fintype.card E.w.D : ℝ) * m := by positivity
    calc (Fintype.card E.w.D : ℝ) * m * Real.log E.sc.Y ≤ (Fintype.card E.w.D : ℝ) * m * E.Z :=
          mul_le_mul_of_nonneg_left (E.hLogLeSqrt.trans hsq) hMaxBound_2
      _ ≤ E.Z * E.Z * E.Z := mul_le_mul (mul_le_mul hD realInProof_34 (by positivity) hZ0) le_rfl hZ0 (mul_nonneg hZ0 hZ0)
      _ = E.Z ^ 3 := by ring
      _ ≤ E.sc.T ^ (1 / 4 : ℝ) := hPowEqLeTrans_7
  obtain ⟨z', hz', hd⟩ := QuantitativeNeZeroSubmoduleDepthData.toExtExp E.ℛ (le_trans (by norm_num) hcR) primeFactorsInProof_6 hAdm hX hm (le_trans (by norm_num) hcR)
  refine ⟨z', hz', hd.trans ?_⟩
  have he : E.sc.e ≤ (E.sc.T ^ 6)⁻¹ :=
    E.logBound.1.1.1.trans (inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
  have hValueNonneg_40 : E.sc.e * E.sc.T ^ 6 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right he (pow_pos hT0Impl 6).le
    rwa [inv_mul_cancel₀ (pow_ne_zero _ hT0Impl.ne')] at h
  have h1 : E.sc.e * E.sc.T ^ 5 * 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ E.sc.T by linarith [E.sc.tEqLeSelfPowLe])
      (mul_nonneg E.sc.valuePos.le (pow_pos hT0Impl 5).le)
    calc E.sc.e * E.sc.T ^ 5 * 2 ≤ E.sc.e * E.sc.T ^ 5 * E.sc.T := h
      _ = E.sc.e * E.sc.T ^ 6 := by ring
      _ ≤ 1 := hValueNonneg_40
  set u : ℝ := E.sc.T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hT0Impl.le _
  have hPowIdentity_10 : u ^ 4 = E.sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hPowEqBy_662 : E.Z ^ 11 ≤ u := by
    rw [← pow_le_pow_iff_left₀ (pow_nonneg hZ0 11) hu0 (by norm_num : (4 : ℕ) ≠ 0), hPowIdentity_10, ← pow_mul]
    exact hPowLePowIffLeft
  have hfac : (2 : ℝ) * (Nat.factorial 21 : ℝ) ≤ u :=
    le_trans (by norm_num [Nat.factorial]) ((pow_le_pow_left₀ (by norm_num) E.hZBound 11).trans hPowEqBy_662)
  have h2 : 2 * u ^ 20 ≤ Real.exp u := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp u hu0 21)
    rw [le_div_iff₀ (by positivity)]
    calc 2 * u ^ 20 * (Nat.factorial 21 : ℝ) = (2 * (Nat.factorial 21 : ℝ)) * u ^ 20 := by ring
      _ ≤ u * u ^ 20 := mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = u ^ 21 := by ring
  have hx : Real.exp (-u) * E.sc.T ^ 5 * 2 ≤ 1 := by
    have coefficientNormInProof_3 : E.sc.T ^ 5 = u ^ 20 := by rw [← hPowIdentity_10]; ring
    rw [coefficientNormInProof_3, Real.exp_neg, mul_assoc, inv_mul_le_iff₀ (Real.exp_pos u), mul_one]
    linarith
  rw [← one_div, le_div_iff₀ (pow_pos hT0Impl 3)]
  linarith

end ArtinLSeries.ToExtSuffixConsTheory

end
