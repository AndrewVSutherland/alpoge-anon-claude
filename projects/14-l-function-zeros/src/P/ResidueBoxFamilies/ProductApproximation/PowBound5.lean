module

public import P.ResidueBoxFamilies.RampProfiles.OrderReductionHypotheses3
public import P.ResidueBoxFamilies.ProductApproximation.SwapElim
public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.ProductApproximation.SqrtBound
public import P.ResidueBoxFamilies.ProductApproximation.PowBound4
public import P.ResidueBoxFamilies.ProductApproximation.ArtinLSeriesEqLog
public import P.ResidueBoxFamilies.ProductApproximation.Matrix2
public import P.ResidueBoxFamilies.RampProfiles.OfApplyIdentity
public import P.GaloisPrimeEstimates.ScaleParameters.CardBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NEqSqrtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RampProfiles

open Classical

set_option maxHeartbeats 800000 in
theorem powBoundInProof_339 : ∀ (c₀ : ℕ) (CA : ℝ), ∃ (naturalInProof_34 : ℕ) (C : ℝ), 2 ≤ C ∧ CA ≤ C ∧ ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (N' eq eq₂ q₃ : ℕ) (k₀ : ℤ) (a b : σ → MatrixInProof) (D R o e U δ δ₁ subringInProof_5 neZeroSubring em : ℝ),
    OrderReductionHypotheses ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ subringInProof_5 neZeroSubring em →
    ∀ q' : σ → ℕ, (∀ i, q' i = 2 ^ (5 * sc.n)) →
    ∀ R₀ D₀ finiteIndexInProof_14 ε : ℝ,
      R₀ = 10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T →
      D₀ = N' * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2) → finiteIndexInProof_14 = Real.sqrt N' * o + 1 / sc.T → ε = e + 2 / sc.T →
    (1 ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) + o ∧ R ≤ sc.T ∧ (N' : ℝ) ≤ sc.T ∧
        N' * D ≤ (h * sc.T) ^ 2 / 10 ^ 9 ∧ R ^ 2 ≤ N') ∧
      (1 ≤ R₀ ∧ R₀ ≤ sc.T ∧ 0 ≤ D₀ ∧ D₀ ≤ h * sc.T ∧ 0 ≤ finiteIndexInProof_14 ∧ finiteIndexInProof_14 ≤ ((2 * Θ) ^ 10)⁻¹ ∧ 0 ≤ ε ∧ ε ≤ 1) ∧
      2 * R₀ + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T ≤ sc.T ∧ 1 ≤ h * sc.T ∧
      D₀ - N' * ∑ i : σ, rangeIoi_8 sc.n (matrixOfApply_5 h η a (Sum.inr i)) *
          (Real.log (elimInProof_64 σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i)) - Real.log (q' i) - (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * h * (20 * ε * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2)) ≤ (h * sc.T) ^ 2 / 10 ^ 9 ∧
      2 * N' * ∑ i : σ, Real.log (elimInProof_64 σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i)) ≤ subringInProof_5 ∧
      Real.sqrt N' * (e * Real.sqrt (Fintype.card σ)) + Real.sqrt (∑ _k : (σ ⊕ σ) × Fin N', (2 / sc.T) ^ 2) ≤
        ε * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) ∧
      D₀ - N' * ∑ i : σ, rangeIoi_8 sc.n (matrixOfApply_5 h η a (Sum.inr i)) *
          (Real.log (elimInProof_64 σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i)) - Real.log (q' i) - (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * h * (20 * ε * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2)) +
        sc.T ^ 6 * Real.log ((h * sc.T) ^ 2) ≤
        N' * (D - h * (∑ α, MatrixInProof.wt (matrixInProof_146 (a α) (1 / 2)) η m 0 (logInProof_3 η)) * (eq * Real.log 2)) +
          C * h * Fintype.card σ * N' * (n ^ 2 + e * n * (eq * Real.log 2) ^ 2 + 1) ∧
      2 * R₀ + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T + 1 / sc.T ≤ Θ ^ C * N' ∧
      finiteIndexInProof_14 + 2 / sc.T + 2 * (1 / sc.T) ≤ Real.sqrt N' * o + sc.T ^ (-(9 / 10 : ℝ)) ∧
      (ε + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) + Real.sqrt (∑ _k : σ × Fin N', (2 / sc.T) ^ 2) ≤
        (C * e + ResidueFamilyEstimates.oneInProof sc 9) * Real.sqrt (Fintype.card (σ × Fin N')) ∧
      (ε + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) + Real.sqrt (∑ _k : σ × Fin N', (2 / sc.T) ^ 2) ≤
        Real.sqrt (Fintype.card (σ × Fin N')) ∧
      N' * neZeroSubring + 2 * (2 * Θ) ^ 10 ≤ C * N' * (neZeroSubring + Θ ^ C) ∧ N' * em ≤ C * N' * em := by
  intro c₀ CA
  refine ⟨0, max CA 1000, le_trans (by norm_num) (le_max_right _ _), le_max_left _ _, fun ce _ =>
    ⟨max (2 * c₀ + 1) 10000, ?_⟩⟩
  intro c hc Θ B x w sc h η n m r σ _ _ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ subringInProof_5 neZeroSubring em hH q' hq' R₀ D₀ finiteIndexInProof_14 ε
    hR₀ hFactorialIdentity hONonneg_3 hε
  subst hR₀ hFactorialIdentity hONonneg_3 hε
  have hn := hH.n_eq
  subst hn
  haveI : Nonempty σ := hH.nonempty
  have hS := hH.step
  have hMaxEqLeMaxRight_11 : (1000 : ℝ) ≤ max CA 1000 := le_max_right _ _
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hLe_50 : (100 : ℝ) ≤ Θ := hS.ge
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  have hC1Nonneg : 10000 ≤ c := le_trans (le_max_right _ _) hc
  have hc2Impl : 2 * c₀ + 1 ≤ c := le_trans (le_max_left _ _) hc
  have hPowBound_100 : Θ ^ 10000 ≤ sc.T := (pow_le_pow_right₀ hOneStrictBound_2 hC1Nonneg).trans hS.pow_le
  have hPowBound_3 : Θ ≤ sc.T := le_trans (le_self_pow₀ hOneStrictBound_2 (by norm_num)) hPowBound_100
  have hPowEqLeTrans : Θ * Θ ^ 2 ≤ sc.T := le_trans (by rw [← pow_succ']; exact pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)) hPowBound_100
  have hN1 : (1 : ℝ) ≤ N' := le_trans (one_le_pow₀ hOneStrictBound_2) hH.posCardLe
  have hP :=
    HoLeOfPowLePowLeftTheory.sqrtBound_16 hTBound_2 hLe_50 hPowBound_100 hN1 hH.expBound_3 hH.hONonneg hH.powBoundInProof_47
  clear hPowBound_100 hC1Nonneg
  have isPreconnectedInProof_12 : sc.T ^ 8 ≤ h := (pow_le_pow_right₀ coefficientNormInProof (by omega : 8 ≤ c)).trans hH.isDedekindDomainNeIsIntegral.hPowLeH
  have hh1Impl : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) isPreconnectedInProof_12
  have listHeightLog : (0 : ℝ) < h := by linarith
  have hMulEqOneLeMulOfOneLeOfOneLe : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  have logInProof_166 : Real.log (h * sc.T) ≤ Θ := hS.hT
  have hLogEqLogNonneg_27 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg hMulEqOneLeMulOfOneLeOfOneLe
  have hLogBound_42 : Real.log sc.T ≤ Θ := (Real.log_le_log hT0Impl (le_mul_of_one_le_left hT0Impl.le hh1Impl)).trans logInProof_166
  have hValueNonneg_49 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hLogEqBy_64 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le hT0Impl]
    linarith [Real.exp_one_lt_d9]
  have hL2 : Real.log ((h * sc.T) ^ 2) = 2 * Real.log (h * sc.T) := by
    rw [Real.log_pow]
    push_cast
    ring
  have hNBound_8 : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left sc.logBound_36.2.1 (Nat.cast_nonneg sc.n)
    linarith [hS.oneLeMulOfOneLeOfOneLe]
  have hn0Impl : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hk1Impl : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hk0Impl : (0 : ℝ) ≤ Fintype.card σ := by linarith
  have hCardEqNames : (Fintype.card σ : ℝ) ≤ Θ := hS.names
  have inlInr : (0 : ℝ) ≤ N' := by linarith
  have hmn : (m : ℝ) ≤ sc.n := hH.natAbsLeSubgroup
  have hPowEqInvAnti_3 : (eq : ℝ) * Real.log 2 ≤ Θ := hH.hCardBound
  have he0 := hH.eNonneg
  have he1 := hH.addLeLog
  have hONonneg_2 := hH.hONonneg
  have hSumBoundNonneg : 0 ≤ Real.sqrt (N' : ℝ) := Real.sqrt_nonneg _
  have hSqrtEqSqrtLeSqrt : 1 ≤ Real.sqrt (N' : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hN1
  have hSqrtEqBy_18 : Real.sqrt (N' : ℝ) ≤ N' := by
    have h1 := Real.sq_sqrt inlInr
    have h2 := mul_le_mul_of_nonneg_left hSqrtEqSqrtLeSqrt hSumBoundNonneg
    linarith
  have hMulEqMulLeMulOfNonnegRight_2 : Θ ≤ Θ ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left hFrameIdentity_4 hOneStrictBound_2
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
  have hSqrtEqSqrtNonneg_8 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hOneDivPosIdentity_3 : 0 ≤ 1 / sc.T := by positivity
  have hPowEqInvLeOneOfOneLe_2 : ((2 * Θ) ^ 10)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hSqrtEqLeMulOfOneLeLeft : o ≤ Real.sqrt N' * o := le_mul_of_one_le_left hONonneg_2 hSqrtEqSqrtLeSqrt
  have hPrimrecSuccIdentity : o ≤ 1 := by linarith [hP.2.2.1]
  have hSqrtEqBy_33 : Real.sqrt ((m + 1) * Fintype.card σ) ≤ 2 * Θ := by
    have h1 := mul_le_mul (by linarith : (m : ℝ) + 1 ≤ Θ + 1) hCardEqNames hk0Impl (by linarith)
    have h2 : ((m : ℝ) + 1) * Fintype.card σ ≤ (2 * Θ) ^ 2 := by linarith
    exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by linarith))
  have hSqrtEqBy_38 : 1 ≤ Real.sqrt ((m + 1) * Fintype.card σ) := by
    have := Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le
      (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)] : (1 : ℝ) ≤ m + 1) hk1Impl)
    rwa [Real.sqrt_one] at this
  have hR0Impl : 10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T ≤
      80 * Θ ^ 2 * Real.sqrt N' := by
    have hX : 3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1 ≤ 8 * Θ := by linarith
    calc 10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T
        ≤ 10 * Real.sqrt N' * (8 * Θ) * Θ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hX (by positivity)) hLogBound_42 hValueNonneg_49
            (mul_nonneg (by positivity) (by linarith))
      _ = 80 * Θ ^ 2 * Real.sqrt N' := by ring
  have hbig : (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T ≤
      3072 * Θ ^ 13 * Real.sqrt N' := by
    have h1 := SqrtMulSqrtOneTheory.sqrtBound_49 (σ := σ) (N := N') hCardEqNames hOneStrictBound_2
    have h2 : (0 : ℝ) ≤ (2 * Θ) ^ 11 := pow_nonneg (by linarith) _
    calc (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T
        ≤ (2 * Θ) ^ 11 * (3 / 2 * (Θ * Real.sqrt N')) * Θ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 h2) hLogBound_42 hValueNonneg_49
            (mul_nonneg h2 (mul_nonneg (by norm_num) (mul_nonneg hFrameIdentity_4 hSumBoundNonneg)))
      _ = 3072 * Θ ^ 13 * Real.sqrt N' := by ring
  have hSqrtIdentity_35 : Θ ^ 2 * Real.sqrt N' ≤ Θ ^ 13 * Real.sqrt N' :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)) hSumBoundNonneg
  have hSqrtCard_4 : 2 * (10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T) +
      (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T ≤
      5000 * Θ ^ 13 * Real.sqrt N' := by linarith [mul_nonneg (pow_nonneg hFrameIdentity_4 13) hSumBoundNonneg]
  have hAevalGtElim : (0 : ℝ) ≤ eq * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  have hByIdentity_678 : (10 : ℝ) ≤ eq := by
    have h1 : sc.T ^ 10 ≤ (2 : ℝ) ^ eq₂ * sc.T ^ 10 :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have h2 : (2 : ℝ) ^ 10 ≤ 2 ^ eq :=
      ((pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ sc.T) 10).trans h1).trans hH.hPowBound_43
    have h3 : 10 ≤ eq := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2
    exact_mod_cast h3
  have hLogEqBy_43 : (6 : ℝ) ≤ eq * Real.log 2 := by
    have := mul_le_mul hByIdentity_678 (le_of_lt Real.log_two_gt_d9) (by norm_num) (Nat.cast_nonneg eq)
    linarith
  have hMatrixIdentity_24 : 10 / ((eq : ℝ) * Real.log 2) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hNLeQ : (sc.n : ℝ) * (eq * Real.log 2) ^ 2 ≤ Θ * Θ ^ 2 :=
    mul_le_mul hNBound_8 (pow_le_pow_left₀ hAevalGtElim hPowEqInvAnti_3 2) (sq_nonneg _) hFrameIdentity_4
  have hLogEqBy_209 : 2 / sc.T * ((sc.n : ℝ) * (eq * Real.log 2) ^ 2) ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hT0Impl]
    linarith
  have hA : 5 * (sc.n : ℝ) * Real.log 2 + (2 * c₀ + 1) * Real.log (h * sc.T) ≤ 6 * sc.n := by
    have h1 : (2 * (c₀ : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc2Impl) hLogEqLogNonneg_27).trans hH.hLogLeN
    have h2 := mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9) hn0Impl
    linarith
  have hA0Impl : 0 ≤ 5 * (sc.n : ℝ) * Real.log 2 + (2 * c₀ + 1) * Real.log (h * sc.T) := by
    have := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
    positivity
  have hLe_71 : η ≤ 1 / 10 ^ 4 := by
    have := hS.arithmeticPos
    norm_num at this ⊢
    exact this
  have hW : ∀ i, 0 ≤ MatrixInProof.wt (matrixInProof_146 (a i) (1 / 2)) η m 0 (logInProof_3 η) ∧
      MatrixInProof.wt (matrixInProof_146 (a i) (1 / 2)) η m 0 (logInProof_3 η) ≤ m := fun i =>
    ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.logLeM hS.subringMembershipIdentity hLe_71 fun j k => (min_le_left _ _).trans ((hH.forAllData_2 i).2.1 j k)
  have hSqrt_25 : m ≤ sc.n := by exact_mod_cast hmn
  have hIsSaturatedIdentity : ∀ i, rangeIoi_8 sc.n (matrixOfApply_5 h η a (Sum.inr i)) =
      h * MatrixInProof.wt (matrixInProof_146 (a i) (1 / 2)) η m 0 (logInProof_3 η) := fun i =>
    ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.artinLSeriesEqLog listHeightLog hS.subringMembershipIdentity hSqrt_25 (PowLeNamesTheory.MinLeMinRightTsubLeTsubRightTheory.matrixInProof_404 (hH.forAllData_2 i) (1 / 2))
  have hlq : ∀ i, Real.log (elimInProof_64 σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i) : ℝ) = eq * Real.log 2 := fun i => by
    show Real.log ((2 ^ eq : ℕ) : ℝ) = _
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hLogIdentity_15 : ∀ i, Real.log (q' i : ℝ) = 5 * sc.n * Real.log 2 := fun i => by
    rw [hq' i, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast
    ring
  have hper : ∀ i, h * MatrixInProof.wt (matrixInProof_146 (a i) (1 / 2)) η m 0 (logInProof_3 η) * (eq * Real.log 2) - h * (6 * sc.n ^ 2) ≤
      h * MatrixInProof.wt (matrixInProof_146 (a i) (1 / 2)) η m 0 (logInProof_3 η) *
        (eq * Real.log 2 - 5 * sc.n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * sc.T)) := fun i => by
    have a2 := mul_le_mul ((hW i).2.trans hmn) hA hA0Impl hn0Impl
    have a3 := mul_le_mul_of_nonneg_left a2 listHeightLog.le
    linarith
  have hclosedInProof : h * (∑ α, MatrixInProof.wt (matrixInProof_146 (a α) (1 / 2)) η m 0 (logInProof_3 η)) * (eq * Real.log 2) -
      Fintype.card σ * (h * (6 * sc.n ^ 2)) ≤
      ∑ i, h * MatrixInProof.wt (matrixInProof_146 (a i) (1 / 2)) η m 0 (logInProof_3 η) *
        (eq * Real.log 2 - 5 * sc.n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * sc.T)) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hper i
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at this
    exact this
  have hMulLeMulOfNonnegLeftIdentity_52 := mul_le_mul_of_nonneg_left hclosedInProof inlInr
  have hPolynomialGtAlgebraMap : 0 ≤ N' * (h * (∑ α, MatrixInProof.wt (matrixInProof_146 (a α) (1 / 2)) η m 0 (logInProof_3 η)) * (eq * Real.log 2)) :=
    mul_nonneg inlInr (mul_nonneg (mul_nonneg listHeightLog.le (Finset.sum_nonneg fun i _ => (hW i).1)) hAevalGtElim)
  obtain ⟨hPowLeT_3, hPowBound_177, hHe_5, hPowBound_166⟩ := SqrtMulSqrtOneTheory.powBoundInProof_871 hTBound_2 hPowBound_3 isPreconnectedInProof_12
  have hLogEqBy_330 : sc.T ^ 5 * Real.log ((h * sc.T) ^ 2) ≤ 2 * (Θ * sc.T ^ 5) := by
    rw [hL2]
    have := mul_le_mul_of_nonneg_left logInProof_166 (pow_nonneg hT0Impl.le 5)
    linarith
  have hLogEqBy_196 : sc.T ^ 6 * Real.log ((h * sc.T) ^ 2) ≤ 2 * (Θ * sc.T ^ 6) := by
    rw [hL2]
    have := mul_le_mul_of_nonneg_left logInProof_166 (pow_nonneg hT0Impl.le 6)
    linarith
  have hLogEqLogNonneg_134 : 0 ≤ Real.log ((h * sc.T) ^ 2) := Real.log_nonneg (one_le_pow₀ hMulEqOneLeMulOfOneLeOfOneLe)
  have hPowEqBy_651 : (10 ^ 18 : ℝ) ≤ h * sc.T := by
    have := pow_le_pow_left₀ (by norm_num) hTBound_2 9
    norm_num at this
    linarith
  have hPowIdentity_666 : 10 ^ 18 * (h * sc.T) ≤ (h * sc.T) * (h * sc.T) :=
    mul_le_mul_of_nonneg_right hPowEqBy_651 (by positivity)
  have transcendentalZMod := hH.logLePow_29
  have hD0 := hH.valueNonneg_4
  have hkN : (Fintype.card σ : ℝ) * N' ≤ Θ * N' := mul_le_mul_of_nonneg_right hCardEqNames inlInr
  have hCardEqOneLeMulOfOneLeOfOneLe : (1 : ℝ) ≤ Fintype.card σ * N' := one_le_mul_of_one_le_of_one_le hk1Impl hN1
  have hMulLeMulOfNonnegRightIdentity_54 := mul_le_mul_of_nonneg_right hP.2.1 listHeightLog.le
  have hCardEqBy_157 : (Fintype.card σ : ℝ) * sc.n ^ 2 ≤ Θ ^ 4 := by
    have h1 := mul_le_mul hCardEqNames (pow_le_pow_left₀ hn0Impl hNBound_8 2) (sq_nonneg _) hFrameIdentity_4
    have h2 : Θ * Θ ^ 2 ≤ Θ ^ 4 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
    linarith
  have hCardEqBy_142 : (N' : ℝ) * (Fintype.card σ * (h * (6 * sc.n ^ 2))) ≤ 6 * (Θ ^ 4 * N' * h) := by
    have := mul_le_mul_of_nonneg_left hCardEqBy_157 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) inlInr) listHeightLog.le)
    linarith
  have hCardEqMulNonneg_2 : 0 ≤ 2 * ((Fintype.card σ : ℝ) * N') * h := mul_nonneg (by positivity) listHeightLog.le
  have hLogEqBy_227 : 20 * (e + 2 / sc.T) * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2) ≤ 21 * (Θ * Θ ^ 2) := by
    have h1 := mul_le_mul he1 hNLeQ (mul_nonneg hn0Impl (sq_nonneg _)) (by norm_num)
    have h6Impl : (10 ^ 6 : ℝ) ≤ Θ * Θ ^ 2 := by
      have := mul_le_mul hLe_50 (pow_le_pow_left₀ (by norm_num) hLe_50 2) (by norm_num) hFrameIdentity_4
      norm_num at this
      linarith
    linarith
  have hCard_5 : 2 * ((Fintype.card σ : ℝ) * N') * h *
      (20 * (e + 2 / sc.T) * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2)) ≤ 42 * (Θ ^ 4 * N' * h) := by
    have a1 := mul_le_mul_of_nonneg_left hLogEqBy_227 hCardEqMulNonneg_2
    have a2 : 2 * ((Fintype.card σ : ℝ) * N') * h * (21 * (Θ * Θ ^ 2)) ≤ 2 * (Θ * N') * h * (21 * (Θ * Θ ^ 2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkN (by norm_num)) listHeightLog.le)
        (by positivity)
    linarith
  have hLogBound_103 : 20 * (e + 2 / sc.T) * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2) ≤
      20 * e * (sc.n * (eq * Real.log 2) ^ 2) + 42 := by linarith
  have hMulLeMulOfNonnegLeftIdentity_43 := mul_le_mul_of_nonneg_left hLogBound_103 hCardEqMulNonneg_2
  have hPowEqPowLePowRight_133 : sc.T ^ 7 ≤ h := (pow_le_pow_right₀ coefficientNormInProof (by norm_num)).trans isPreconnectedInProof_12
  have hPowEqPowLePowRight_171 : sc.T ^ 6 ≤ sc.T ^ 7 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have z1Impl : 0 ≤ h * Fintype.card σ * N' * sc.n ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg listHeightLog.le hk0Impl) inlInr) (sq_nonneg _)
  have z2Impl : 0 ≤ h * Fintype.card σ * N' * (e * sc.n * (eq * Real.log 2) ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg listHeightLog.le hk0Impl) inlInr) (mul_nonneg (mul_nonneg he0 hn0Impl) (sq_nonneg _))
  have powMemAddSubmonoid : h ≤ h * (Fintype.card σ * N') := le_mul_of_one_le_right listHeightLog.le hCardEqOneLeMulOfOneLeOfOneLe
  have hAddLeZ_2 : 1000 * (h * Fintype.card σ * N' * (sc.n ^ 2 + e * sc.n * (eq * Real.log 2) ^ 2 + 1)) ≤
      max CA 1000 * (h * Fintype.card σ * N' * (sc.n ^ 2 + e * sc.n * (eq * Real.log 2) ^ 2 + 1)) :=
    mul_le_mul_of_nonneg_right hMaxEqLeMaxRight_11 (mul_nonneg (mul_nonneg (mul_nonneg listHeightLog.le hk0Impl) inlInr)
      (add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg he0 hn0Impl) (sq_nonneg _))) zero_le_one))
  have hMaxEqBy_45 : Θ ^ 16 ≤ Θ ^ (max CA 1000) := by
    have := Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (le_trans (by norm_num) hMaxEqLeMaxRight_11 : ((16 : ℕ) : ℝ) ≤ max CA 1000)
    rwa [Real.rpow_natCast] at this
  have hMaxEqRpowNonneg : 0 ≤ Θ ^ (max CA 1000) := Real.rpow_nonneg hFrameIdentity_4 _
  have hTBound_3 : (10 ^ 4 : ℝ) ≤ Θ ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) hLe_50 2
    norm_num at this
    linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith [hH.iffKeySubringMembership]
  · have h4 : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ hOneStrictBound_2
    have : (N' : ℝ) ≤ 50 * Θ ^ 4 * N' := le_mul_of_one_le_left inlInr (by linarith)
    linarith
  · linarith
  · have h1 := pow_le_pow_left₀ (by linarith [hH.hOneLeR_2]) hH.iffKeySubringMembership 2
    have h2 : Θ ^ 2 ≤ Θ ^ 25 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
    linarith [hH.posCardLe]
  · have h1 : 1 ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1 := by linarith
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hSqrtEqSqrtLeSqrt (by norm_num : (0 : ℝ) ≤ 10)) h1 zero_le_one
      (by positivity)
    have h3 := mul_le_mul h2 hLogEqBy_64 zero_le_one (mul_nonneg (by positivity) (by linarith))
    linarith
  · linarith [hP.1, hR0Impl, hSqrtIdentity_35, mul_nonneg (pow_nonneg hFrameIdentity_4 13) hSumBoundNonneg]
  · have := mul_nonneg inlInr hD0
    have := mul_nonneg (pow_nonneg hT0Impl.le 5) hLogEqLogNonneg_134
    linarith
  · linarith
  · exact add_nonneg (mul_nonneg hSumBoundNonneg hONonneg_2) hOneDivPosIdentity_3
  · exact hP.2.2.1
  · have : 0 ≤ 2 / sc.T := by positivity
    linarith
  · have : 2 / sc.T ≤ 1 / 50 := by
      rw [div_le_iff₀ hT0Impl]
      linarith
    linarith
  · linarith [hP.1, hSqrtCard_4]
  · exact hMulEqOneLeMulOfOneLeOfOneLe
  · simp only [hIsSaturatedIdentity, hlq, hLogIdentity_15]
    rw [SqrtMulSqrtOneTheory.cardIdentity_95]
    linarith
  · simp only [hlq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hH.hSubringEqPow]
    have h1 := mul_le_mul hCardEqNames hPowEqInvAnti_3 hAevalGtElim hFrameIdentity_4
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * N')
    linarith [hP.2.2.2.2.2.2]
  · exact SqrtMulSqrtOneTheory.sqrtBound_39 hT0Impl he0
  · simp only [hIsSaturatedIdentity, hlq, hLogIdentity_15]
    rw [SqrtMulSqrtOneTheory.cardIdentity_95]
    linarith
  · have i1Impl : Θ ^ 13 * Real.sqrt N' ≤ Θ ^ 13 * N' := mul_le_mul_of_nonneg_left hSqrtEqBy_18 (pow_nonneg hFrameIdentity_4 13)
    have i2Impl : 10 ^ 4 * (Θ ^ 13 * N') ≤ Θ ^ 2 * (Θ ^ 13 * N') :=
      mul_le_mul_of_nonneg_right hTBound_3 (mul_nonneg (pow_nonneg hFrameIdentity_4 13) inlInr)
    have i3Impl : Θ ^ 15 * N' ≤ Θ ^ 16 * N' := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)) inlInr
    have i4Impl : Θ ^ 16 * N' ≤ Θ ^ (max CA 1000) * N' := mul_le_mul_of_nonneg_right hMaxEqBy_45 inlInr
    have powBoundInProof_12 : 100 ≤ Θ ^ 15 * N' :=
      le_trans (le_trans hLe_50 (le_self_pow₀ hOneStrictBound_2 (by norm_num))) (le_mul_of_one_le_right (pow_nonneg hFrameIdentity_4 _) hN1)
    have powDivisibility : 1 / sc.T ≤ 1 := by
      rw [div_le_one hT0Impl]
      exact coefficientNormInProof
    linarith
  · have : 1 / sc.T + 2 / sc.T + 2 * (1 / sc.T) = 5 / sc.T := by ring
    linarith [hP.2.2.2.1]
  · have hErrBound : ResidueFamilyEstimates.oneInProof sc 9 = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := rfl
    rw [hErrBound]
    have key : (e + 2 / sc.T + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt 2 + 2 / sc.T ≤
        max CA 1000 * e + sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := by
      have h1 := mul_le_mul_of_nonneg_left (hsq2.trans (by linarith : (3 / 2 : ℝ) ≤ max CA 1000)) he0
      have h2 := mul_le_mul_of_nonneg_left hsq2 (by positivity : (0 : ℝ) ≤ 2 / sc.T)
      have h3 : 5 / sc.T = 5 / 2 * (2 / sc.T) := by ring
      linarith [hP.2.2.2.2.1]
    exact SqrtMulSqrtOneTheory.sqrtBound_27 hT0Impl key
  · have key : (e + 2 / sc.T + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt 2 + 2 / sc.T ≤ 1 := by
      have h1 := mul_le_mul he1 hsq2 hSqrtEqSqrtNonneg_8 (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left hsq2 (by positivity : (0 : ℝ) ≤ 2 / sc.T)
      have h3 : 5 / sc.T = 5 / 2 * (2 / sc.T) := by ring
      linarith [hP.2.2.2.2.2.1]
    have := SqrtMulSqrtOneTheory.sqrtBound_27 (σ := σ) (N := N') hT0Impl key
    rwa [one_mul] at this
  · have h1 : 2048 * Θ ^ 10 ≤ Θ ^ 16 := by
      have h6Impl : (2048 : ℝ) ≤ Θ ^ 6 := by
        have := pow_le_pow_left₀ (by norm_num) hLe_50 6
        norm_num at this
        linarith
      have := mul_le_mul_of_nonneg_right h6Impl (pow_nonneg hFrameIdentity_4 10)
      linarith [show Θ ^ 16 = Θ ^ 6 * Θ ^ 10 by ring]
    have h2 : (1 : ℝ) ≤ max CA 1000 * N' := one_le_mul_of_one_le_of_one_le (by linarith) hN1
    have h3 := le_mul_of_one_le_left hMaxEqRpowNonneg h2
    have h4 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ max CA 1000) (mul_nonneg inlInr hH.hValueNonneg_18)
    linarith
  · have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ max CA 1000) (mul_nonneg inlInr hH.hEmNonneg)
    linarith

end ArtinLSeries.RampProfiles.NEqSqrtTheory
