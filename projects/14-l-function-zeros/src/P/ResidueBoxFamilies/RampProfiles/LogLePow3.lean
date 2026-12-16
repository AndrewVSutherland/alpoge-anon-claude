module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.ResidueBoxFamilies.UniformVariables.ProdEqMulProdSdiffSingletonOfMemRpowNonneg
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.RampProfiles.LogLePow
public import P.ResidueBoxFamilies.RampProfiles.LogLeOfApply2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeRpowNegOneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

theorem powBoundInProof_638 {Θ T : ℝ} {c : ℕ} (hΘ : 1 ≤ Θ) (hc : 1000 ≤ c) (hpowImpl : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  have hc' : (1000 : ℝ) ≤ c := by exact_mod_cast hc
  calc Θ = Θ ^ (1 : ℝ) := (Real.rpow_one Θ).symm
    _ ≤ Θ ^ ((c : ℝ) * (1 / 1000)) := Real.rpow_le_rpow_of_exponent_le hΘ (by linarith)
    _ = (Θ ^ c) ^ (1 / 1000 : ℝ) := by rw [Real.rpow_mul h0, Real.rpow_natCast]
    _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (pow_nonneg h0 c) hpowImpl (by norm_num)

theorem powBoundInProof_1292 {Θ T a : ℝ} {c : ℕ} (hΘ : 1 ≤ Θ) (hpowImpl : Θ ^ c ≤ T) (ha : 3 * a ≤ c) :
    T ^ (-(1 / 3 : ℝ)) ≤ Θ ^ (-a) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  have hpos : 0 < Θ ^ ((c : ℝ) * (1 / 3)) := Real.rpow_pos_of_pos (by linarith) _
  have hle : Θ ^ ((c : ℝ) * (1 / 3)) ≤ T ^ (1 / 3 : ℝ) := by
    rw [Real.rpow_mul h0, Real.rpow_natCast]
    exact Real.rpow_le_rpow (pow_nonneg h0 c) hpowImpl (by norm_num)
  have hT0Impl : 0 ≤ T := le_trans (pow_nonneg h0 c) hpowImpl
  calc T ^ (-(1 / 3 : ℝ)) = (T ^ (1 / 3 : ℝ))⁻¹ := Real.rpow_neg hT0Impl _
    _ ≤ (Θ ^ ((c : ℝ) * (1 / 3)))⁻¹ := inv_anti₀ hpos hle
    _ = Θ ^ (-((c : ℝ) * (1 / 3))) := (Real.rpow_neg h0 _).symm
    _ ≤ Θ ^ (-a) := Real.rpow_le_rpow_of_exponent_le hΘ (by linarith)

theorem logLePow_53 (hH : NeZeroMeasurableConditionCondition) (hT : ArtinLSeries.CoefficientNets.ArtinLSeriesCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C →
    ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (unpairPair : ℕ) (D R o ε U δ : ℝ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → PowLeNamesEtaBoxData c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → ExpCondition_2 η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ unpairPair →
    (unpairPair : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ S : NeZeroMvPolynomialMatrixBoxData w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun α : σ₀ × Fin (r + 1) => (matrixInProof_103 r (g α.1) α.2).of_applyInProof h η)
        (famBox_10 r S.st.y q' (Real.toNNReal (2 / 5 * h)) unpairPair) (3 * sc.n * Real.log sc.Y) (U - C * sc.n - c * Real.log sc.T)
        (C * δ + C * r ^ 2 * o + Θ ^ (-A)) := by
  obtain ⟨hLeOfMaxLeLeft_3, hU⟩ := InvAntiCeilLtAddOneTheory.logLePow_71 hH hT
  refine ⟨max hLeOfMaxLeLeft_3 20, fun ce hce => ?_⟩
  obtain ⟨hLeOfMaxLeLeft_2, hU⟩ := hU ce (le_of_max_le_left hce)
  obtain ⟨subalgebraMatrixOfReal, hE⟩ := InvAntiCeilLtAddOneTheory.logLeOfApply_4 hH ce
  refine ⟨max hLeOfMaxLeLeft_2 0, fun C hC A => ?_⟩
  obtain ⟨cUImpl, hU⟩ := hU C (le_of_max_le_left hC) (A + 1)
  refine ⟨max (max cUImpl subalgebraMatrixOfReal) (2500 + ⌈3 * |A| + 3⌉₊), fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ unpairPair D R o ε U δ hSet stepsInProof h1r hrm hmn integralNormalizationInProof hValueNonneg_21 hOneBound_22 hqqImpl hlq hq' sqrtInProof_23 unpairPair_7
    hε0 hSubMemPow hD0 hD1 hR1 hNeInProof hONonneg_2 hPrimrecSuccIdentity hValueNonneg extInProof hU2Impl S
  have hC0Impl : 0 ≤ C := le_trans (le_max_right _ _) hC
  have hcU : cUImpl ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hMulLeJ : subalgebraMatrixOfReal ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have cardInProof_126 : 2500 + ⌈3 * |A| + 3⌉₊ ≤ c := le_trans (le_max_right _ _) hc
  have hLeTransIdentity_168 : 2500 ≤ c := le_trans (Nat.le_add_right _ _) cardInProof_126
  have hCNotMemAdjoin : 3 * |A| + 3 ≤ (c : ℝ) := by
    have h1 : (3 * |A| + 3 : ℝ) ≤ (⌈3 * |A| + 3⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((2500 + ⌈3 * |A| + 3⌉₊ : ℕ) : ℝ) ≤ c := by exact_mod_cast cardInProof_126
    push_cast at h2
    linarith
  have hLeTransIdentity_26 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  have hLe_50 : 100 ≤ Θ := stepsInProof.ge
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  have hpowImpl : Θ ^ c ≤ sc.T := stepsInProof.pow_le
  have hPowBound_3 : Θ ≤ sc.T := le_trans (le_self_pow₀ hOneStrictBound_2 (by omega)) hpowImpl
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hT0Impl : 0 < sc.T := by linarith
  have hPowEqPowBound_42 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := powBoundInProof_638 hOneStrictBound_2 (by omega) hpowImpl
  have hTi : ResidueFamilyEstimates.TendstoNhdsCondition sc := by
    refine ⟨?_, le_trans stepsInProof.oneLeMulOfOneLeOfOneLe hPowEqPowBound_42, ?_⟩
    · calc (10 : ℝ) ^ 5000 = 100 ^ 2500 := by rw [show (5000 : ℕ) = 2 * 2500 by norm_num, pow_mul]; norm_num
        _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) hLe_50 _
        _ ≤ Θ ^ c := pow_le_pow_right₀ hOneStrictBound_2 hLeTransIdentity_168
        _ ≤ sc.T := hpowImpl
    · rw [hSet.fderivEqElim, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg hT0Impl.le, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ coefficientNormInProof hLeTransIdentity_26)
  have hσ : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans stepsInProof.names hPowEqPowBound_42
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hLogIdentity_3 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  intro Q _ hQq negYInProof J
  have hMulEqHq : ∀ α, (q' : ℝ) * sc.T ^ 10 ≤ Q α := hQq
  haveI : Nonempty (σ₀ × Fin (r + 1)) := by
    obtain ⟨a⟩ := hNeInProof
    exact ⟨(a, 0)⟩
  obtain ⟨α₀, -, hα₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty Q
  set K : ℕ := ⌈sc.T ^ 4⌉₊ with hK
  have hcoordEach_2 : sc.T ^ 4 ≤ (K : ℝ) := Nat.le_ceil _
  have hK2 : (K : ℝ) ≤ 2 * sc.T ^ 4 := by
    have := Nat.ceil_lt_add_one (pow_nonneg hT0Impl.le 4)
    have h1 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ coefficientNormInProof
    rw [← hK] at this
    linarith
  have hK1 : (1 : ℝ) ≤ K := le_trans (one_le_pow₀ coefficientNormInProof) hcoordEach_2
  set Q₀ : ℕ := Finset.univ.sup Q * K with inrInProof_38
  have hPosOfNeZeroIdentity_11 : (0 : ℝ) < Q α₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α₀))
  have hMulIdentity_455 : (Q₀ : ℝ) = Q α₀ * K := by rw [inrInProof_38, hα₀]; push_cast; ring
  have hLeOfMaxLeLeft : (Q α₀ : ℝ) ≤ Q₀ := by rw [hMulIdentity_455]; nlinarith
  have hPosOfNeZeroIdentity_5 : (0 : ℝ) < Q₀ := lt_of_lt_of_le hPosOfNeZeroIdentity_11 hLeOfMaxLeLeft
  haveI : NeZero Q₀ := ⟨by
    intro h0
    rw [h0] at hPosOfNeZeroIdentity_5
    simp at hPosOfNeZeroIdentity_5⟩
  have hleInProof : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ := by
    intro α
    have h1 : Q α ≤ Finset.univ.sup Q := Finset.le_sup (Finset.mem_univ α)
    have h2 : (Q α : ℝ) ≤ Q α₀ := by rw [← hα₀]; exact_mod_cast h1
    rw [hMulIdentity_455]
    exact mul_le_mul h2 hcoordEach_2 (pow_nonneg hT0Impl.le 4) hPosOfNeZeroIdentity_11.le
  have hLogEqBy_21 : Real.log Q₀ ≤ U - C * sc.n - c * Real.log sc.T + 5 * Real.log sc.T := by
    rw [hMulIdentity_455, Real.log_mul hPosOfNeZeroIdentity_11.ne' (by linarith)]
    have h1 := (negYInProof α₀).2
    have h2 : Real.log (K : ℝ) ≤ Real.log (2 * sc.T ^ 4) := Real.log_le_log (by linarith) hK2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    push_cast at h2
    linarith
  have hLogEqBy_311 : Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : 0 ≤ C * sc.n := mul_nonneg hC0Impl (Nat.cast_nonneg _)
    have h2 : (5 : ℝ) ≤ c := by
      have : (2500 : ℝ) ≤ c := by exact_mod_cast hLeTransIdentity_168
      linarith
    have h3 : 5 * Real.log sc.T ≤ c * Real.log sc.T := mul_le_mul_of_nonneg_right h2 hLogBound_37
    have h4 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hT0Impl.le _
    linarith
  have hPowEqLeTrans_63 : (q' : ℝ) * sc.T ^ 10 ≤ Q₀ := le_trans (hMulEqHq α₀) hLeOfMaxLeLeft
  have hLogIdentity_133 : 3 * sc.n * Real.log sc.Y ≤ Real.log Q₀ :=
    le_trans (negYInProof α₀).1 (Real.log_le_log hPosOfNeZeroIdentity_11 hLeOfMaxLeLeft)
  have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
  have hCastPosIdentity_2 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hPowEqBy_772 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ := by
    exact le_trans hq' (le_trans (le_mul_of_one_le_right hCastPosIdentity_2 hExpBound_10) hPowEqLeTrans_63)
  obtain ⟨J₀⟩ := hE c hMulLeJ Θ B x w sc h η m r σ₀ g hSet stepsInProof h1r hrm hmn integralNormalizationInProof hValueNonneg_21 hOneBound_22 hTi Q₀ hPowEqBy_772 hLogEqBy_311
  have h₀ := hU c hcU Θ B x w sc h η m r σ₀ g q q' unpairPair D R o ε U δ hSet stepsInProof h1r hrm hmn integralNormalizationInProof hValueNonneg_21 hOneBound_22 hqqImpl hlq hq'
    sqrtInProof_23 unpairPair_7 hε0 hSubMemPow hD0 hD1 hR1 hNeInProof hONonneg_2 hPrimrecSuccIdentity hValueNonneg extInProof hU2Impl hTi S Q₀ hPowEqLeTrans_63 hLogIdentity_133 hLogEqBy_21 J₀
  have hq4 : ∀ α, ((fun _ : σ₀ × Fin (r + 1) => q') α : ℝ) * sc.T ^ 4 ≤ Q α := by
    intro α
    have h1 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_left h1 hCastPosIdentity_2) (hMulEqHq α)
  have hd := ResidueFamilyEstimates.actInProof_5 (Q₀ := fun _ : σ₀ × Fin (r + 1) => Q₀) (Q := Q) hTi hσ
    (famBox_10 r S.st.y q' (Real.toNNReal (2 / 5 * h)) unpairPair) (fun _ => hLogEqBy_311) J₀ h₀ hq4 (fun α => hleInProof α) J
  refine FamilyOperations.actInProof hd ?_
  have he : ResidueFamilyEstimates.oneInProof sc 1 ≤ Θ ^ (-(A + 1)) := by
    have : ResidueFamilyEstimates.oneInProof sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by simp [ResidueFamilyEstimates.oneInProof]
    rw [this]
    exact powBoundInProof_1292 hOneStrictBound_2 hpowImpl (by have := le_abs_self A; linarith)
  have hA : Θ ^ (-(A + 1)) ≤ Θ ^ (-A) / 100 := by
    rw [show -(A + 1) = -A + -1 by ring, Real.rpow_add (by linarith), Real.rpow_neg_one]
    have h1 : 0 ≤ Θ ^ (-A) := Real.rpow_nonneg (by linarith) _
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hLe_50) h1
  have hs : 0 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
  have h1 : 0 ≤ Θ ^ (-A) := Real.rpow_nonneg (by linarith) _
  exact mul_le_mul_of_nonneg_right (by linarith) hs

end ArtinLSeries.RampProfiles.PowLeRpowNegOneTheory
