module
public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.ResidueBoxFamilies.RampProfiles.ZModSqrt
public import P.ResidueBoxFamilies.RampProfiles.FamGtSqrt
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.NLeSqrt
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ZModEvalIdentity
public import P.ResidueBoxFamilies.UniformVariables.ActGt


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeRpowLeRpowOfExponentLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.Filter ArtinLSeries.ProjectiveLineCones

open Classical

set_option maxHeartbeats 800000 in
theorem zModBound_2 (hH : NeZeroMeasurableConditionCondition) (hT : ArtinLSeries.CoefficientNets.ArtinLSeriesCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (unpairPair : ℕ) (D R o ε U δ : ℝ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → PowLeNamesEtaBoxData c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → ExpCondition_2 η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ unpairPair →
    (unpairPair : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ResidueFamilyEstimates.TendstoNhdsCondition sc →
    ∀ S : NeZeroMvPolynomialMatrixBoxData w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ Q₁ : ℕ) [NeZero Q₀] [NeZero Q₁], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → (q : ℝ) * sc.T ^ 10 ≤ Q₁ →
      (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ → Real.log Q₁ ≤ U →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ J : ∀ a : σ₀, w.AtTopMeasureCondition sc Q₁ ((MatrixInProof.matrixInProof_42 (g a)).of_applyInProof h η),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ v : SpecAlgebraicClosureCarrier, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      Le (zMod_2 (Q := fun _ : σ₀ × Fin (r + 1) => Q₀) (q := fun _ => q'))
        (FamImpl.smul (padicIntDistinct v) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (famBox_5 r (FamImpl.productSubmodules fun a => (J a).toNeZeroSubmoduleZModDigitsData.toFamImpl)))) (FamImpl.smul (padicIntDistinct v) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (famBox_5 r S.st.y)))
        ((C * r * δ + C * r ^ 2 * o) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 3 + Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 10) := by
  refine ⟨0, fun ce _ => ⟨12, fun C hC A => ?_⟩⟩
  obtain ⟨c₁, hc₁⟩ := PowRpowInvNatCastInvLeCommTheory.nLeSqrt A
  refine ⟨max c₁ 1000, fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ unpairPair D R o ε U δ hSet stepsInProof hr1 hrm hmn integralNormalizationInProof hValueNonneg_21 hOneBound_22 hqqImpl logInProof_150 hq'
    sqrtInProof_23 unpairPair_7 hε0 hSubMemPow hD0 hD1 hR1 hNeInProof hONonneg_2 hPrimrecSuccIdentity hValueNonneg extInProof hU2Impl hT S Q₀ Q₁ _ _ inrInProof_38 hQ₁ sqrtInProof_53 hlo sqrtInProof_52 hLogLePow_12 J R' hPowEqLeCeil
    hHRIdentity v hvImpl
  have hΘ : 100 ≤ Θ := stepsInProof.ge
  have hPowLeT : Θ ^ c ≤ sc.T := stepsInProof.pow_le
  have hMBound_10 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := stepsInProof.names
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT0Impl : (0 : ℝ) ≤ sc.T := by linarith
  have hLeTransIdentity_18 : (1000 : ℝ) ≤ c := by exact_mod_cast le_trans (le_max_right c₁ 1000) hc
  have hPowBound_3 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0] at hLeTransIdentity_18
      norm_num at hLeTransIdentity_18
    have h1 : Θ ≤ sc.T ^ ((c : ℝ)⁻¹) := by
      calc Θ = (Θ ^ c) ^ ((c : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by linarith) hc0).symm
        _ ≤ sc.T ^ ((c : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg (by linarith) _) hPowLeT (by positivity)
    refine le_trans h1 (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof ?_)
    rw [one_div]
    exact inv_anti₀ (by norm_num) hLeTransIdentity_18
  have hPowEqPowLePowRight_4 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hT0Impl _
  have hPowEqBy_420 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hcard : Fintype.card (σ₀ × Fin (r + 1)) = Fintype.card σ₀ * (r + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hSpaceMvPolynomial : 0 < Fintype.card σ₀ := Fintype.card_pos
  have hrM : r + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [hcard]
    exact Nat.le_mul_of_pos_left (r + 1) hSpaceMvPolynomial
  have hCardIdentity_15 : Fintype.card σ₀ ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [hcard]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
  have hLogLePow_14 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans hMBound_10 hPowBound_3
  have hCardIdentity_137 : (Fintype.card σ₀ : ℝ) ≤ Fintype.card (σ₀ × Fin (r + 1)) := by exact_mod_cast hCardIdentity_15
  have hCardIdentity_135 : (r : ℝ) + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by exact_mod_cast hrM
  have cardInProof_130 : (Fintype.card σ₀ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans hCardIdentity_137 hLogLePow_14
  have hLogIdentity_177 : Real.log Q₁ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hMemFilterIdentity_14 : 0 ≤ Real.log Q₁ := by
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q₁)
  have hM0Impl : (0 : ℝ) ≤ Fintype.card (σ₀ × Fin (r + 1)) := Nat.cast_nonneg _
  have h1 := S.abv (fun _ => Q₁) (fun _ => hQ₁) (fun _ => ⟨hlo, sqrtInProof_52⟩) J
  have h2 := BoxHboundTheory.zModSqrt r hValueNonneg h1
  have hS' : (Fintype.card σ₀ : ℝ) * Real.log Q₁ ≤ Fintype.card (σ₀ × Fin (r + 1)) * sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hCardIdentity_137 hMemFilterIdentity_14) (mul_le_mul_of_nonneg_left hLogIdentity_177 hM0Impl)
  have hmodImpl := SumMapToListMeasureRealMonoTheory.famGtSqrt_2 hT r cardInProof_130 hLogIdentity_177 J hS'
  have hv' : ∀ u : ℤ, v = some u → |u| ≤ 2 := by
    intro u hu
    rcases hvImpl with h' | h' | h'
    · rw [h'] at hu
      cases hu
      norm_num
    · rw [h'] at hu
      cases hu
      norm_num
    · rw [h'] at hu
      cases hu
  have algebraMapInProof_149 : ((padicIntDistinct v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v with
    | none => simp [padicIntDistinct]
    | some u =>
      show ((padicIntDistinct (some u) : ℝ≥0) : ℝ) ≤ 4
      simp only [padicIntDistinct]
      norm_num
  have hρ : (r : ℝ) + ((0 : ℝ≥0) : ℝ) ≤ sc.T := by
    rw [NNReal.coe_zero, add_zero]
    linarith
  have hLogBound_86 : Real.log (∏ _α : σ₀ × Fin (r + 1), (Q₁ : ℝ)) ≤
      Fintype.card (σ₀ × Fin (r + 1)) * sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
    exact mul_le_mul_of_nonneg_left hLogIdentity_177 hM0Impl
  have hcoordEach_2 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hCastPosIdentity_2 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hQ' : ∀ _α : σ₀ × Fin (r + 1), (q' : ℝ) * sc.T ^ 4 ≤ Q₀ := fun _ =>
    le_trans (mul_le_mul_of_nonneg_left hcoordEach_2 hCastPosIdentity_2) inrInProof_38
  have hq3 : ∀ _α _β : σ₀ × Fin (r + 1), 3 ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 4 ≤ q := by
    intro _ _
    have hk : (0 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) * q' := by positivity
    have := mul_le_mul_of_nonneg_left hcoordEach_2 hk
    calc 3 ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 4 ≤ 3 ^ r * ((r : ℝ) + 1) * q' * sc.T ^ 10 := this
      _ = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := hqqImpl
  have differentiableOnEqExp : Real.log (∏ _α : σ₀ × Fin (r + 1), (Q₀ : ℝ)) + Real.log (∏ _α : σ₀ × Fin (r + 1), (Q₁ : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, Finset.prod_const, Finset.card_univ, Real.log_pow,
      ← mul_add]
    have hle1 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * (Real.log Q₀ + Real.log Q₁) ≤
        sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
      have hx : Real.log Q₀ + Real.log Q₁ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
      exact le_trans (mul_le_mul_of_nonneg_left hx hM0Impl) (mul_le_mul_of_nonneg_right hLogLePow_14 hPowEqPowLePowRight_4)
    refine le_trans hle1 ?_
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have h3 := ShiftedCoefficientFamilies.zModEvalIdentity (Φ := σ₀) (r := r) (Q := fun _ => Q₁) (q := fun _ => q) (Q' := fun _ => Q₀)
    (q' := fun _ => q') hT v hv' 0 hρ _ _ h2 hmodImpl hLogBound_86 hQ' hq3 differentiableOnEqExp hLogLePow_14
  have h4 := actSmul h3 (padicIntDistinct v)
  refine actInProof h4 ?_
  have hX : 0 ≤ (r : ℝ) * δ * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg r) hValueNonneg) (Real.sqrt_nonneg _)
  have he1 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 1 := Real.rpow_nonneg hT0Impl _
  have hExpIdentity_6 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := Real.rpow_nonneg hT0Impl _
  have hκ : 0 ≤ toFunToLex (sc.T ^ (-3 : ℝ)) ((Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * sc.T ^ (1 / 1000 : ℝ)) :=
    Real.sqrt_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hE0 : 0 ≤ ((r : ℝ) + 1) * r * (ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card σ₀)) +
      8 * ((r : ℝ) + 1) * r * toFunToLex (sc.T ^ (-3 : ℝ)) ((Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * sc.T ^ (1 / 1000 : ℝ)) +
      ResidueFamilyEstimates.oneInProof sc 5 := by
    have ha : 0 ≤ ((r : ℝ) + 1) * r := mul_nonneg (by linarith) hr0
    exact add_nonneg (add_nonneg (mul_nonneg ha (mul_nonneg he1 (Real.sqrt_nonneg _)))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hr0) hκ)) hExpIdentity_6
  have hsmImpl := hc₁ c (le_trans (le_max_left c₁ 1000) hc) Θ sc (Fintype.card (σ₀ × Fin (r + 1))) r
    (Fintype.card σ₀) hT hΘ hPowLeT hMBound_10 hrM hCardIdentity_15
  have hMulLeMulOfNonnegRightIdentity_52 := mul_le_mul_of_nonneg_right algebraMapInProof_149 (add_nonneg hX hE0)
  have hCX := mul_nonneg (sub_nonneg.mpr hC) hX
  have hY : 0 ≤ C * r ^ 2 * o * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hr0 2)) hONonneg_2) (Real.sqrt_nonneg _)
  linarith [hMulLeMulOfNonnegRightIdentity_52, hCX, hY, hsmImpl]

end ArtinLSeries.RampProfiles.PowLeRpowLeRpowOfExponentLeTheory
