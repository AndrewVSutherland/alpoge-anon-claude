module
public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.ResidueBoxFamilies.RampProfiles.LogLeSqrt
public import P.ResidueBoxFamilies.RampProfiles.LogLeSqrt3
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroUnpairPair2
public import P.ResidueBoxFamilies.BoxSideParameters.LeTransMaxBound
public import P.ResidueBoxFamilies.BoxSideParameters.MatrixIdentity
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxFamilies.BoxSideParameters.SubmoduleLeSqrt
public import P.ResidueBoxFamilies.BoxSideParameters.MatrixIdentity2
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.BoxSideParameters.ExpBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NSideTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RampProfiles.NSideTheory.CastChooseTwoOneSubInvLeLogOfPosTheory

open Classical

set_option maxHeartbeats 800000 in
theorem sideIdentity (hH : NeZeroMeasurableConditionCondition) (hT : ArtinLSeries.CoefficientNets.ArtinLSeriesCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
    ∀ A : ℝ, 0 ≤ A → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m r : ℕ) (G : Type) [Fintype G] [DecidableEq G]
      (κ : ℕ) (g : G × Fin κ → ℤ → ℕ) (ε₁ : ℝ) (side eq e₁ : ℕ) (D R o ε U δ X : ℝ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → 1 ≤ x → PowLeNamesEtaBoxData c Θ sc h η (Fintype.card (G × Fin κ)) →
    c * Real.log (h * sc.T) ≤ sc.n / 100 → C ≤ Θ →
    1 ≤ r → r ≤ m → (m : ℝ) ≤ sc.n → ExpCondition_2 η m g → Nonempty G →
    0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ → κ = ⌈ε₁⁻¹ ^ 2⌉₊ →
    side ≤ eq + 4 * sc.n → (2 : ℝ) ^ eq * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ 2 ^ side → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ eq →
    (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * sc.T ^ (2 * c) ≤ 2 ^ eq →
    (C / ε₁) ^ (2 * r) * sc.T ^ c ≤ 2 ^ e₁ → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ 2 ^ e₁ →
    1 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * sc.T → 0 ≤ X →
    D ≤ h * (∑ α, MatrixInProof.wt (MatrixInProof.matrixInProof_42 (g α)) η m 0 (logInProof_3 η)) * (side * Real.log 2) +
      h * Fintype.card (G × Fin κ) * X →
    0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ ε → ε ≤ 1 → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    NeZeroMvPolynomialMatrixBoxData w sc h η (G × Fin κ) g (2 ^ side) D R o ε (3 * sc.n * Real.log sc.Y) U δ →
    Nonempty (NeZeroMatrixSubringBoxData w sc h η ((G × Fin κ) × Fin (r + 1)) (2 ^ eq) (2 ^ e₁)
      (fun α => matrixInProof_103 r (g α.1) α.2) (fun α => matrixInProof_139 r η ⌊Real.log ε₁ / η⌋ α.2) (1 / 2) (1 / 2)
      (h * (∑ α : (G × Fin κ) × Fin (r + 1), MatrixInProof.wt (matrixInProof_103 r (g α.1) α.2) η m 0 (logInProof_3 η)) *
          (eq * Real.log 2) +
        C * h * Fintype.card ((G × Fin κ) × Fin (r + 1)) * (X + sc.n ^ 2))
      (Θ ^ C) (C * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ)))
      (C * Real.sqrt ((m + 1) * Fintype.card ((G × Fin κ) × Fin (r + 1))))
      (C * ε + C * r ^ 2 * o + Θ ^ (-A)) (3 * sc.n * Real.log sc.Y) (U - C * sc.n - c * Real.log sc.T)
      (C * δ + C * r ^ 2 * o + Θ ^ (-A)) (C * r ^ 3 * Real.sqrt ε₁ + C * r ^ 2 * o + ResidueFamilyEstimates.oneInProof sc 9)
      (sc.T ^ (1 / 1000 : ℝ)) 100 (C / sc.T)) := by
  obtain ⟨hPowBound_159, C₂, hSide_16, hK2⟩ := logLeSqrt hH
  obtain ⟨hArtinLSeriesLog, subgroupInProof_124⟩ := logLeSqrt_3 hH hT
  obtain ⟨hSide_5, extInProof_14⟩ := existsNeZeroUnpairPair hH hT
  refine ⟨max hPowBound_159 (max hArtinLSeriesLog hSide_5), fun ce hce => ?_⟩
  have hLeTransIdentity_178 : hPowBound_159 ≤ ce := le_trans (le_max_left _ _) hce
  have hLeTransIdentity_137 : hArtinLSeriesLog ≤ ce := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce
  have hLeTransIdentity_176 : hSide_5 ≤ ce := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce
  obtain ⟨c₂, hContDiffAtIdentity_8⟩ := hK2 ce hLeTransIdentity_178
  obtain ⟨C₃, hSide_39, hMulLeMulOfNonnegLeftIdentity_31⟩ := subgroupInProof_124 ce hLeTransIdentity_137
  obtain ⟨C₄, hByIdentity_214, c₄, hSide_28⟩ := extInProof_14 ce hLeTransIdentity_176
  obtain ⟨C', hCoeffInProof_28, hSide_25, hSide_12⟩ : ∃ C' : ℝ, C₂ ≤ C' ∧ C₃ ≤ C' ∧ C₄ ≤ C' :=
    ⟨max C₂ (max C₃ C₄), le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have hHCIdentity : 1 ≤ C' := le_trans hSide_16 hCoeffInProof_28
  refine ⟨3 * C' + 8, by linarith, fun C hC A hA => ?_⟩
  obtain ⟨c₃, hSide_18⟩ := hMulLeMulOfNonnegLeftIdentity_31 A
  refine ⟨8 * (c₂ + c₃ + c₄), fun c hc => ?_⟩
  intro Θ B x w sc h η m r G _ _ κ g ε₁ side eq e₁ D R o ε U δ X hSE hx hSt hcnImpl realInProof_72 hr hrm hmn hg hG hε₁ hMulNonnegIdentity_14
    hqHbalanced_2 hκ hCardBound_12 hpowImpl hqHbalanced hq' hPowEqBy_219 hq₁ realInProof_85 hR1 hRBound_2 hD0 hbalanced hX hDle hONonneg_2 ho hε0 hSubMemPow hδ extInProof hU2Impl S
  have hΘ : 100 ≤ Θ := hSt.ge
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  have coefficientNormInProof : 1 ≤ sc.T := le_trans (one_le_pow₀ hOneStrictBound_2) hSt.pow_le
  have hh1Impl : 1 ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hSE.hPowLeH
  have hη := hSt.subringMembershipIdentity
  have existsCongr := hSt.arithmeticPos
  have hhT : sc.T ≤ h * sc.T := le_mul_of_one_le_left (by linarith) hh1Impl
  have hLogEqLogNonneg_5 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hLogBound_37 : Real.log sc.T ≤ Θ := le_trans (Real.log_le_log (by linarith) hhT) hSt.hT
  have hValueNonneg_22 : 0 < κ := by rw [hκ]; exact Nat.ceil_pos.mpr (pow_pos (inv_pos.mpr hε₁) 2)
  haveI hNeInProof : Nonempty (G × Fin κ) := by obtain ⟨g0Impl⟩ := hG; exact ⟨(g0Impl, ⟨0, hValueNonneg_22⟩)⟩
  have hOneLeRpowIdentity : (1 : ℝ) ≤ Fintype.card (G × Fin κ) := by exact_mod_cast Fintype.card_pos
  have hCardEqNames_2 : (Fintype.card (G × Fin κ) : ℝ) ≤ Θ := hSt.names
  have hcard : Fintype.card ((G × Fin κ) × Fin (r + 1)) = Fintype.card (G × Fin κ) * (r + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrn : (r : ℝ) ≤ sc.n := le_trans (by exact_mod_cast hrm) hmn
  have hLogIdentity_3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hLogEqLogNonneg_9 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hSideEqBy_5 : (3 : ℝ) ^ r ≤ 2 ^ side := by
    have a1 : (1 : ℝ) ≤ 2 ^ eq := one_le_pow₀ (by norm_num)
    have a3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
    have a4Impl : (0 : ℝ) ≤ 3 ^ r := by positivity
    calc (3 : ℝ) ^ r ≤ 2 ^ eq * 3 ^ r := le_mul_of_one_le_left a4Impl a1
      _ ≤ 2 ^ eq * 3 ^ r * (r + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
      _ ≤ 2 ^ eq * 3 ^ r * (r + 1) * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) a3
      _ ≤ 2 ^ side := hpowImpl
  have hLogIdentity_5 : 1 ≤ Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by norm_num))
  have realInProof_61 : (r : ℝ) ≤ Θ := by
    have a := Real.log_le_log (by positivity) hSideEqBy_5
    rw [Real.log_pow, Real.log_pow] at a
    have b : (r : ℝ) * 1 ≤ r * Real.log 3 := mul_le_mul_of_nonneg_left hLogIdentity_5 (Nat.cast_nonneg r)
    linarith
  have hSide_4 : C' ≤ Θ := by linarith
  have hPowEqBy_450 : Θ ≤ C' * Θ ^ 7 := by
    have a : Θ ≤ Θ ^ 7 := by
      calc Θ = Θ ^ 1 := (pow_one _).symm
        _ ≤ Θ ^ 7 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
    have b : Θ ^ 7 ≤ C' * Θ ^ 7 := le_mul_of_one_le_left (by positivity) hHCIdentity
    linarith
  have hSubmonoidEqMapZero : 0 ≤ C' * Θ ^ 7 := by linarith
  have hMaxEqMaxLe_6 : C' * Θ ^ 7 ≤ Θ ^ 8 := by
    calc C' * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hSide_4 (by positivity)
      _ = Θ ^ 8 := by ring
  have hN2 : ((Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
    rw [hcard]; push_cast
    have a : (Fintype.card (G × Fin κ) : ℝ) * ((r : ℝ) + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hCardEqNames_2 (by linarith) (by positivity) hFrameIdentity_4
    have b : Θ ≤ Θ ^ 2 := le_self_pow₀ hOneStrictBound_2 (by norm_num)
    linarith only [a, b]
  have stepsInProof : ∀ c' : ℕ, 8 * c' ≤ c →
      PowLeNamesEtaBoxData c' (C' * Θ ^ 7) sc h η (Fintype.card ((G × Fin κ) × Fin (r + 1))) := by
    intro c' hc'
    refine ⟨by linarith, ?_, ?_, by linarith [hSt.eta], by linarith [hSt.oneLeMulOfOneLeOfOneLe], by linarith [hSt.hT], hη, existsCongr,
      hSt.hNBound⟩
    · calc (C' * Θ ^ 7) ^ c' ≤ (Θ ^ 8) ^ c' := pow_le_pow_left₀ hSubmonoidEqMapZero hMaxEqMaxLe_6 c'
        _ = Θ ^ (8 * c') := by rw [← pow_mul]
        _ ≤ Θ ^ c := pow_le_pow_right₀ hOneStrictBound_2 hc'
        _ ≤ sc.T := hSt.pow_le
    · have a : Θ ^ 3 ≤ Θ ^ 7 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
      have b : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
        calc 2 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Θ)
          _ = Θ ^ 3 := by ring
      have d : Θ ^ 7 ≤ C' * Θ ^ 7 := le_mul_of_one_le_left (by positivity) hHCIdentity
      linarith
  have hHcIdentity_5 : ∀ c' : ℕ, c' ≤ c → RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c' B x sc h := fun c' hc' => CutOutInWeightImpl.PostCarrier.leTransMaxBound hx hc' hSE
  have hP0 : 0 ≤ 2 / 5 * h * C' * Θ ^ 6 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (pow_nonneg hFrameIdentity_4 6)
  obtain ⟨unpairPair, sqrtInProof_23, unpairPair_7⟩ : ∃ unpairPair : ℕ, 2 / 5 * h * C' * Θ ^ 6 ≤ unpairPair ∧ (unpairPair : ℝ) ≤ 2 / 5 * h * C' * Θ ^ 6 + 1 :=
    ⟨⌈2 / 5 * h * C' * Θ ^ 6⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one hP0).le⟩
  have hLqNonneg : 0 ≤ Real.log ((2 ^ side : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow)
  have hLogEqBy_192 : Real.log ((2 ^ side : ℕ) : ℝ) ≤ Θ := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]; rw [Real.log_pow]; exact hqHbalanced
  have hlq : Real.log ((2 ^ side : ℕ) : ℝ) ≤ C' * Θ ^ 7 := le_trans hLogEqBy_192 hPowEqBy_450
  have hrc : ∀ Ci : ℝ, 1 ≤ Ci → Ci ≤ C' →
      Ci * r ^ 2 * (R + Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1)) * Real.log ((2 ^ side : ℕ) : ℝ)) *
          Real.log sc.T) * (2 / 5 * h) ≤ unpairPair ∧ (unpairPair : ℝ) ≤ 2 / 5 * h * (C' * Θ ^ 7) ^ Ci := fun Ci h1 h2 =>
    sqrtLeUnpairPair h1 h2 hΘ hh1Impl (Nat.cast_nonneg r) realInProof_61 (by linarith) hRBound_2 (Nat.cast_nonneg _) hN2 hLqNonneg hLogEqBy_192 hLogEqLogNonneg_5
      hLogBound_37 sqrtInProof_23 unpairPair_7
  have hq2Impl : ((2 ^ eq : ℕ) : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ ((2 ^ side : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]; exact hpowImpl
  have hUT : U ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith
  have hc₂ : c₂ ≤ c := by omega
  have hc₃ : c₃ ≤ c := by omega
  have hc₄ : c₄ ≤ c := by omega
  have hPowEqHc_2 : ∀ c' : ℕ, c' ≤ c → (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := fun c' hc' =>
    pow_le_pow_right₀ (le_trans coefficientNormInProof hhT) hc'
  obtain ⟨hSideUnpairPair_2, -, hSideUnpairPair_5, hSideUnpairPair⟩ := hContDiffAtIdentity_8 (C' * Θ ^ 7) B x w sc h η m r (G × Fin κ) g (2 ^ side) (2 ^ eq) unpairPair D R o ε
    U δ (hHcIdentity_5 c₂ hc₂) (stepsInProof c₂ (by omega)) hr hrm hmn hg hq2Impl hlq (hrc C₂ hSide_16 hCoeffInProof_28).1 (hrc C₂ hSide_16 hCoeffInProof_28).2 hD0
    hbalanced hR1 hNeInProof hONonneg_2 ho hδ hUT S
  have hPowEqBy_374 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₃ ≤ ((2 ^ eq : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rcases le_or_gt 0 (sc.Y ^ (3 * sc.n)) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left (hPowEqHc_2 c₃ hc₃) hY) hq'
    · have : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₃ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) _)
      linarith [pow_pos (by norm_num : (0 : ℝ) < 2) eq]
  obtain ⟨hSideUnpairPair_3, hSideUnpairPair_4⟩ := hSide_18 (C' * Θ ^ 7) B x w sc h η m r (G × Fin κ) g (2 ^ side) (2 ^ eq) unpairPair D R o ε U δ
    (hHcIdentity_5 c₃ hc₃) (stepsInProof c₃ (by omega)) hr hrm hmn hg hη existsCongr hq2Impl hlq hPowEqBy_374 (hrc C₃ hSide_39 hSide_25).1
    (hrc C₃ hSide_39 hSide_25).2 hε0 hSubMemPow hD0 hbalanced hR1 hNeInProof hONonneg_2 ho hδ extInProof hU2Impl S
  have submoduleMatrix_21 : C₄ ≤ C := by linarith
  have hNNRealIdentity_3 : (1 : ℝ) ≤ ((κ * r : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hPowBound_155 : ((2 ^ e₁ : ℕ) : ℝ) * C₄ ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C₄) * sc.T ^ (2 * c₄) ≤
      ((2 ^ eq : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    have a1 : C₄ ^ (2 * r) ≤ C ^ (2 * r) := pow_le_pow_left₀ (by linarith) submoduleMatrix_21 _
    have a2 : ((κ * r : ℕ) : ℝ) ^ (2 * C₄) ≤ ((κ * r : ℕ) : ℝ) ^ (2 * C) :=
      Real.rpow_le_rpow_of_exponent_le hNNRealIdentity_3 (by linarith)
    have a3 : sc.T ^ (2 * c₄) ≤ sc.T ^ (2 * c) := pow_le_pow_right₀ coefficientNormInProof (by omega)
    refine le_trans ?_ hPowEqBy_219
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left a1 (by positivity)) a2
      (Real.rpow_nonneg (by linarith) _) (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))) a3
      (by positivity) ?_
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)) (Real.rpow_nonneg (by linarith) _)
  have hPowEqBy_347 : (C₄ / ε₁) ^ (2 * r) * sc.T ^ c₄ ≤ ((2 ^ e₁ : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    have a1 : (C₄ / ε₁) ^ (2 * r) ≤ (C / ε₁) ^ (2 * r) :=
      pow_le_pow_left₀ (div_nonneg (by linarith) hε₁.le) (div_le_div_of_nonneg_right submoduleMatrix_21 hε₁.le) _
    refine le_trans (mul_le_mul a1 (pow_le_pow_right₀ coefficientNormInProof hc₄) (by positivity) ?_) hq₁
    exact pow_nonneg (div_nonneg (by linarith) hε₁.le) _
  have hPowEqBy_787 : sc.Y ^ sc.n * (h * sc.T) ^ c₄ ≤ ((2 ^ e₁ : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left (hPowEqHc_2 c₄ hc₄) hY) realInProof_85
    · have : sc.Y ^ sc.n * (h * sc.T) ^ c₄ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) _)
      linarith [pow_pos (by norm_num : (0 : ℝ) < 2) e₁]
  have hSideIdentity := hSide_28 (C' * Θ ^ 7) B x w sc h η m r G κ g ε₁ (2 ^ side) (2 ^ eq) (2 ^ e₁) unpairPair D R o ε U δ
    (hHcIdentity_5 c₄ hc₄) (stepsInProof c₄ (by omega)) hr hrm hmn hg hη existsCongr hG hε₁ hMulNonnegIdentity_14 (le_trans hqHbalanced_2 hPowEqBy_450) hκ hq2Impl hlq hPowBound_155
    hPowEqBy_347 hPowEqBy_787 (hrc C₄ hByIdentity_214 hSide_12).1 (hrc C₄ hByIdentity_214 hSide_12).2 hD0 hbalanced hR1 hONonneg_2 ho hδ hUT S
  have hPowBound_82 : submoduleInProof_46 S.st.y ≤ (ε + Real.sqrt (m + 1)) * Real.sqrt (Fintype.card (G × Fin κ)) :=
    submoduleLeSqrt_2 hη (by linarith) coefficientNormInProof hg hε0 S
  have realInProof_32 : 0 ≤ submoduleInProof_46 S.st.y := by
    unfold submoduleInProof_46
    split_ifs
    · exact dist_nonneg
    · exact le_refl 0
  have hZModEqBy_4 : (C' * Θ ^ 7) ^ (-A) ≤ Θ ^ (-A) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hPowEqBy_450 (by linarith)
  have hSqrtEqMulNonneg : 0 ≤ Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1))) := Real.sqrt_nonneg _
  have hro : 0 ≤ (r : ℝ) ^ 2 * o := mul_nonneg (by positivity) hONonneg_2
  have submoduleMatrix_8 : C₂ ≤ C := by linarith
  have hC3 : C₃ ≤ C := by linarith
  refine ⟨⟨famBox_10 r S.st.y (2 ^ eq) (Real.toNNReal (2 / 5 * h)) unpairPair, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine rationalPoint hSideUnpairPair_2 ?_ ?_ ?_
    · have a1 : (unpairPair : ℝ) / (2 / 5 * h) ≤ C' * Θ ^ 6 + 5 / 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have a2 : C' * Θ ^ 6 ≤ Θ ^ 7 := by
        calc C' * Θ ^ 6 ≤ Θ * Θ ^ 6 := mul_le_mul_of_nonneg_right hSide_4 (by positivity)
          _ = Θ ^ 7 := by ring
      have a3 : Θ ^ 7 + 5 ≤ Θ ^ 8 := by
        have b1Impl : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
        have b2Impl : 1 ≤ Θ ^ 7 := one_le_pow₀ hOneStrictBound_2
        have b3Impl : Θ ^ 8 = Θ * Θ ^ 7 := by ring
        linarith
      have a4Impl : Θ ^ 8 ≤ Θ ^ C := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (by push_cast; linarith)
      linarith
    · have hPolynomialGtAlgebraMap : 0 ≤ ∑ α : G × Fin κ, MatrixInProof.wt (MatrixInProof.matrixInProof_42 (g α)) η m 0 (logInProof_3 η) :=
        Finset.sum_nonneg fun α _ => valueNonneg_26 _ hη.le _ _ _
      have hWfImpl : (∑ α : (G × Fin κ) × Fin (r + 1), MatrixInProof.wt (matrixInProof_103 r (g α.1) α.2) η m 0 (logInProof_3 η)) =
          ((r : ℝ) + 1) / 2 * ∑ α : G × Fin κ, MatrixInProof.wt (MatrixInProof.matrixInProof_42 (g α)) η m 0 (logInProof_3 η) := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => matrixIdentity_622 η m r hr (g α) (hg.1 α) 0 (logInProof_3 η)
      have hW : ∑ α : G × Fin κ, MatrixInProof.wt (MatrixInProof.matrixInProof_42 (g α)) η m 0 (logInProof_3 η) ≤
          (Fintype.card (G × Fin κ) : ℝ) * sc.n := by
        have hk : (0 : ℤ) ≤ logInProof_3 η := Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
        have e1 := expBound_38 hη existsCongr
        calc ∑ α : G × Fin κ, MatrixInProof.wt (MatrixInProof.matrixInProof_42 (g α)) η m 0 (logInProof_3 η) ≤ ∑ _α : G × Fin κ, (sc.n : ℝ) := by
              refine Finset.sum_le_sum fun α _ => ?_
              have a := matrixLeExp (MatrixInProof.matrixInProof_42 (g α))
                (fun j k => by unfold MatrixInProof.matrixInProof_42; split_ifs <;> simp) hη.le m hk
              have b := mul_le_mul_of_nonneg_left
                (by linarith : Real.exp (((logInProof_3 η : ℤ) : ℝ) * η) - 1 ≤ 1) (Nat.cast_nonneg (α := ℝ) m)
              linarith
          _ = (Fintype.card (G × Fin κ) : ℝ) * sc.n := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hs : side * Real.log 2 ≤ eq * Real.log 2 + 4 * sc.n * Real.log 2 := by
        have a : (side : ℝ) ≤ eq + 4 * sc.n := by exact_mod_cast hCardBound_12
        have b := mul_le_mul_of_nonneg_right a hLogIdentity_3
        linarith
      have htc : sc.T ^ c₂ ≤ h := le_trans (pow_le_pow_right₀ coefficientNormInProof hc₂) hSE.hPowLeH
      have listHeightLog : 0 ≤ h := by linarith
      have hValueNonneg_73 : 0 ≤ C₂ := by linarith
      have hPowEqMulNonneg_15 : C₂ + 3 ≤ C := by linarith
      have H := powBoundInProof_821 listHeightLog hPolynomialGtAlgebraMap hWfImpl hW hDle hs hLogIdentity_3 hLogEqLogNonneg_9 hX hr hrn (Nat.cast_nonneg m) hmn hOneLeRpowIdentity
        hε0 hSubMemPow realInProof_32 hPowBound_82 hValueNonneg_73 hPowEqMulNonneg_15 htc
      refine le_trans H (le_of_eq ?_)
      rw [hcard]; push_cast; ring
    · have := mul_le_mul_of_nonneg_right submoduleMatrix_8 hro
      linarith
  · have a1 := addLeSqrt_2 (Nat.cast_nonneg m) hOneLeRpowIdentity hSubMemPow hPowBound_82
    have e2 : Real.sqrt ((m + 1) * (Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℝ)) =
        Real.sqrt (m + 1) * (Real.sqrt (Fintype.card (G × Fin κ)) * Real.sqrt ((r : ℝ) + 1)) := by
      rw [hcard]; push_cast
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    rw [e2]
    have hsr : Real.sqrt (r : ℝ) ≤ Real.sqrt ((r : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have b1Impl : Real.sqrt (r : ℝ) * (submoduleInProof_46 S.st.y + 1) ≤
        Real.sqrt ((r : ℝ) + 1) * (3 * Real.sqrt ((m : ℝ) + 1) * Real.sqrt (Fintype.card (G × Fin κ))) :=
      mul_le_mul hsr a1 (by linarith) (Real.sqrt_nonneg _)
    have b2Impl := mul_le_mul_of_nonneg_left b1Impl (by linarith : (0 : ℝ) ≤ C₂)
    have b3Impl : 0 ≤ Real.sqrt ((m : ℝ) + 1) * (Real.sqrt (Fintype.card (G × Fin κ)) * Real.sqrt ((r : ℝ) + 1)) := by
      positivity
    have b4Impl := mul_le_mul_of_nonneg_right (by linarith : 3 * C₂ ≤ C) b3Impl
    linarith
  · obtain ⟨ζ, hζ, hn⟩ := hSideUnpairPair_3
    refine ⟨ζ, hζ, fun ContainsSpecialLinearPtsCondition hY0Impl => le_trans (hn ContainsSpecialLinearPtsCondition hY0Impl) ?_⟩
    have c1 : C₃ * ε ≤ C * ε := mul_le_mul_of_nonneg_right hC3 hε0
    have c2 := mul_le_mul_of_nonneg_right hC3 hro
    exact mul_le_mul_of_nonneg_right (by linarith) hSqrtEqMulNonneg
  · refine BoxShearEstimates.artinLSeriesAct ?_ ?_ hSideUnpairPair_4
    · have a : C₃ * (sc.n : ℝ) ≤ C * sc.n := mul_le_mul_of_nonneg_right hC3 (Nat.cast_nonneg _)
      have b : (c₃ : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc₃) hLogEqLogNonneg_5
      linarith
    · have a : C₃ * δ ≤ C * δ := mul_le_mul_of_nonneg_right hC3 hδ
      have b := mul_le_mul_of_nonneg_right hC3 hro
      linarith
  · intro ζ₁ hζ₁
    refine actInProof (hSideIdentity ζ₁ hζ₁) (mul_le_mul_of_nonneg_right ?_ hSqrtEqMulNonneg)
    have d1 := mul_le_mul_of_nonneg_right submoduleMatrix_21 (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 3 * Real.sqrt ε₁)
    have d2 := mul_le_mul_of_nonneg_right submoduleMatrix_21 hro
    linarith
  · exact hXValueNonneg hSideUnpairPair le_rfl (div_le_div_of_nonneg_right submoduleMatrix_8 (by linarith))

end ArtinLSeries.RampProfiles.NSideTheory
