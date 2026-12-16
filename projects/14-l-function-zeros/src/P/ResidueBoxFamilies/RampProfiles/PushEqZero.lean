module

public import P.ResidueBoxFamilies.RampProfiles.BigOperatorsElim
public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.ToFunElim
public import P.ResidueBoxFamilies.ProductApproximation.ULeLog2
public import P.ResidueBoxFamilies.OrderReduction.LogPos
public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.FamilyOperations.FamZMod

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RampProfiles

open Classical

open ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory.OneAddMulLePowMulSuccTheory

set_option maxHeartbeats 800000 in
theorem pushEqZero (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (n m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ]
      [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side N : ℕ) (E ρ o ε U δ : ℝ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → sc.n = n → PowLeNamesEtaBoxData c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) →
    c * Real.log (h * sc.T) ≤ n → r < m → m ≤ n → AddMonoidAlgebraCondition η f → (∀ ℓ k, f ℓ k ≤ m) →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → e₀ ≤ side → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ E → N * matrixMatrix_3 h η m f (fun s => if s = 0 then e₀ else side) E ≤ h * sc.T / 4 → ρ ≤ Θ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U →
    U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ArtinLSeriesCondition_4 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    ∃ s : mvPolynomialInProof_2 w sc h η (fun α => MatrixInProof.matrixInProof_42 (elimInProof_38 f α)) (fun _ : DerivationParCondition m r Λ ⊕ ArtinLSeriesCarrier m r Λ => 2 ^ side)
        (matrixMatrix_3 h η m f (fun s => if s = 0 then e₀ else side) E + h / N) (Θ ^ 2)
        (o + sc.T ^ (-(19 / 20 : ℝ))) (2 * ε + ResidueFamilyEstimates.oneInProof sc 5),
      ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun α => (MatrixInProof.matrixInProof_42 (elimInProof_38 f α)).of_applyInProof h η) s.y (3 * sc.n * Real.log sc.Y)
        (U - 10 * Real.log sc.T) (2 * δ + ResidueFamilyEstimates.oneInProof sc 5) := by
  obtain ⟨hScIdentity_24, hSide_13⟩ := BoxShearEstimates.uLeLog_2 hH
  refine ⟨max hScIdentity_24 20, fun ce hce => ?_⟩
  obtain ⟨cS, hcSImpl⟩ := hSide_13 ce (le_trans (le_max_left _ _) hce)
  clear hSide_13
  have hLeTransIdentity_26 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  refine ⟨max cS (3000 + 2000 * (30 + 20000 * (cS + 30))), fun c hc => ?_⟩
  have hcmImpl : 3000 + 2000 * (30 + 20000 * (cS + 30)) ≤ c := le_trans (le_max_right _ _) hc
  have hLeTransIdentity_17 : cS ≤ c := le_trans (le_max_left _ _) hc
  have hcKImpl : 2000 * (30 + 20000 * (cS + 30)) ≤ c := le_trans (Nat.le_add_left _ _) hcmImpl
  have hLeTransIdentity_82 : 3000 ≤ c := le_trans (Nat.le_add_right _ _) hcmImpl
  clear hc hcmImpl
  intro Θ B x w sc h η n m r Λ _ _ _ f e₀ side N E ρ o ε U δ hSet _hn stepsInProof sideInProof_16 hrm sideInProof_10 sideInProof_14 hfm hN cardInProof_125
    he₀ hCardBound_12 sideInProof_13 rpowNonneg_6 inStrictNormalCrossingPosition_4 hD hρ hε0 sideInProof_12 sideInProof_15 sideInProof_11 hδ extInProof hU2Impl psumInProof
  obtain ⟨S, hA⟩ := psumInProof
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hLogBound_42 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hΘ : (100 : ℝ) ≤ Θ := stepsInProof.ge
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hPowLeT : Θ ^ c ≤ sc.T := stepsInProof.pow_le
  have hPowBound_3 : Θ ≤ sc.T := (le_self_pow₀ hOneStrictBound_2 (ne_of_gt (lt_of_lt_of_le (by norm_num) hLeTransIdentity_82))).trans hPowLeT
  have hPowEqPowLePowRight_17 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ hOneStrictBound_2 (le_trans (by norm_num) hLeTransIdentity_82)).trans hPowLeT
  have logInProof_164 : ∀ k : ℕ, k ≤ c → (100 : ℝ) ^ k ≤ sc.T := fun k hk =>
    ((pow_le_pow_left₀ (by norm_num) hΘ k).trans (pow_le_pow_right₀ hOneStrictBound_2 hk)).trans hPowLeT
  have hPowLeT_3 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (by norm_num) (logInProof_164 5 (le_trans (by norm_num) hLeTransIdentity_82))
  have hPowEqLeTrans_4 : (2 : ℝ) ^ 20 ≤ sc.T := le_trans (by norm_num) (logInProof_164 5 (le_trans (by norm_num) hLeTransIdentity_82))
  have hPowEqBy : (10 : ℝ) ^ 5000 ≤ sc.T := by
    have h5 := logInProof_164 2500 (le_trans (by norm_num) hLeTransIdentity_82)
    rwa [show (100 : ℝ) ^ 2500 = 10 ^ 5000 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]] at h5
  have hh : sc.T ^ 9 ≤ h := (pow_le_pow_right₀ coefficientNormInProof (le_trans (by norm_num) hLeTransIdentity_82)).trans hSet.hPowLeH
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans hh
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hOneStrictBound_2) hN
  have hZmultiples_2 : (N : ℝ) ≤ sc.T := by
    refine cardInProof_125.trans ?_
    calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hcs0 : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  obtain ⟨hKu, hMulLeU⟩ := powBoundInProof_546 (K := 30 + 20000 * (cS + 30)) hΘ hPowLeT hcKImpl (le_trans (by norm_num) (Nat.le_add_right 30 _))
  clear hcKImpl
  have hK' : 30 + 20000 * ((cS : ℝ) + 30) ≤ sc.T ^ (1 / 2000 : ℝ) := by exact_mod_cast hKu
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ (1 / 2000 : ℝ) := ⟨_, rfl⟩
  rw [← hu] at hK' hMulLeU
  have hu1 : (1 : ℝ) ≤ u := hOneStrictBound_2.trans hMulLeU
  have hu0 : (0 : ℝ) < u := by linarith
  have hu2 : sc.T ^ (1 / 1000 : ℝ) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hLogBound_37 : Real.log sc.T ≤ 2000 * u := by
    have e : Real.log u = 1 / 2000 * Real.log sc.T := by rw [hu, Real.log_rpow hT0Impl]
    have := Real.log_le_sub_one_of_pos hu0
    linarith
  have hTuImpl : 2 * u ^ 2 ≤ sc.T := by
    have e : u ^ 2000 = sc.T := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
      norm_num
    calc 2 * u ^ 2 ≤ u ^ 1998 * u ^ 2 := by
          gcongr
          exact (show (2 : ℝ) ≤ u by linarith).trans (le_self_pow₀ hu1 (by norm_num))
      _ = u ^ 2000 := by rw [← pow_add]
      _ = sc.T := e
  have logInProof_151 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := stepsInProof.oneLeMulOfOneLeOfOneLe
  have hW : 3 * Θ + ((cS : ℝ) + 30) * Real.log sc.T ≤ U := by
    have h1 : ((cS : ℝ) + 30) * Real.log sc.T ≤ ((cS : ℝ) + 30) * (2000 * u) :=
      mul_le_mul_of_nonneg_left hLogBound_37 (by linarith)
    have h2 : u * (30 + 20000 * ((cS : ℝ) + 30)) ≤ u * u := mul_le_mul_of_nonneg_left hK' hu0.le
    rw [hu2] at extInProof
    linarith
  have hUT : U ≤ sc.T / 4 := by
    rw [hu2] at hU2Impl
    linarith
  have hByIdentity : ResidueFamilyEstimates.TendstoNhdsCondition sc := by
    unfold ResidueFamilyEstimates.TendstoNhdsCondition
    refine ⟨hPowEqBy, ?_, ?_⟩
    · rw [hu2]
      linarith [logInProof_151, hMulLeU, mul_le_mul_of_nonneg_left hu1 hu0.le]
    · rw [hSet.fderivEqElim]
      have e : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
        rw [Real.rpow_neg hT0Impl.le]
        norm_cast
      rw [e]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hLeTransIdentity_26)
  clear hPowEqBy
  have hSup := hcSImpl c hLeTransIdentity_17 B x w sc h η 0 0 0
    (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4) hSet hByIdentity stepsInProof.subringMembershipIdentity
    (by linarith [stepsInProof.arithmeticPos]) le_rfl
    (by simp only [Int.cast_zero, sub_self, zero_mul, Real.exp_zero]; norm_num)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; exact coefficientNormInProof)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact hSet.hLe_13)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero]; exact coefficientNormInProof)
    (by simp only [sub_self, Int.cast_zero]; exact hT0Impl.le) (Nat.zero_le _) le_rfl le_rfl
  clear hcSImpl
  have hzeroImpl : ∀ b : Λ, matrixInProof_106 m f (toFunElim_9 hrm (Sum.inr b)) = fun _ _ => 0 := by
    intro b
    funext j k
    simp only [matrixInProof_106, MatrixInProof.matrixInProof_42, artinLSeries_10, toFunElim_9, Equiv.coe_fn_mk, Sum.elim_inr, Fin.val_zero]
    have h0 : f b k - m = 0 := Nat.sub_eq_zero_of_le (hfm b k)
    simp [h0]
  have epInProof_3 : ∀ b : Λ, (matrixInProof_106 m f (toFunElim_9 hrm (Sum.inr b))).SubringLamCondition 0 0 0 := by
    intro b
    rw [hzeroImpl b]
    exact ⟨fun _ _ _ _ => le_rfl, fun _ _ => zero_le_one, fun _ _ _ => rfl, fun _ _ h0 => absurd rfl h0⟩
  have hK := cardIdentity_79 (Λ := Λ) hrm
  have realInProof_47 : (1 : ℝ) ≤ Fintype.card Λ := by exact_mod_cast Fintype.card_pos (α := Λ)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hCardIdentity_9 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = Fintype.card Λ * (m + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hCardIdentity_67 : (Fintype.card (DerivationParCondition m r Λ ⊕ ArtinLSeriesCarrier m r Λ) : ℝ) = Fintype.card Λ * m := by
    rw [hK, Nat.cast_mul]
  have infinitePlaceInProof_41 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) / Fintype.card (DerivationParCondition m r Λ ⊕ ArtinLSeriesCarrier m r Λ) ≤ 4 := by
    rw [hCardIdentity_9, hCardIdentity_67, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    have := mul_le_mul_of_nonneg_left (show (m : ℝ) + 1 ≤ 4 * m by linarith) (show (0 : ℝ) ≤ Fintype.card Λ by linarith)
    linarith
  have hSqrtIdentity_16 : Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) / Fintype.card (DerivationParCondition m r Λ ⊕ ArtinLSeriesCarrier m r Λ)) ≤ 2 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [infinitePlaceInProof_41]⟩
  have hSqrtBound_9 : Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤
      2 * Real.sqrt (Fintype.card (DerivationParCondition m r Λ ⊕ ArtinLSeriesCarrier m r Λ)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hCardIdentity_9, hCardIdentity_67]
    have := mul_le_mul_of_nonneg_left (show (m : ℝ) + 1 ≤ 4 * m by linarith) (show (0 : ℝ) ≤ Fintype.card Λ by linarith)
    linarith
  have hM : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ Θ := stepsInProof.names
  have hMBound_13 : Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ / 10 :=
    Real.sqrt_le_iff.2 ⟨by linarith, by
      have := mul_le_mul_of_nonneg_left hΘ (show (0 : ℝ) ≤ Θ by linarith)
      linarith⟩
  have hR0Impl : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ ^ 2 / 10 := by
    have h0 := Real.sqrt_nonneg (Fintype.card (Λ × Fin (m + 1)) : ℝ)
    linarith [mul_nonneg (sub_nonneg.2 hρ) h0, mul_le_mul_of_nonneg_left hMBound_13 (show (0 : ℝ) ≤ Θ by linarith)]
  have hS0 : (0 : ℝ) < 10 ^ 9 * h * sc.T ^ 8 := by positivity
  have hderivPowAt : (1 : ℝ) ≤ sc.T ^ 8 := one_le_pow₀ coefficientNormInProof
  have hSLeMul : 10 ^ 9 * h * sc.T ^ 8 ≤ (h * sc.T) ^ 9 := by
    have h1 : 10 ^ 9 * h * sc.T ^ 8 ≤ h * sc.T ^ 9 := by
      have : (0 : ℝ) ≤ h * sc.T ^ 8 := by positivity
      linarith [mul_nonneg this (sub_nonneg.2 hPowLeT_3)]
    have h2 : h * sc.T ^ 9 ≤ h ^ 9 * sc.T ^ 9 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hh1Impl (by norm_num)) (by positivity)
    rw [mul_pow]
    linarith
  have hMulEqOneLeMulOfOneLeOfOneLe : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  have hPowEqOneLeMulOfOneLeOfOneLe_12 : (1 : ℝ) ≤ h * sc.T ^ 8 := one_le_mul_of_one_le_of_one_le hh1Impl hderivPowAt
  have hAddLeFoldl : FamilyOperations.ElimBoundHRData (10 ^ 9 * h * sc.T ^ 8) sc.T (1 / sc.T) := by
    refine ⟨by linarith, hPowLeT_3, ?_, ?_, le_rfl, by rw [div_le_one hT0Impl]; exact coefficientNormInProof, ⟨sc.ω, ?_⟩⟩
    · have : sc.T ≤ sc.T ^ 8 := le_self_pow₀ coefficientNormInProof (by norm_num)
      linarith [mul_nonneg (show (0 : ℝ) ≤ 10 ^ 9 * h - 1 by linarith) (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)]
    · linarith [mul_nonneg (show (0 : ℝ) ≤ 10 ^ 9 * h - 1 by linarith) (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)]
    · calc (10 ^ 9 * h * sc.T ^ 8) ^ 140 ≤ ((h * sc.T) ^ 9) ^ 140 := pow_le_pow_left₀ hS0.le hSLeMul 140
        _ = (h * sc.T) ^ 1260 := by rw [← pow_mul]
        _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe (le_trans (by norm_num) hLeTransIdentity_82)
        _ ≤ sc.ω.Λ := hSet.hPowBound
  have hSqrtEqBy_21 : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ sc.T := by
    have h10Impl : Θ ^ 2 / 10 ≤ sc.T := (div_le_self (sq_nonneg Θ) (by norm_num)).trans hPowEqPowLePowRight_17
    exact hR0Impl.trans h10Impl
  have hMatrixMatrixEqBy : (matrixMatrix_3 h η m f (fun s => if s = 0 then e₀ else side) E) ≤ h * sc.T := by
    by_cases h0 : (matrixMatrix_3 h η m f (fun s => if s = 0 then e₀ else side) E) ≤ 0
    · linarith
    · push_neg at h0
      linarith [mul_le_mul_of_nonneg_right hN1 h0.le]
  have hDle : (matrixMatrix_3 h η m f (fun s => if s = 0 then e₀ else side) E) ≤ 10 ^ 9 * h * sc.T ^ 8 / 10 ^ 9 := by
    have e : 10 ^ 9 * h * sc.T ^ 8 / 10 ^ 9 = h * sc.T ^ 8 := by ring
    rw [e]
    have : sc.T ≤ sc.T ^ 8 := le_self_pow₀ coefficientNormInProof (by norm_num)
    linarith [mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ h by linarith)]
  have hLogNonneg_2 : sc.T ^ 6 * Real.log (10 ^ 9 * h * sc.T ^ 8) ≤ h / N := by
    have hl : Real.log (10 ^ 9 * h * sc.T ^ 8) ≤ 9 * Θ := by
      calc Real.log (10 ^ 9 * h * sc.T ^ 8) ≤ Real.log ((h * sc.T) ^ 9) := Real.log_le_log hS0 hSLeMul
        _ = 9 * Real.log (h * sc.T) := by rw [Real.log_pow]; norm_num
        _ ≤ 9 * Θ := by linarith [stepsInProof.hT]
    have h9Impl : 9 * Θ ≤ sc.T ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right ((by norm_num : (9 : ℝ) ≤ 100).trans sc.tEqLeSelfPowLe) hT0Impl.le]
    have inlInr : (0 : ℝ) < N := by linarith
    rw [le_div_iff₀ inlInr]
    calc sc.T ^ 6 * Real.log (10 ^ 9 * h * sc.T ^ 8) * N ≤ sc.T ^ 6 * (9 * Θ) * sc.T :=
          mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) hZmultiples_2 (by linarith)
            (mul_nonneg (by positivity) (by linarith))
      _ ≤ sc.T ^ 6 * sc.T ^ 2 * sc.T := by gcongr
      _ = sc.T ^ 9 := by ring
      _ ≤ h := hh
  have hq0Impl : ∀ b : Λ, artinLSeries_13 m (fun s => if s = 0 then e₀ else side) (toFunElim_9 hrm (Sum.inr b)) = 2 ^ e₀ := by
    intro b
    simp [artinLSeries_13, toFunElim_9]
  have logInProof_150 : ∀ b : Λ,
      Real.log (artinLSeries_13 m (fun s => if s = 0 then e₀ else side) (toFunElim_9 hrm (Sum.inr b)) : ℝ) ≤ Θ := by
    intro b
    rw [hq0Impl b]
    push_cast
    rw [Real.log_pow]
    have : (e₀ : ℝ) ≤ side := by exact_mod_cast he₀
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith [mul_le_mul_of_nonneg_right this h2]
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast stepsInProof.hNBound
  have hMaxLog : max (3 * (sc.n : ℝ) * Real.log sc.Y) (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) +
      30 * Real.log sc.T ≤ U := by
    have hb : ((sc.n : ℝ) + 2) * Real.log sc.Y ≤ 2 * Θ := by
      rcases le_total 0 (Real.log sc.Y) with hY | hY
      · linarith [mul_le_mul_of_nonneg_right hn2 hY]
      · linarith [mul_le_mul_of_nonneg_left hY (show (0 : ℝ) ≤ (sc.n : ℝ) + 2 by linarith)]
    have : max (3 * (sc.n : ℝ) * Real.log sc.Y) (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) ≤
        U - 30 * Real.log sc.T :=
      max_le (by linarith [mul_nonneg hcs0 hLogBound_42]) (by linarith [mul_nonneg hcs0 hLogBound_42])
    linarith
  have hQ : ∀ b : Λ, ∃ Q : ℕ, 0 < Q ∧
      (artinLSeries_13 m (fun s => if s = 0 then e₀ else side) (toFunElim_9 hrm (Sum.inr b)) : ℝ) * sc.T ^ 10 ≤ Q ∧
      max (3 * (sc.n : ℝ) * Real.log sc.Y) (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) ≤
        Real.log Q ∧ Real.log Q ≤ U := fun b =>
    BoxShearEstimates.logPos_26 (Nat.one_le_iff_ne_zero.2 (NeZero.ne _)) sc.tEqLeSelfPowLe
      (by linarith [logInProof_150 b, hW, mul_nonneg hcs0 hLogBound_42]) hMaxLog
  choose Q₀ hAevalGtElim hQq hPosOfNeZeroIdentity mvPowerSeriesPderiv_2 using hQ
  haveI : ∀ b, NeZero (Q₀ b) := fun b => ⟨(hAevalGtElim b).ne'⟩
  have J₀ : ∀ b : Λ, w.AtTopMeasureCondition sc (Q₀ b) (matrixOfApply_3 h η m f (toFunElim_9 hrm (Sum.inr b))) := fun b =>
    ((hSup _ (epInProof_3 b)).1 (Q₀ b) ((le_max_right _ _).trans (hPosOfNeZeroIdentity b)) ((mvPowerSeriesPderiv_2 b).trans hUT)).some
  have hA' := ResidueFamilyEstimates.inlGt_9 (e := (toFunElim_9 hrm).symm) S.y hQq
    (fun b => ⟨(le_max_left _ _).trans (hPosOfNeZeroIdentity b), mvPowerSeriesPderiv_2 b⟩) J₀ hA
  rw [← BoxShearEstimates.unfoldEqInProof_21] at hA'
  have hErrBound : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := Real.rpow_nonneg hT0Impl.le _
  have hAEqLeTrans : ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun i => matrixOfApply_3 h η m f (toFunElim_9 hrm (Sum.inl i))) (BoxShearEstimates.famZMod_12 (toFunElim_9 hrm) S.y)
      (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (2 * δ + ResidueFamilyEstimates.oneInProof sc 5) := by
    intro Q _ hQ' hQl J
    obtain ⟨hb, hd⟩ := hA' Q hQ' (fun α => ⟨(hQl α).1, (hQl α).2.trans (by linarith)⟩) J
    refine ⟨hb, fun A X modInProof => (hd A X modInProof).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))⟩
    linarith [mul_le_mul_of_nonneg_left hSqrtIdentity_16 hδ]
  have logHeightLeNum : FamilyOperations.RationalPointInProof (BoxShearEstimates.famZMod_12 (toFunElim_9 hrm) S.y) (Θ ^ 2) ((matrixMatrix_3 h η m f (fun s => if s = 0 then e₀ else side) E) + h / N) (o + sc.T ^ (-(19 / 20 : ℝ))) := by
    have hp := rationalPointPush hAddLeFoldl hSqrtEqBy_21 hDle (rationalPointComapSubmodule (BoxShearEstimates.boxInProof_15 (toFunElim_9 hrm)) S.rat)
    refine rationalPoint hp ?_ ?_ ?_
    · have : 1 / sc.T ≤ 1 := by rw [div_le_one hT0Impl]; exact coefficientNormInProof
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 2]
    · gcongr
    · have h2 := powBoundInProof_656 hPowEqLeTrans_4
      rw [show o + 2 * (1 / sc.T) = o + 2 / sc.T by ring]
      exact add_le_add le_rfl h2
  have valuationAlgebraMap_5 : FamilyOperations.CondSuccCondition (BoxShearEstimates.famZMod_12 (toFunElim_9 hrm) S.y) (FamImpl.productSubmodules fun a => (S.ζ (toFunElim_9 hrm (Sum.inl a))).toFamImpl)
      ((2 * ε + ResidueFamilyEstimates.oneInProof sc 5) * Real.sqrt (Fintype.card (DerivationParCondition m r Λ ⊕ ArtinLSeriesCarrier m r Λ))) := by
    have hn := CondSuccCondition.push (CondSuccCondition.comapSubmodule (BoxShearEstimates.boxInProof_15 (toFunElim_9 hrm)) S.isOpenMemTarget)
    intro X hX
    calc dist ((BoxShearEstimates.famZMod_12 (toFunElim_9 hrm) S.y).Y X)
          ((FamImpl.productSubmodules fun a => (S.ζ (toFunElim_9 hrm (Sum.inl a))).toFamImpl).Y X)
        = dist ((BoxShearEstimates.famZMod_12 (toFunElim_9 hrm) S.y).Y X)
          ((BoxShearEstimates.famZMod_12 (toFunElim_9 hrm) (FamImpl.productSubmodules fun α => (S.ζ α).toFamImpl)).Y X) := by
          rw [BoxShearEstimates.famIdentity_2 (toFunElim_9 hrm) _ X hX]
      _ ≤ ε * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) := hn X hX
      _ ≤ (2 * ε + ResidueFamilyEstimates.oneInProof sc 5) * Real.sqrt (Fintype.card (DerivationParCondition m r Λ ⊕ ArtinLSeriesCarrier m r Λ)) := by
          have h1 := mul_le_mul_of_nonneg_left hSqrtBound_9 hε0
          have h2 := mul_nonneg hErrBound (Real.sqrt_nonneg (Fintype.card (DerivationParCondition m r Λ ⊕ ArtinLSeriesCarrier m r Λ) : ℝ))
          linarith
  let s' : mvPolynomialInProof_2 w sc h η (fun a => matrixInProof_106 m f (toFunElim_9 hrm (Sum.inl a)))
      (fun a => artinLSeries_13 m (fun s => if s = 0 then e₀ else side) (toFunElim_9 hrm (Sum.inl a)))
      ((matrixMatrix_3 h η m f (fun s => if s = 0 then e₀ else side) E) + h / N) (Θ ^ 2) (o + sc.T ^ (-(19 / 20 : ℝ))) (2 * ε + ResidueFamilyEstimates.oneInProof sc 5) :=
    ⟨fun a => S.ζ (toFunElim_9 hrm (Sum.inl a)), fun a => S.good (toFunElim_9 hrm (Sum.inl a)),
      BoxShearEstimates.famZMod_12 (toFunElim_9 hrm) S.y, logHeightLeNum, valuationAlgebraMap_5⟩
  have hP : (fun a : DerivationParCondition m r Λ ⊕ ArtinLSeriesCarrier m r Λ => matrixInProof_106 m f (toFunElim_9 hrm (Sum.inl a))) =
      fun α => MatrixInProof.matrixInProof_42 (elimInProof_38 f α) := by
    funext a
    rcases a with k | i <;> rfl
  have hq : (fun a : DerivationParCondition m r Λ ⊕ ArtinLSeriesCarrier m r Λ =>
      artinLSeries_13 m (fun s => if s = 0 then e₀ else side) (toFunElim_9 hrm (Sum.inl a))) = fun _ => 2 ^ side := by
    funext a
    rcases a with ⟨α, hk⟩ | ⟨α, h1, h2⟩
    · have h0 : (α.2 : ℕ) ≠ 0 := by omega
      simp [artinLSeries_13, toFunElim_9, h0]
    · have h0 : (α.2 : ℕ) ≠ 0 := by omega
      simp [artinLSeries_13, toFunElim_9, h0]
  exact ofApplyGt_2 hP hq s' hAEqLeTrans

end ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory
