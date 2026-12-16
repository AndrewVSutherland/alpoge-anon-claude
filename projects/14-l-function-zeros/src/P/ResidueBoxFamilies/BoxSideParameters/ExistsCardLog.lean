module
public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.PowBound4
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMatrix7
public import P.ResidueBoxFamilies.BoxSideParameters.MulBound
public import P.ResidueBoxFamilies.BoxSideParameters.MatrixIdentity2
public import P.ResidueBoxFamilies.BoxSideParameters.ExceptionalLeLogHeight
public import P.ResidueBoxFamilies.BoxSideParameters.LeTransMaxBound
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NSideTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

namespace EmCeilNonnegTheory

theorem existsSubringEm {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q q₁ : ℕ} [NeZero q]
    [NeZero q₁] {a b : σ → MatrixInProof} {θ c : ℝ≥0} {D R o ν e lo U δ δ₁ subringInProof_5 neZeroSubring em : ℝ}
    (S : NeZeroMatrixSubringBoxData w sc h η σ q q₁ a b θ c D R o ν e lo U δ δ₁ subringInProof_5 neZeroSubring em) {D' R' o' ν' e' U' δ' loInProof subringEm em' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hν : ν ≤ ν') (he : e ≤ e') (hU : U' ≤ U) (hδ : δ ≤ δ')
    (hδ₁ : δ₁ ≤ loInProof) (hΛ : neZeroSubring ≤ subringEm) (hem : em ≤ em') :
    Nonempty (NeZeroMatrixSubringBoxData w sc h η σ q q₁ a b θ c D' R' o' ν' e' lo U' δ' loInProof subringInProof_5 subringEm em') := by
  obtain ⟨ζ, hG, hN⟩ := S.isOpenMemTarget
  exact ⟨{ y := S.y
           rat := ArtinLSeries.FamilyOperations.rationalPoint S.rat hR hD ho
           filterLeB := S.filterLeB.trans hν
           isOpenMemTarget := ⟨ζ, hG, fun X hX => (hN X hX).trans (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))⟩
           abv := ArtinLSeries.BoxShearEstimates.artinLSeriesAct hU hδ S.abv
           upper := fun ζ₁ hζ₁ => ArtinLSeries.FamilyOperations.actInProof (S.upper ζ₁ hζ₁)
             (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
           mod := ArtinLSeries.FamilyOperations.hXValueNonneg S.mod hΛ hem }⟩

theorem oneBound_40 (sc : UltrafilterTendstoAtTopRepData) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra hNeInProof
    rw [Finset.not_nonempty_iff_eq_empty] at hNeInProof
    have h1 := sc.ω.expLeAdd
    rw [hNeInProof, Finset.sum_empty] at h1
    norm_num at h1
  have h7 := sc.ω.naturalInProof P hP
  have h1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ (P : ℕ))
  exact h1.trans (sc.existsComputableEffectiveCase P hP).2

theorem powLeOne_31 {sc : UltrafilterTendstoAtTopRepData} {Θ : ℝ} {c : ℕ} (hΘ : 1 ≤ Θ) (hc : 39366 ≤ c) (hT : Θ ^ c ≤ sc.T) :
    ResidueFamilyEstimates.oneInProof sc 9 * Θ ^ 2 ≤ 1 := by
  have hT0Impl : 0 < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have h1 : Θ ^ 2 ≤ sc.T ^ ((1 / 3 : ℝ) ^ 9) := by
    have hpowImpl : (Θ ^ 2) ^ (19683 : ℕ) ≤ sc.T := by
      rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hΘ (by omega)) hT
    have h2 := Real.rpow_le_rpow (by positivity) hpowImpl (by positivity : (0 : ℝ) ≤ ((19683 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h2
    convert h2 using 2; norm_num
  unfold ResidueFamilyEstimates.oneInProof
  rw [Real.rpow_neg hT0Impl.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hT0Impl _)]
  linarith

theorem powBoundInProof_1287 (sc : UltrafilterTendstoAtTopRepData) : 2 * sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(6 / 10 : ℝ)) := by
  have hT0Impl : 0 < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have e : sc.T ^ (-(6 / 10 : ℝ)) = sc.T ^ ((3 : ℝ) / 10) * sc.T ^ (-(9 / 10 : ℝ)) := by
    rw [← Real.rpow_add hT0Impl]; norm_num
  have hy0 : 0 ≤ sc.T ^ ((3 : ℝ) / 10) := Real.rpow_nonneg hT0Impl.le _
  have h10Impl : (sc.T ^ ((3 : ℝ) / 10)) ^ (10 : ℕ) = sc.T ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast (sc.T ^ ((3 : ℝ) / 10)) 10, ← Real.rpow_mul hT0Impl.le,
      show (3 : ℝ) / 10 * ((10 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2 : 2 ≤ sc.T ^ ((3 : ℝ) / 10) := by
    rcases lt_or_ge (sc.T ^ ((3 : ℝ) / 10)) 2 with hlt | hgeImpl
    · have h := pow_lt_pow_left₀ hlt hy0 (by norm_num : (10 : ℕ) ≠ 0)
      rw [h10Impl] at h
      have coefficientNormMvPolynomial : (100 : ℝ) ^ 3 ≤ sc.T ^ 3 := pow_le_pow_left₀ (by norm_num) sc.tEqLeSelfPowLe 3
      norm_num at h coefficientNormMvPolynomial
      linarith
    · exact hgeImpl
  rw [e]
  have h9Impl : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg hT0Impl.le _
  nlinarith

theorem powBoundInProof_832 {Θ y z : ℝ} {k : ℕ} (hΘ : 1 ≤ Θ) (h : y * k ≤ z) : (Θ ^ y) ^ k ≤ Θ ^ z := by
  rw [← Real.rpow_mul_natCast (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hΘ h

theorem powBoundInProof_1880 {Θ a C : ℝ} (hΘ : 100 ≤ Θ) (ha : 0 ≤ a) (hC : a + 1 ≤ C) : Θ ^ a + 20 ≤ Θ ^ C := by
  have hFrameIdentity_4 : 0 < Θ := by linarith
  have h1 : 1 ≤ Θ ^ a := Real.one_le_rpow (by linarith) ha
  have h2 : Θ ^ (a + 1) ≤ Θ ^ C := Real.rpow_le_rpow_of_exponent_le (by linarith) hC
  rw [Real.rpow_add_one hFrameIdentity_4.ne'] at h2
  nlinarith

theorem powBoundInProof_1282 {Θ C₅ : ℝ} (hΘ : 100 ≤ Θ) (hOneBound_52 : 1 ≤ C₅) :
    Θ ≤ Θ ^ (C₅ + 1) ∧ ∀ R : ℝ, R ≤ Θ → R + Θ ^ C₅ ≤ Θ ^ (C₅ + 1) := by
  have hFrameIdentity_4 : 0 < Θ := by linarith
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  have h1 : Θ ≤ Θ ^ C₅ := by simpa using Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 hOneBound_52
  have e : Θ ^ (C₅ + 1) = Θ ^ C₅ * Θ := Real.rpow_add_one hFrameIdentity_4.ne' C₅
  refine ⟨?_, fun R hR => ?_⟩
  · rw [e]; nlinarith
  · rw [e]; nlinarith

theorem matrixLeMul_13 {a : MatrixInProof} {η : ℝ} {m : ℕ} (ha : a.SubringLamCondition m 0 (logInProof_3 η)) (hη : 0 < η) (hLe_71 : η ≤ 1 / 10000) :
    MatrixInProof.wt (matrixInProof_111 a (1 / 2)) η m 0 (logInProof_3 η) ≤ 2 * m := by
  have hPolynomialGtAlgebraMap : 0 ≤ logInProof_3 η := by
    unfold logInProof_3; exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have h1 := matrixLeExp (matrixInProof_111 a (1 / 2)) (fun j k => tsub_le_self.trans (ha.2.1 j k)) hη.le m hPolynomialGtAlgebraMap
  have hexpImpl : Real.exp ((logInProof_3 η : ℝ) * η) ≤ 2 := by
    have hc := Int.ceil_lt_add_one (Real.log 1.8 / η)
    have hLogEqBy_42 : (logInProof_3 η : ℝ) * η ≤ Real.log 1.8 + η := by
      have h2 := mul_le_mul_of_nonneg_right hc.le hη.le
      rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
      unfold logInProof_3; exact h2
    have differentiableOnEqExp : η ≤ Real.log (10 / 9) := by
      have h3 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 10 / 9 by norm_num)
      norm_num at h3
      linarith
    calc Real.exp ((logInProof_3 η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + Real.log (10 / 9)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 2 := by rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]; norm_num
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc MatrixInProof.wt (matrixInProof_111 a (1 / 2)) η m 0 (logInProof_3 η) ≤ m * (Real.exp ((logInProof_3 η : ℝ) * η) - 1) := h1
    _ ≤ m * (2 - 1) := mul_le_mul_of_nonneg_left (by linarith) hm0
    _ ≤ 2 * m := by linarith

end EmCeilNonnegTheory

open EmCeilNonnegTheory

set_option maxHeartbeats 800000 in
theorem existsCardLog_2 (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (N' eq e₁ e₁' eq₂ e₃ : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ neZeroSubring em X : ℝ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → 1 ≤ x → PowLeNamesEtaBoxData c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) →
    c * Real.log (h * sc.T) ≤ sc.n / 100 → c * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) / 20 →
    1 ≤ r → (m : ℝ) ≤ sc.n → (r : ℝ) ≤ sc.n → ExpCondition_2 η m g → Nonempty σ₀ →
    k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ Θ →
    Θ ^ (25 * C) ≤ N' → (N' : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    (2 : ℝ) ^ e₁ * sc.T ^ 10 ≤ 2 ^ eq → (2 : ℝ) ^ eq₂ * sc.T ^ 10 ≤ 2 ^ eq →
    (2 : ℝ) ^ e₁' * sc.T ^ 10 ≤ 2 ^ e₁ → (2 : ℝ) ^ e₁' * sc.T ^ 10 ≤ 2 ^ eq₂ →
    (2 : ℝ) ^ e₃ * sc.T ^ 10 ≤ 2 ^ e₁' → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ e₃ →
    eq ≤ eq₂ + sc.n → eq * Real.log 2 ≤ Θ → η ≤ (eq * Real.log 2) ^ (-3 : ℝ) →
    1 ≤ R → R ≤ Θ → 0 ≤ D → N' * (D + sc.T ^ c) ≤ h * sc.T / 2 → 0 ≤ X →
    D ≤ h * (∑ α : σ₀ × Fin (r + 1), MatrixInProof.wt (matrixInProof_103 r (g α.1) α.2) η m 0 (logInProof_3 η)) * (eq * Real.log 2) +
      h * Fintype.card (σ₀ × Fin (r + 1)) * X →
    0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) / 2 → 0 ≤ e → e ≤ 1 / 4 → e * sc.n * (eq * Real.log 2) ^ 2 ≤ sc.n ^ 2 →
    0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 5 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ δ₁ → 0 ≤ em → 0 ≤ neZeroSubring → neZeroSubring + 20 ≤ sc.T ^ (1 / 100 : ℝ) →
    NeZeroMatrixSubringBoxData w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq) (2 ^ e₁) (fun α => matrixInProof_103 r (g α.1) α.2)
      (fun α => matrixInProof_139 r η k₀ α.2) (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) neZeroSubring em →
    Nonempty (NeZeroMatrixSubringBoxData w sc h η ((σ₀ × Fin N') × Fin (r + 1)) (2 ^ eq₂) (2 ^ e₃)
      (fun α => matrixInProof_111 (matrixInProof_103 r (g α.1.1) α.2) (1 / 2)) (fun α => matrixInProof_139 r η k₀ α.2) 0 (1 / 2)
      (h * (∑ α : (σ₀ × Fin N') × Fin (r + 1), MatrixInProof.wt (matrixInProof_111 (matrixInProof_103 r (g α.1.1) α.2) (1 / 2)) η m 0
          (logInProof_3 η)) * (eq₂ * Real.log 2) +
        C * h * Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) * (X + sc.n ^ 2))
      (Θ ^ C * N') (Real.sqrt N' * (o + 2 * sc.T ^ (-(9 / 10 : ℝ))))
      (C * Real.sqrt ((m + 1) * Fintype.card ((σ₀ × Fin N') × Fin (r + 1))))
      (C * (e + ResidueFamilyEstimates.oneInProof sc 9)) (3 * sc.n * Real.log sc.Y) (U - eq * Real.log 2 - c * Real.log sc.T)
      (C * (δ + ResidueFamilyEstimates.oneInProof sc 9)) (C * (δ₁ + em + ResidueFamilyEstimates.oneInProof sc 9)) (sc.T ^ (1 / 1000 : ℝ))
      (C * N' * (neZeroSubring + Θ ^ C)) (C * N' * em)) := by
  obtain ⟨hPowBoundMatrix, C₅, hOneBound_52, h₅⟩ := powBoundInProof_542 hH
  obtain ⟨hMatrixIdentity_240, C₆, hValueNonneg_59, h₆⟩ := existsNeZeroMatrix_19 hH
  refine ⟨max hPowBoundMatrix hMatrixIdentity_240, fun ce hce => ?_⟩
  obtain ⟨diagonalInProof_6, hLeOfMaxLeLeft_4⟩ := h₅ ce (le_of_max_le_left hce)
  obtain ⟨c₆, hAddBound_42⟩ := h₆ ce (le_of_max_le_right hce)
  refine ⟨(C₅ + 1) * C₆ + 4 * C₆ + C₅ + 6, by nlinarith [mul_nonneg (show (0 : ℝ) ≤ C₅ + 1 by linarith) (show (0 : ℝ) ≤ C₆ by linarith)], fun C hC => ?_⟩
  refine ⟨diagonalInProof_6 + c₆ + (⌈C₅⌉₊ + 1) * c₆ + 39367, fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g N' eq e₁ e₁' eq₂ e₃ k₀ D R o ν e U δ δ₁ neZeroSubring em X hS hx hSt hLogLeAdd_2 hLogBound_37 hr1
    hmn hrn hDepPos_3 hNeInProof hk₀ hexpImpl hLeTransIdentity_28 hPowIdentity_54 hq1Impl hq2Impl hq3 hq4 hPowEqLeSelfPow_4 hPowIdentity_29 heq heInProof hη hR1 hRBound_2 hD0 transcendentalZMod hX hDle hONonneg_2 ho he0 he
    residueEqZero_2 hValueNonneg extInProof hU2Impl hValueNonneg_65 hEmNeZero hValueNonneg_23 hΛ hUp
  haveI := hNeInProof
  have hΘ : (100 : ℝ) ≤ Θ := hSt.ge
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith only [hΘ]
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith only [hΘ]
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith only [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith only [coefficientNormInProof]
  have hPowBound_3 : Θ ^ c ≤ sc.T := hSt.pow_le
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans hS.hPowLeH
  have hhT : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  have hY : (1 : ℝ) ≤ sc.Y := oneBound_40 sc
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.nBound
  have hValuePos_37 : 0 < η := hSt.subringMembershipIdentity
  have hLe_71 : η ≤ 1 / 10000 := hSt.arithmeticPos
  have complexInProof_9 : diagonalInProof_6 ≤ c := by omega
  have hc6Impl : c₆ ≤ c := by omega
  have hPowEqPowLePowRight_130 : sc.T ^ diagonalInProof_6 ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof complexInProof_9
  have hLogEqLogNonneg_5 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hLogEqLogNonneg_78 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg hhT
  have hIntegrableGtMul : (C₅ + 1) * C₆ + 4 * C₆ + C₅ + 6 ≤ C := hC
  have hAddEqMulNonneg_13 : 0 ≤ (C₅ + 1) * C₆ := mul_nonneg (by linarith only [hOneBound_52]) (by linarith only [hValueNonneg_59])
  have hN1 : (1 : ℝ) ≤ N' := le_trans (Real.one_le_rpow hOneStrictBound_2 (by linarith only [hIntegrableGtMul, hAddEqMulNonneg_13, hValueNonneg_59, hOneBound_52])) hLeTransIdentity_28
  have inlInr : (0 : ℝ) ≤ N' := by linarith only [hN1]
  have hPowEqPowNonneg_20 : 0 ≤ sc.T ^ c := pow_nonneg hT0Impl.le c
  have hMulEqBy_117 : D ≤ h * sc.T := by
    have h1 : (N' : ℝ) * D ≤ N' * (D + sc.T ^ c) := mul_le_mul_of_nonneg_left (by linarith only [hPowEqPowNonneg_20]) inlInr
    linarith only [le_mul_of_one_le_left hD0 hN1, h1, transcendentalZMod, hhT]
  have hLogIdentity_299 : ∀ α : σ₀ × Fin (r + 1), (matrixInProof_103 r (g α.1) α.2).SubringLamCondition m 0 (logInProof_3 η) := fun α =>
    logInProof_37 hr1 (fun k => hDepPos_3.1 α.1 k) (fun k hk => logNonneg_16 hValuePos_37 hDepPos_3 α.1 k hk) α.2
  have hLogIdentity_266 : ∀ α : σ₀ × Fin (r + 1), (matrixInProof_139 r η k₀ α.2).SubringLamCondition r k₀ ⌈Real.log 2 / η⌉ := fun α =>
    matrixLog_6 hValuePos_37 hr1 hk₀ α.2
  have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
  have h31 : (2 : ℝ) ^ e₃ ≤ 2 ^ e₁' := le_trans (le_mul_of_one_le_right (by positivity) hExpBound_10) hPowEqLeSelfPow_4
  have hPowEqLeTrans_94 : (2 : ℝ) ^ e₁' ≤ 2 ^ eq₂ := le_trans (le_mul_of_one_le_right (by positivity) hExpBound_10) hq4
  have hY0Impl : (0 : ℝ) ≤ sc.Y := by linarith only [hY]
  have hLocGt : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₆ ≤ (2 : ℝ) ^ e₃ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hhT hc6Impl) (pow_nonneg hY0Impl _)) hPowIdentity_29
  have hPowEqLeTrans_19 : sc.Y ^ sc.n * (h * sc.T) ^ diagonalInProof_6 ≤ (2 : ℝ) ^ e₃ :=
    le_trans (mul_le_mul (pow_le_pow_right₀ hY (by omega)) (pow_le_pow_right₀ hhT complexInProof_9) (pow_nonneg (by linarith only [hhT]) _)
      (pow_nonneg hY0Impl _)) hPowIdentity_29
  have hExpEqBy_11 : ResidueFamilyEstimates.oneInProof sc 9 * Θ ^ 2 ≤ 1 := powLeOne_31 hOneStrictBound_2 (by omega) hPowBound_3
  have hRpowNonnegIdentity_5 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 9 := Real.rpow_nonneg hT0Impl.le _
  have hTBound_3 : (4 : ℝ) ≤ Θ ^ 2 := by nlinarith only [hΘ]
  have hEm : ResidueFamilyEstimates.oneInProof sc 9 ≤ 1 / 4 := by nlinarith only [hExpEqBy_11, hTBound_3, hRpowNonnegIdentity_5]
  have hPowLeT_3 := powBoundInProof_1287 sc
  have hPowEqZpowNonneg_3 : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg hT0Impl.le _
  have hPowEqTEq : 0 ≤ sc.T ^ (-(6 / 10 : ℝ)) := Real.rpow_nonneg hT0Impl.le _
  have hPowEqRpowNonneg_12 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hT0Impl.le _
  have hLogIdentity_267 : (diagonalInProof_6 : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast complexInProof_9) hLogEqLogNonneg_5
  have hLogEqMulNonneg_32 : 0 ≤ (diagonalInProof_6 : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) hLogEqLogNonneg_5
  obtain ⟨hPowBound_170, ofComplexInProof_7⟩ := powBoundInProof_1282 hΘ hOneBound_52
  have hcR : (C₅ + 1) * (c₆ : ℝ) ≤ (c : ℝ) := by
    have h1 : (⌈C₅⌉₊ + 1) * c₆ ≤ c := by omega
    have h2 : ((⌈C₅⌉₊ : ℝ) + 1) * c₆ ≤ c := by exact_mod_cast h1
    have h3 : C₅ ≤ (⌈C₅⌉₊ : ℝ) := Nat.le_ceil C₅
    nlinarith only [h2, h3, (Nat.cast_nonneg c₆ : (0 : ℝ) ≤ c₆)]
  have hPowIdentity_828 : (Θ ^ (C₅ + 1)) ^ c₆ ≤ sc.T :=
    ((powBoundInProof_832 hOneStrictBound_2 hcR).trans_eq (Real.rpow_natCast Θ c)).trans hPowBound_3
  have hPowIdentity_504 : (Θ ^ (C₅ + 1)) ^ 25 ≤ (N' : ℝ) :=
    (powBoundInProof_832 hOneStrictBound_2 (show (C₅ + 1) * ((25 : ℕ) : ℝ) ≤ 25 * C by push_cast; linarith only [hIntegrableGtMul, hAddEqMulNonneg_13, hValueNonneg_59, hOneBound_52])).trans hLeTransIdentity_28
  have hPowEqBy_595 : (Θ ^ (C₅ + 1)) ^ C₆ + 20 ≤ Θ ^ C := by
    rw [← Real.rpow_mul hFrameIdentity_4.le]; exact powBoundInProof_1880 hΘ hAddEqMulNonneg_13 (by linarith only [hIntegrableGtMul, hValueNonneg_59, hOneBound_52])
  have hCardIdentity_179 : PowLeNamesEtaBoxData diagonalInProof_6 Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) :=
    ⟨hSt.ge, (pow_le_pow_right₀ hOneStrictBound_2 complexInProof_9).trans hSt.pow_le, hSt.names, hSt.eta, hSt.oneLeMulOfOneLeOfOneLe, hSt.hT, hSt.subringMembershipIdentity,
      hSt.arithmeticPos, hSt.hNBound⟩
  have hCardIdentity_160 : PowLeNamesEtaBoxData c₆ (Θ ^ (C₅ + 1)) sc h η (Fintype.card (σ₀ × Fin (r + 1))) :=
    ⟨by linarith only [hΘ, hPowBound_170], hPowIdentity_828, hSt.names.trans hPowBound_170, hSt.eta.trans hPowBound_170, hSt.oneLeMulOfOneLeOfOneLe.trans hPowBound_170, hSt.hT.trans hPowBound_170,
      hSt.subringMembershipIdentity, hSt.arithmeticPos, hSt.hNBound⟩
  obtain ⟨NumberFieldFinrankCondition_7⟩ := hLeOfMaxLeLeft_4 Θ B x w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq) (2 ^ e₁) (2 ^ e₁') (2 ^ eq₂) (2 ^ e₃)
    (fun α => matrixInProof_103 r (g α.1) α.2) (fun α => matrixInProof_139 r η k₀ α.2) m r k₀ D R o ν e U δ δ₁
    (sc.T ^ (1 / 1000 : ℝ)) neZeroSubring em (ArtinLSeries.CutOutInWeightImpl.PostCarrier.leTransMaxBound hx complexInProof_9 hS) hCardIdentity_179 hmn hrn hLogIdentity_299 hLogIdentity_266 hk₀ hexpImpl
    (by exact_mod_cast hq1Impl) (by exact_mod_cast hq2Impl) (by exact_mod_cast hq3) (by exact_mod_cast hq4)
    (by exact_mod_cast hPowEqLeSelfPow_4) (by exact_mod_cast hPowEqLeTrans_19) (by push_cast; rw [Real.log_pow]; exact heInProof) hR1 hRBound_2
    inferInstance hD0 hMulEqBy_117 rfl hONonneg_2 (by linarith only [ho, hPowEqTEq]) hValueNonneg (by linarith only [extInProof, hPowEqRpowNonneg_12]) hU2Impl hValueNonneg_65 hEmNeZero
    hValueNonneg_23 he0 (by linarith only [he]) (by linarith only [hΛ]) hUp
  have hPowIdentity_947 : (N' : ℝ) * (D + sc.T ^ diagonalInProof_6) ≤ h * sc.T / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hPowEqPowLePowRight_130]) inlInr).trans transcendentalZMod
  have hLogEqBy_58 : (c₆ : ℝ) * Real.log (h * sc.T) ≤ sc.n := by
    have h1 : (c₆ : ℝ) * Real.log (h * sc.T) ≤ c * Real.log (h * sc.T) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc6Impl) hLogEqLogNonneg_78
    linarith only [h1, hLogLeAdd_2, hn1]
  have hPowEqAddNonneg_2 : 0 ≤ D + sc.T ^ diagonalInProof_6 := add_nonneg hD0 (pow_nonneg hT0Impl.le _)
  have hPowEqBy_644 : D + sc.T ^ diagonalInProof_6 ≤ h * sc.T := by
    linarith only [le_mul_of_one_le_left hPowEqAddNonneg_2 hN1, hPowIdentity_947, hhT]
  obtain ⟨CharZeroSubmoduleCondition⟩ := hAddBound_42 (Θ ^ (C₅ + 1)) B x w sc h η sc.n m r σ₀ N' eq eq₂ (2 ^ e₃) k₀
    (fun α => matrixInProof_103 r (g α.1) α.2) (fun α => matrixInProof_139 r η k₀ α.2) (D + sc.T ^ diagonalInProof_6) (R + Θ ^ C₅)
    (o + sc.T ^ (-(9 / 10 : ℝ))) (C₅ * Real.sqrt ((m + 1) * Fintype.card (σ₀ × Fin (r + 1))))
    (e + ResidueFamilyEstimates.oneInProof sc 9) (U - diagonalInProof_6 * Real.log sc.T) (δ + ResidueFamilyEstimates.oneInProof sc 9) (C₅ * δ₁ + C₅ * em + ResidueFamilyEstimates.oneInProof sc 9)
    (sc.T ^ (1 / 1000 : ℝ)) (neZeroSubring + 20) em (ArtinLSeries.CutOutInWeightImpl.PostCarrier.leTransMaxBound hx hc6Impl hS) rfl hCardIdentity_160 hPowIdentity_504 hPowIdentity_54 hPowIdentity_947 hmn
    hValuePos_37 hLe_71 hLogIdentity_299 hLogIdentity_266 hk₀ hLogEqBy_58 (hLocGt.trans (h31.trans hPowEqLeTrans_94)) hη (hexpImpl.trans hPowBound_170) hq2Impl
    (by exact_mod_cast hPowEqLeSelfPow_4.trans hPowEqLeTrans_94) (by exact_mod_cast hLocGt) (heInProof.trans hPowBound_170)
    (by linarith only [hR1, Real.rpow_nonneg hFrameIdentity_4.le C₅]) (ofComplexInProof_7 R hRBound_2) hNeInProof hrn rfl hPowEqAddNonneg_2 hPowEqBy_644
    (by linarith only [he0, hRpowNonnegIdentity_5]) (by linarith only [he, hEm]) (by linarith only [hONonneg_2, hPowEqZpowNonneg_3])
    (by linarith only [ho, hPowLeT_3]) (by linarith only [hValueNonneg, hRpowNonnegIdentity_5]) (by linarith only [extInProof, hLogIdentity_267, hLogBound_37, hPowEqRpowNonneg_12])
    (by linarith only [hU2Impl, hLogEqMulNonneg_32])
    (add_nonneg (add_nonneg (mul_nonneg (by linarith only [hOneBound_52]) hValueNonneg_65) (mul_nonneg (by linarith only [hOneBound_52]) hEmNeZero)) hRpowNonnegIdentity_5)
    hEmNeZero (by linarith only [hValueNonneg_23]) hΛ NumberFieldFinrankCondition_7
  have hsq : (1 : ℝ) ≤ Real.sqrt N' := Real.one_le_sqrt.mpr hN1
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hLogEqLogNonneg_28 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL0Impl : 0 ≤ (eq : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) hLogEqLogNonneg_28
  have hL : (eq : ℝ) * Real.log 2 ≤ eq₂ * Real.log 2 + sc.n := by
    have h1 : (eq : ℝ) ≤ eq₂ + sc.n := by exact_mod_cast heq
    have h2 : (sc.n : ℝ) * Real.log 2 ≤ sc.n := mul_le_of_le_one_right (by linarith only [hn1]) hLogIdentity_3
    nlinarith only [h1, h2, hLogEqLogNonneg_28]
  have isNilpotentInProof_21 : ResidueFamilyEstimates.oneInProof sc 9 * sc.n * ((eq : ℝ) * Real.log 2) ^ 2 ≤ (sc.n : ℝ) ^ 2 := by
    have hLBound_3 : ((eq : ℝ) * Real.log 2) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ hL0Impl heInProof 2
    calc ResidueFamilyEstimates.oneInProof sc 9 * sc.n * ((eq : ℝ) * Real.log 2) ^ 2 ≤ ResidueFamilyEstimates.oneInProof sc 9 * sc.n * Θ ^ 2 :=
          mul_le_mul_of_nonneg_left hLBound_3 (mul_nonneg hRpowNonnegIdentity_5 (by linarith only [hn1]))
      _ = sc.n * (ResidueFamilyEstimates.oneInProof sc 9 * Θ ^ 2) := by ring
      _ ≤ sc.n * 1 := mul_le_mul_of_nonneg_left hExpEqBy_11 (by linarith only [hn1])
      _ ≤ (sc.n : ℝ) ^ 2 := by nlinarith only [hn1]
  have hX2 : 0 ≤ X + (sc.n : ℝ) ^ 2 := add_nonneg hX (sq_nonneg _)
  refine existsSubringEm CharZeroSubmoduleCondition ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine le_trans (ArtinLSeries.RampProfiles.HDHNTheory.exceptionalLeLogHeight (σ₀ := σ₀) (r := r) (N' := N')
      (fun α => MatrixInProof.wt (matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2)) η m 0 (logInProof_3 η))
      (fun α => MatrixInProof.wt (matrixInProof_146 (matrixInProof_103 r (g α.1) α.2) (1 / 2)) η m 0 (logInProof_3 η))
      (fun α => MatrixInProof.wt (matrixInProof_103 r (g α.1) α.2) η m 0 (logInProof_3 η)) (by linarith only [hh1Impl]) hN1 hX hL hn1 hmn he0 residueEqZero_2
      hRpowNonnegIdentity_5 isNilpotentInProof_21 (hPowEqPowLePowRight_130.trans hS.hPowLeH) (by linarith only [hValueNonneg_59]) hDle (fun α => matrixIdentity_604 _ _ _ _ _ _)
      (fun α => ⟨valueNonneg_26 _ hValuePos_37.le _ _ _, matrixLeMul_13 (hLogIdentity_299 α) hValuePos_37 hLe_71⟩)) ?_
    have h1 : (4 * C₆ + 4) * h * (Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) : ℝ) * (X + (sc.n : ℝ) ^ 2) ≤
        C * h * (Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) : ℝ) * (X + (sc.n : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ hX2
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right (by linarith only [hIntegrableGtMul, hAddEqMulNonneg_13, hOneBound_52, hValueNonneg_59]) (by linarith only [hh1Impl])
    linarith only [h1]
  · exact mul_le_mul_of_nonneg_right (by linarith only [hPowEqBy_595]) inlInr
  · nlinarith only [mul_le_mul_of_nonneg_right hsq hPowEqZpowNonneg_3]
  · exact mul_le_mul_of_nonneg_right (by linarith only [hIntegrableGtMul, hAddEqMulNonneg_13, hOneBound_52, hValueNonneg_59]) (Real.sqrt_nonneg _)
  · have h1 := mul_le_mul_of_nonneg_right (show C₆ + 1 ≤ C by linarith only [hIntegrableGtMul, hAddEqMulNonneg_13, hOneBound_52, hValueNonneg_59]) (add_nonneg he0 hRpowNonnegIdentity_5)
    linarith only [h1, he0]
  · have h1 : ((diagonalInProof_6 : ℝ) + c₆) * Real.log sc.T ≤ c * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : diagonalInProof_6 + c₆ ≤ c)) hLogEqLogNonneg_5
    linarith only [h1]
  · have h1 := mul_le_mul_of_nonneg_right (show C₆ + 1 ≤ C by linarith only [hIntegrableGtMul, hAddEqMulNonneg_13, hOneBound_52, hValueNonneg_59]) (add_nonneg hValueNonneg hRpowNonnegIdentity_5)
    linarith only [h1, hValueNonneg]
  · have h1 := mul_le_mul_of_nonneg_right (show C₅ ≤ C by linarith only [hIntegrableGtMul, hAddEqMulNonneg_13, hValueNonneg_59, hOneBound_52]) (add_nonneg hValueNonneg_65 hEmNeZero)
    have h2 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ C by linarith only [hIntegrableGtMul, hAddEqMulNonneg_13, hValueNonneg_59, hOneBound_52]) hRpowNonnegIdentity_5
    linarith only [h1, h2]
  · have h1 : neZeroSubring + 20 + (Θ ^ (C₅ + 1)) ^ C₆ ≤ neZeroSubring + Θ ^ C := by linarith only [hPowEqBy_595]
    have h2 : C₆ * (N' : ℝ) ≤ C * N' := mul_le_mul_of_nonneg_right        (by linarith only [hIntegrableGtMul, hAddEqMulNonneg_13, hOneBound_52, hValueNonneg_59]) inlInr
    exact mul_le_mul h2 h1 (by linarith only [hValueNonneg_23, Real.rpow_nonneg   (Real.rpow_nonneg hFrameIdentity_4.le (C₅ + 1)) C₆])
      (mul_nonneg (by linarith only [hIntegrableGtMul, hAddEqMulNonneg_13, hValueNonneg_59, hOneBound_52]) inlInr)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hIntegrableGtMul, hAddEqMulNonneg_13, hOneBound_52, hValueNonneg_59]) inlInr) hEmNeZero

end ArtinLSeries.RampProfiles.NSideTheory
