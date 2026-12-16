module
public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroSubring
public import P.ResidueBoxFamilies.RationalPointProperty.Split
public import P.ResidueBoxFamilies.BoxSideParameters.MatrixIdentity2
public import P.ResidueBoxFamilies.BoxSideParameters.ExistsEm

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NSideTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

private theorem logNonneg_91 {σ₀ : Type} {η : ℝ} {m : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hD : ExpCondition_2 η m g)
    (a : σ₀) : ∀ k, g a k ≠ 0 → 0 ≤ k ∧ k < logInProof_3 η := by
  intro k hk
  obtain ⟨h1, h2⟩ := hD.2 a k hk
  constructor
  · by_contra hneg
    have hk1Impl : k ≤ -1 := by omega
    have hk2Impl : (k : ℝ) ≤ -1 := by exact_mod_cast hk1Impl
    have hk3 : (k : ℝ) * η < 0 := by nlinarith
    have hPowLeT_2 := Real.exp_lt_exp.mpr hk3
    rw [Real.exp_zero] at hPowLeT_2
    norm_num at h1
    linarith
  · have hl := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp] at hl
    have memComplSingletonIff_4 : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
    have h3 : (k : ℝ) + 1 < Real.log 1.8 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    have h4 : Real.log 1.8 / η ≤ (logInProof_3 η : ℝ) := by
      unfold logInProof_3
      exact Int.le_ceil _
    have h5 : ((k + 1 : ℤ) : ℝ) < ((logInProof_3 η : ℤ) : ℝ) := by
      push_cast
      linarith
    have h6Impl : k + 1 < logInProof_3 η := by exact_mod_cast h5
    omega

private theorem sumIdentity_606 {σ₀ : Type} [Fintype σ₀] {r : ℕ} (f : σ₀ × Fin (r + 1) → ℝ) (N : ℕ) :
    ∑ α : (σ₀ × Fin N) × Fin (r + 1), f (α.1.1, α.2) = (N : ℝ) * ∑ α : σ₀ × Fin (r + 1), f α := by
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.mul_sum]

private theorem leTransMaxBound_2 {ce c c' : ℕ} {B x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h : ℝ} (hx : 1 ≤ x) (hc : c ≤ c')
    (hs : RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c' B x sc h) : RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hG : (1 : ℝ) ≤ sc.G := hT.trans sc.maxBound
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans hs.hPowLeH
  have hhT : (1 : ℝ) ≤ h * sc.T := by nlinarith
  refine ⟨(pow_le_pow_right₀ hx hc).trans hs.tEqLeSelfPowLe, hs.addBound_6, hs.hLe_13, (pow_le_pow_right₀ hT hc).trans hs.hPowLeH,
    (pow_le_pow_right₀ hhT hc).trans hs.mulBoundInProof_2, (pow_le_pow_right₀ hhT hc).trans hs.hPowBound, hs.realInProof_7, ?_, hs.powBoundInProof_17,
    hs.hLogBound_5, (pow_le_pow_right₀ hhT hc).trans hs.hPowBound_5, (pow_le_pow_right₀ hG hc).trans hs.hPowBound_15, hs.fderivEqElim, hs.hMulBound_3⟩
  have hz : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hT hc)
  intro P hP
  obtain ⟨h1, h2⟩ := hs.thin P hP
  refine ⟨h1, h2.trans ?_⟩
  have : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem inrInlLeAdd_2 {P K Wo L h X D inrInl periodPair_4 C C₇ : ℝ} (hP : 1 ≤ P) (hK : 1 ≤ K) (hh : 0 ≤ h)
    (hX : 0 ≤ X) (hOneBound_60 : 1 ≤ C₇) (hC : 10 * C₇ + 200 ≤ C) (hD : D ≤ h * Wo * L + h * K * X) (isPreconnectedInProof_12 : inrInl ≤ h)
    (hSubmoduleLeH : periodPair_4 ≤ 2 * h) :
    P * (10 * (D + inrInl)) + periodPair_4 ≤ h * (P * (10 * Wo)) * L + C * h * (P * K) * (X + 1) := by
  have hP0 : 0 ≤ P := by linarith
  have a1 : P * D ≤ P * (h * Wo * L + h * K * X) := mul_le_mul_of_nonneg_left hD hP0
  have a2 : P * inrInl ≤ P * h := mul_le_mul_of_nonneg_left isPreconnectedInProof_12 hP0
  have a4Impl : 1 ≤ P * K := one_le_mul_of_one_le_of_one_le hP hK
  have hPK : 0 ≤ h * (P * K) := mul_nonneg hh (by linarith)
  have ackBound_2 : h ≤ h * (P * K) := le_mul_of_one_le_right hh a4Impl
  have ackBound_3 : P * h ≤ h * (P * K) := by
    have := mul_le_mul_of_nonneg_left hK (mul_nonneg hP0 hh)
    nlinarith [this]
  have a7 : 0 ≤ (C - 12) * (h * (P * K) * (X + 1)) :=
    mul_nonneg (by linarith) (mul_nonneg hPK (by linarith))
  have ackBound_5 : 0 ≤ 2 * (h * (P * K) * X) := mul_nonneg (by norm_num) (mul_nonneg hPK hX)
  nlinarith [a1, a2, ackBound_2, ackBound_3, a7, ackBound_5]

set_option maxHeartbeats 800000 in
theorem existsNCard (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (N'' eq₂ e₃ : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ neZeroSubring em X : ℝ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → 1 ≤ x → PowLeNamesEtaBoxData c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) →
    c * Real.log (h * sc.T) ≤ sc.n / 100 →
    0 < β → β ≤ 1 / 500 → 1 ≤ r → r ≤ m → (m : ℝ) ≤ sc.n → ExpCondition_2 η m g →
    (∀ α k, ExpCondition_12 η β k → r ≤ g α k) → Nonempty σ₀ → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ Θ →
    (2 : ℝ) ^ e₃ * sc.T ^ 10 ≤ 2 ^ eq₂ → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ 2 ^ e₃ → eq₂ * Real.log 2 ≤ Θ →
    1 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * sc.T → 0 ≤ X →
    D ≤ h * (∑ α : σ₀ × Fin (r + 1), MatrixInProof.wt (matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2)) η m 0 (logInProof_3 η)) *
        (eq₂ * Real.log 2) + h * Fintype.card (σ₀ × Fin (r + 1)) * X →
    (10 * R + Θ ^ C) ^ 2 ≤ N'' → (N'' : ℝ) ≤ sc.T → N'' * (10 * (D + sc.T ^ c)) ≤ h * sc.T ^ 2 / 10 ^ 9 →
    0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ e → e ≤ 1 → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ δ₁ → 0 ≤ em → 0 ≤ neZeroSubring → neZeroSubring ≤ sc.T ^ (1 / 100 : ℝ) →
    NeZeroMatrixSubringBoxData w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq₂) (2 ^ e₃) (fun α => matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2))
      (fun α => matrixInProof_139 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) neZeroSubring em →
    ∃ S : NeZeroMatrixToNNRealData w sc h η β r (σ₀ × Fin N'') (2 ^ eq₂) (2 ^ e₃) (fun α => matrixInProof_197 r (g α.1.1) α.2) k₀
        (h * (∑ α : (σ₀ × Fin N'') × Fin (r + 1), MatrixInProof.wt (matrixInProof_197 r (g α.1.1) α.2) η r 0
            ⌈Real.log 1.9 / η⌉) * (eq₂ * Real.log 2) +
          C * h * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) * (X + 1))
        (C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))) * Real.log sc.T)
        (10 * Real.sqrt N'' * (o + sc.T ^ (-(9 / 10 : ℝ))))
        (C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))))
        (3 * sc.n * Real.log sc.Y) (U - C * r - c * Real.log sc.T) (10 * δ + ResidueFamilyEstimates.oneInProof sc 9)
        (C * δ₁ + C * em + ResidueFamilyEstimates.oneInProof sc 9) (sc.T ^ (1 / 1000 : ℝ)) (N'' * (10 * neZeroSubring + 300)) (10 * N'' * em),
      ∃ ζ : ∀ α : (σ₀ × Fin N'') × Fin (r + 1), NeZeroFamZModCellData w sc (2 ^ eq₂) ((matrixInProof_197 r (g α.1.1) α.2).of_applyInProof h η),
        (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) ∧
        CondSuccCondition S.y (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)
          ((10 * e + ResidueFamilyEstimates.oneInProof sc 9) * Real.sqrt (Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)))) := by
  obtain ⟨naturalInProof_34, C₇, hOneBound_60, hSumIdentityEqLeCeil⟩ := existsNeZeroSubring hH
  refine ⟨naturalInProof_34, fun ce hce => ?_⟩
  obtain ⟨hComputableGt_3, hAddIdentity_58⟩ := hSumIdentityEqLeCeil ce hce
  refine ⟨10 * C₇ + 200, by linarith, fun C hIntegrableGtMul => ?_⟩
  refine ⟨max (max (hComputableGt_3 + 1) 300) (⌈C₇⌉₊ + 2), fun cc hcc => ?_⟩
  have hAddEqLeTrans_5 : hComputableGt_3 + 1 ≤ cc := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hcc
  have hLeTransIdentity_130 : 300 ≤ cc := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hcc
  have hAddEqLeTrans_6 : ⌈C₇⌉₊ + 2 ≤ cc := le_trans (le_max_right _ _) hcc
  intro Θ B x w sc h η β m r σ₀ _ _ g N'' eq₂ e₃ k₀ D R o ν e U δ δ₁ neZeroSubring em X
    hS hx hSt hcnImpl filterInProof_54 hAddBound_15 hr1 hrm hmn integralNormalizationInProof hIcoInclusion hNeInProof hk₀ nInProof_11 hq hq₁ heq R1Impl nInProof_10 D0Impl nInProof_7 xNeZeroIsHomogeneousXNotMem hDt hNLeM nInProof_9 transcendentalZMod
    starIdentitySubEqAddNeg hIsOfFinOrderEqBy e0 e1 δ0 U1Impl U2Impl matrixInj_5 matrixInj_2 matrixInj_4 matrixInj_3 hUp
  have hNInProof_7 : hComputableGt_3 ≤ cc := by omega
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hLtOfLtOfLeIdentity : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hSt.ge
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hPowIdentity_43 : ∀ k, k ≤ cc → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ hOneStrictBound_2 hk).trans hSt.pow_le
  have hPowBound_3 : Θ ≤ sc.T := by simpa using hPowIdentity_43 1 (by omega)
  have hMaxIdentity : ∀ k, k ≤ cc → sc.T ^ k ≤ h := fun k hk => (pow_le_pow_right₀ coefficientNormInProof hk).trans hS.hPowLeH
  have hh1Impl : (1 : ℝ) ≤ h := by simpa using hMaxIdentity 0 (by omega)
  have hLtOfLtOfLeIdentity_3 : (0 : ℝ) < h := by linarith
  have hMulEqOneLeMulOfOneLeOfOneLe : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  have hValueNonneg_21 := hSt.subringMembershipIdentity
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hErrBound : 0 ≤ ResidueFamilyEstimates.oneInProof sc 9 := by
    unfold ResidueFamilyEstimates.oneInProof
    exact Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
  set K : ℝ := (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) with hK
  have hK1 : (1 : ℝ) ≤ K := by
    have : 0 < Fintype.card (σ₀ × Fin (r + 1)) := Fintype.card_pos
    rw [hK]
    exact_mod_cast this
  have hcard : ((Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) : ℕ) : ℝ) = N'' * K := by
    rw [hK]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  set a : ℝ := ((r : ℝ) + 1) * K with ha
  have ha1Impl : (1 : ℝ) ≤ a := by
    have : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    exact one_le_mul_of_one_le_of_one_le this hK1
  have hsa : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1Impl
  have hsnInProof := leTransMaxBound_2 hx hNInProof_7 hS
  have hCardIdentity_136 : PowLeNamesEtaBoxData hComputableGt_3 Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) :=
    { hSt with pow_le := (pow_le_pow_right₀ hOneStrictBound_2 hNInProof_7).trans hSt.pow_le }
  have hq' : ((2 ^ e₃ : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ eq₂ : ℕ) : ℝ) := by
    push_cast
    exact hq
  have realInProof_85 : sc.Y ^ sc.n * (h * sc.T) ^ hComputableGt_3 ≤ ((2 ^ e₃ : ℕ) : ℝ) := by
    push_cast
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe hNInProof_7) hY).trans hq₁
    · have h1 : sc.Y ^ sc.n * (h * sc.T) ^ hComputableGt_3 < 0 := mul_neg_of_neg_of_pos hY (pow_pos (by linarith) _)
      have h2 : (0 : ℝ) ≤ 2 ^ e₃ := by positivity
      linarith
  have logInProof_150 : Real.log ((2 ^ eq₂ : ℕ) : ℝ) ≤ Θ := by
    push_cast
    rw [Real.log_pow]
    exact heq
  have hrn : (r : ℝ) ≤ sc.n := le_trans (by exact_mod_cast hrm) hmn
  obtain ⟨hNInProof_20, ζ, hζ, valuationAlgebraMap_5⟩ := hAddIdentity_58 Θ B x w sc h η β m r σ₀ g (2 ^ eq₂) (2 ^ e₃) k₀ D R o ν e U δ δ₁
    (sc.T ^ (1 / 1000 : ℝ)) neZeroSubring em hsnInProof hCardIdentity_136 filterInProof_54 hAddBound_15 hValueNonneg_21 hSt.arithmeticPos hr1 integralNormalizationInProof hIcoInclusion hk₀ hmn nInProof_11 hq' realInProof_85 logInProof_150
    R1Impl nInProof_10 hNeInProof hrn rfl D0Impl nInProof_7 starIdentitySubEqAddNeg hIsOfFinOrderEqBy δ0 U1Impl U2Impl matrixInj_5 matrixInj_2 matrixInj_4 e0 e1 matrixInj_3 hUp
  have hLeTransIdentity_12 : (1 : ℝ) ≤ N'' := by
    have h1 : (0 : ℝ) ≤ Θ ^ C := Real.rpow_nonneg (by linarith) _
    exact (one_le_pow₀ (by linarith)).trans hNLeM
  have hN1 : 1 ≤ N'' := by exact_mod_cast hLeTransIdentity_12
  have hsN : 1 ≤ Real.sqrt N'' := Real.one_le_sqrt.mpr hLeTransIdentity_12
  have hNNRealEqBy : Real.sqrt ((r + 1) * ((Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) : ℕ) : ℝ)) =
      Real.sqrt N'' * Real.sqrt a := by
    rw [hcard, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    congr 1
    rw [ha]
    ring
  have hCardLeR : ElimBoundHRData (h * sc.T ^ 2) sc.T (1 / sc.T) := by
    have subgroupInProof_18 : sc.T ^ 6 ≤ h := hMaxIdentity 6 (by omega)
    have coefficientNormInProof_3 : (100 : ℝ) ^ 5 ≤ sc.T :=
      (pow_le_pow_left₀ (by norm_num) hΘ 5).trans (hPowIdentity_43 5 (by omega))
    have hPowEqLeSelfPow_14 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ coefficientNormInProof (by norm_num)
    have hPowEqLeTrans_32 : sc.T ^ 2 ≤ h * sc.T ^ 2 := le_mul_of_one_le_left (pow_nonneg hLtOfLtOfLeIdentity.le 2) hh1Impl
    refine ⟨by linarith, by norm_num at coefficientNormInProof_3 ⊢; linarith, by linarith, ?_, le_refl _, ?_, ⟨sc.ω, ?_⟩⟩
    · have e8 : sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
      rw [e8]
      exact mul_le_mul_of_nonneg_right subgroupInProof_18 (by positivity)
    · rw [div_le_one hLtOfLtOfLeIdentity]
      exact coefficientNormInProof
    · have e1 : h * sc.T ^ 2 ≤ (h * sc.T) ^ 2 := by
        calc h * sc.T ^ 2 ≤ h * (h * sc.T ^ 2) :=
              le_mul_of_one_le_left (mul_nonneg hLtOfLtOfLeIdentity_3.le (pow_nonneg hLtOfLtOfLeIdentity.le 2)) hh1Impl
          _ = (h * sc.T) ^ 2 := by ring
      calc (h * sc.T ^ 2) ^ 140 ≤ ((h * sc.T) ^ 2) ^ 140 :=
            pow_le_pow_left₀ (mul_nonneg hLtOfLtOfLeIdentity_3.le (pow_nonneg hLtOfLtOfLeIdentity.le 2)) e1 _
        _ = (h * sc.T) ^ 280 := by rw [← pow_mul]
        _ ≤ (h * sc.T) ^ cc := pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe (by omega)
        _ ≤ sc.ω.Λ := hS.hPowBound
  have hPowEqBy_382 : 10 * R + Θ ^ C₇ ≤ sc.T := by
    set k := ⌈C₇⌉₊ with hk
    have hk1Impl : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
      rw [hk]
      exact (Nat.ceil_pos.mpr (by linarith)).ne')
    have p1 : Θ ^ C₇ ≤ Θ ^ (k + 1) := by
      calc Θ ^ C₇ ≤ Θ ^ ((k + 1 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (by push_cast; linarith [Nat.le_ceil C₇])
        _ = Θ ^ (k + 1) := Real.rpow_natCast _ _
    have p2 : Θ ^ 2 ≤ Θ ^ (k + 1) := pow_le_pow_right₀ hOneStrictBound_2 (by omega)
    have p3Impl : Θ ^ (k + 2) = Θ * Θ ^ (k + 1) := by ring
    have primrecGtPair : Θ ^ (k + 2) ≤ sc.T := hPowIdentity_43 _ (by omega)
    have primrecGt : 0 ≤ Θ ^ (k + 1) := by positivity
    have mulVecAddMulVecSmul : 100 * Θ ≤ Θ ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hΘ (by linarith)
    have baseInProof : 2 * Θ ^ (k + 1) ≤ Θ * Θ ^ (k + 1) := mul_le_mul_of_nonneg_right (by linarith) primrecGt
    linarith
  have commuteInProof_56 : (10 * R + Θ ^ C₇) ^ 2 ≤ N'' := by
    have h1 : Θ ^ C₇ ≤ Θ ^ C := Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (by linarith)
    have h2 : 0 ≤ 10 * R + Θ ^ C₇ := by
      have := Real.rpow_nonneg (show (0 : ℝ) ≤ Θ by linarith) C₇
      linarith
    exact (pow_le_pow_left₀ h2 (by linarith) 2).trans hNLeM
  have hNEqBy : (N'' : ℝ) * (10 * (D + sc.T ^ hComputableGt_3)) ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) transcendentalZMod
    have := pow_le_pow_right₀ coefficientNormInProof hNInProof_7
    linarith
  have hPowLeT_3 : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
  have hPowEqRpowLeOneOfOneLeOfNonpos_4 : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num)
  have hPrimrecSuccIdentity : o ≤ 1 := hIsOfFinOrderEqBy.trans (Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num))
  have hOneLeSqrt_2 : 1 ≤ C₇ * Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) +
      (10 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
    have : C₇ * Real.sqrt a ≥ 1 := one_le_mul_of_one_le_of_one_le hOneBound_60 hsa
    rw [ha, hK] at this
    linarith
  have hAddIdentity_350 : 0 ≤ 10 * δ + ResidueFamilyEstimates.oneInProof sc 9 := by linarith
  have hAddEqBy_215 : 0 ≤ C₇ * δ₁ + C₇ * em + ResidueFamilyEstimates.oneInProof sc 9 := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ C₇) matrixInj_5
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ C₇) matrixInj_2
    linarith
  obtain ⟨I', hI'⟩ := NeZeroMatrixToNNRealData.existsMatrixDiagonal hCardLeR N'' hN1 hPowEqBy_382 nInProof_9 hNEqBy commuteInProof_56 hOneLeSqrt_2 hAddIdentity_350 hAddEqBy_215 hNInProof_20
  have hW : 10 * (∑ α : σ₀ × Fin (r + 1), MatrixInProof.wt (matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2)) η m 0 (logInProof_3 η)) =
      ∑ α : σ₀ × Fin (r + 1), MatrixInProof.wt (matrixInProof_197 r (g α.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact matrixIdentity_721 hValueNonneg_21 hr1 hrm (fun k => integralNormalizationInProof.1 α.1 k) (logNonneg_91 hValueNonneg_21 integralNormalizationInProof α.1)
      (Nat.lt_succ_iff.mp α.2.isLt)
  have hsum : (∑ α : (σ₀ × Fin N'') × Fin (r + 1), MatrixInProof.wt (matrixInProof_197 r (g α.1.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉) =
      N'' * ∑ α : σ₀ × Fin (r + 1), MatrixInProof.wt (matrixInProof_197 r (g α.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉ :=
    sumIdentity_606 (fun α => MatrixInProof.wt (matrixInProof_197 r (g α.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉) N''
  set Wo := ∑ α : σ₀ × Fin (r + 1), MatrixInProof.wt (matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2)) η m 0 (logInProof_3 η) with isOpenInProof_31
  have hLogIdentity_5 : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ 2 * h := by
    have e1 : h * sc.T ^ 2 = (h * sc.T) * sc.T := by ring
    have e2 : Real.log (h * sc.T ^ 2) = Real.log (h * sc.T) + Real.log sc.T := by
      rw [e1, Real.log_mul (by positivity) (by positivity)]
    have e3Impl : Real.log sc.T ≤ sc.T := by
      have := Real.log_le_sub_one_of_pos hLtOfLtOfLeIdentity
      linarith
    have e4 : Real.log (h * sc.T ^ 2) ≤ 2 * sc.T := by
      rw [e2]
      linarith [hSt.hT]
    have e5 : sc.T ^ 6 ≤ h := hMaxIdentity 6 (by omega)
    calc sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 5 * (2 * sc.T) :=
          mul_le_mul_of_nonneg_left e4 (by positivity)
      _ = 2 * sc.T ^ 6 := by ring
      _ ≤ 2 * h := by linarith
  have hD' : (N'' : ℝ) * (10 * (D + sc.T ^ hComputableGt_3)) + sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤
      h * (∑ α : (σ₀ × Fin N'') × Fin (r + 1), MatrixInProof.wt (matrixInProof_197 r (g α.1.1) α.2) η r 0
          ⌈Real.log 1.9 / η⌉) * (eq₂ * Real.log 2) +
        C * h * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) * (X + 1) := by
    rw [hsum, hcard, ← hW]
    exact inrInlLeAdd_2 hLeTransIdentity_12 hK1 hLtOfLtOfLeIdentity_3.le xNeZeroIsHomogeneousXNotMem hOneBound_60 hIntegrableGtMul hDt (hMaxIdentity hComputableGt_3 (by omega)) hLogIdentity_5
  have hValuationEqBy : 10 * Real.sqrt N'' * (C₇ * Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) +
      (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1) * Real.log sc.T ≤
      C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))) * Real.log sc.T := by
    rw [hNNRealEqBy]
    have e0 : Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) = Real.sqrt a := by rw [ha, hK]
    rw [e0]
    have inner : C₇ * Real.sqrt a + (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1 ≤ C₇ * Real.sqrt a + 20 * Real.sqrt a := by
      linarith
    have hSumBoundNonneg : 0 ≤ Real.sqrt N'' := Real.sqrt_nonneg _
    calc 10 * Real.sqrt N'' * (C₇ * Real.sqrt a + (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1) * Real.log sc.T
        ≤ 10 * Real.sqrt N'' * (C₇ * Real.sqrt a + 20 * Real.sqrt a) * Real.log sc.T := by
          apply mul_le_mul_of_nonneg_right _ hLogBound_37
          exact mul_le_mul_of_nonneg_left inner (by linarith)
      _ = (10 * C₇ + 200) * (Real.sqrt N'' * Real.sqrt a) * Real.log sc.T := by ring
      _ ≤ C * (Real.sqrt N'' * Real.sqrt a) * Real.log sc.T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hIntegrableGtMul (by positivity)) hLogBound_37
  have hSubmoduleGtSubmoduleCard : Real.sqrt N'' * (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1 / sc.T ≤
      10 * Real.sqrt N'' * (o + sc.T ^ (-(9 / 10 : ℝ))) := by
    have k1Impl : sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-(9 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have k2Impl : 1 / sc.T = sc.T ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    have k3 : sc.T ^ (-(9 / 10 : ℝ)) ≤ Real.sqrt N'' * sc.T ^ (-(9 / 10 : ℝ)) := le_mul_of_one_le_left hPowLeT_3 hsN
    have e1 : Real.sqrt N'' * (10 * o + sc.T ^ (-(9 / 10 : ℝ))) =
        10 * (Real.sqrt N'' * o) + Real.sqrt N'' * sc.T ^ (-(9 / 10 : ℝ)) := by ring
    have e2 : 10 * Real.sqrt N'' * (o + sc.T ^ (-(9 / 10 : ℝ))) =
        10 * (Real.sqrt N'' * o) + 10 * (Real.sqrt N'' * sc.T ^ (-(9 / 10 : ℝ))) := by ring
    rw [e1, e2, k2Impl]
    linarith
  have hPowBound_97 : Real.sqrt N'' * (C₇ * Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ))) ≤
      C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))) := by
    rw [hNNRealEqBy]
    have e0 : Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) = Real.sqrt a := by rw [ha, hK]
    rw [e0]
    have h0 : 0 ≤ Real.sqrt N'' * Real.sqrt a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h1 := mul_le_mul_of_nonneg_right (show C₇ ≤ C by linarith) h0
    linarith
  have hUt : U - C * r - cc * Real.log sc.T ≤ U - C₇ * r - hComputableGt_3 * Real.log sc.T := by
    have h1 : C₇ * r ≤ C * r :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have h2 : (hComputableGt_3 : ℝ) * Real.log sc.T ≤ cc * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hNInProof_7) hLogBound_37
    linarith
  have hAddEqBy_101 : C₇ * δ₁ + C₇ * em + ResidueFamilyEstimates.oneInProof sc 9 ≤ C * δ₁ + C * em + ResidueFamilyEstimates.oneInProof sc 9 := by
    have h1 : C₇ * δ₁ ≤ C * δ₁ := mul_le_mul_of_nonneg_right (by linarith) matrixInj_5
    have h2 : C₇ * em ≤ C * em := mul_le_mul_of_nonneg_right (by linarith) matrixInj_2
    linarith
  have hNEqLeOfEq : (N'' : ℝ) * (10 * em) ≤ 10 * N'' * em := le_of_eq (by ring)
  obtain ⟨I'', hLhs⟩ := existsEm I' hD' hValuationEqBy hSubmoduleGtSubmoduleCard hPowBound_97 hUt (le_refl _) hAddEqBy_101 (le_refl _) hNEqLeOfEq
  refine ⟨I'', fun α => ζ (α.1.1, α.2), fun α => hζ _, ?_⟩
  rw [hLhs]
  have hne0 : 0 ≤ (10 * e + ResidueFamilyEstimates.oneInProof sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hfin := hI' ζ _ hne0 valuationAlgebraMap_5
  convert hfin using 1
  rw [hcard, Real.sqrt_mul (Nat.cast_nonneg _), hK]
  ring

end ArtinLSeries.RampProfiles.NSideTheory
