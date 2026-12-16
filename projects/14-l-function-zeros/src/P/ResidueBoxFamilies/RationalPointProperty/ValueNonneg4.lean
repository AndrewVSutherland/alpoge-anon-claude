module

public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.SubringIdentityIdentity
public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroMatrixToNNRealData
public import P.ResidueBoxFamilies.RationalPointProperty.SubmoduleLeAdd
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.RationalPointProperty.RestrictLog
public import P.ResidueBoxFamilies.RationalPointProperty.ZModRpowNonneg
public import P.ResidueBoxFamilies.RationalPointProperty.RestrictGtCard
public import P.ResidueBoxFamilies.RationalPointProperty.RestrictLeCard
public import P.ResidueBoxFamilies.RationalPointProperty.LogLeOfApply

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.SubringMatrixCondition_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates ArtinLSeries.RampProfiles ArtinLSeries.Filter

private theorem addBound_535 {n naturalInProof_2 locInProof_64 lamIdentity hLogBound_58 c cS : ℝ} (hn : 2 ≤ n) (hT : 0 ≤ locInProof_64) (hcSImpl : 0 ≤ cS) (hc : 3 * cS ≤ c)
    (cardInProof_126 : c * locInProof_64 ≤ lamIdentity) (idealAbsNorm_17 : lamIdentity ≤ hLogBound_58) (hlo : 3 * n * naturalInProof_2 ≤ hLogBound_58) : (n + 2) * naturalInProof_2 + cS * locInProof_64 ≤ hLogBound_58 := by
  have h1 : 3 * cS * locInProof_64 ≤ c * locInProof_64 := mul_le_mul_of_nonneg_right hc hT
  have h2 : 0 ≤ cS * locInProof_64 := mul_nonneg hcSImpl hT
  rcases le_or_gt 0 naturalInProof_2 with hY | hY
  · have h3 : (n + 2) * naturalInProof_2 ≤ 2 * n * naturalInProof_2 := by nlinarith
    nlinarith
  · have h3 : (n + 2) * naturalInProof_2 ≤ 0 := by nlinarith
    nlinarith

private theorem hjjSubringIdentity {η : ℝ} (hη : 0 < η) {m i kl hMap : ℕ} (hm : 1 ≤ m) (hLogIdentity_7 : hMap = ⌈Real.log 2 / η⌉₊) :
    (matrixInProof_128 η m i).SubringLamCondition m (-(kl : ℤ)) hMap := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · intro j j' hjj'
    simp only [matrixInProof_128]
    split_ifs
    · simp only [RampProfiles.subringIdentity]
      apply Real.toNNReal_le_toNNReal
      have : (j : ℝ) ≤ j' := by exact_mod_cast hjj'
      have : ((i : ℝ) + j) / m ≤ ((i : ℝ) + j') / m := by gcongr
      linarith
    · exact le_rfl
  · simp only [matrixInProof_128]
    split_ifs
    · simp only [RampProfiles.subringIdentity]
      apply Real.toNNReal_le_one.mpr
      have : (0 : ℝ) ≤ ((i : ℝ) + j) / m := by positivity
      linarith
    · exact zero_le_one
  · simp only [matrixInProof_128]
    split_ifs
    · simp only [RampProfiles.subringIdentity]
      apply Real.toNNReal_eq_zero.mpr
      have : (m : ℝ) ≤ (i : ℝ) + j := by
        have : (m : ℝ) ≤ j := by exact_mod_cast hj
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        linarith
      have : (1 : ℝ) ≤ ((i : ℝ) + j) / m := by rw [le_div_iff₀ hm0]; linarith
      linarith
    · rfl
  · have hb : RampProfiles.ExpCondition_6 η k := by
      by_contra hk
      exact hNeInProof (by simp [matrixInProof_128, hk])
    obtain ⟨h1, h2⟩ := hb
    have hk0Impl : (0 : ℤ) ≤ k := by
      by_contra hk
      have hk1Impl : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have : Real.exp (k * η) < 1 := by
        have h0 : Real.exp (k * η) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
        rwa [Real.exp_zero] at h0
      linarith
    refine ⟨le_trans (by simp) hk0Impl, ?_⟩
    have h3 : ((k : ℝ) + 1) * η ≤ Real.log (8 / 5) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact h2
    have h4 : Real.log (8 / 5) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
    have h5 : (k : ℝ) + 1 < Real.log 2 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    have h6Impl : Real.log 2 / η ≤ (hMap : ℝ) := by rw [hLogIdentity_7]; exact Nat.le_ceil _
    have h7 : (k : ℝ) < (hMap : ℝ) := by linarith
    exact_mod_cast h7


theorem valueNonneg_285 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η ε Θ : ℝ) (m κ kl hMap N R : ℕ) [NeZero N],
    InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R →
    ∀ (W q q₁ : ℕ) [NeZero W] [NeZero q] [NeZero q₁], (W : ℝ) * sc.T ^ 10 ≤ N → (q : ℝ) * sc.T ^ 10 ≤ W →
      (q₁ : ℝ) * sc.T ^ 10 ≤ q → (16 / ε) ^ m * sc.T ^ c ≤ q₁ →
    ∀ (y : FamImpl w (BoxShearEstimates.Box fun _ : matrixInProof_2 κ m => N)) (R' D o U δ e₁ Λ e : ℝ),
      0 ≤ R' → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → R' + o ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      RationalPointInProof y R' D o → distLeAdd y (sc.T ^ (1 / 1000 : ℝ)) Λ e →
      AlgebraMapCondition_2 sc (fun α : matrixInProof_2 κ m => (matrixInProof_128 η m α.2).of_applyInProof h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc W ((logbPrimeSmul m η (-(kl : ℤ)) α.2).of_applyInProof h η), (∀ α, NeZeroSubmoduleZModData (ζ α)) →
        Le zMod_2 y (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) e₁) →
      AlgebraMapCondition_2 sc (fun α : matrixInProof_2 κ m => (matrixInProof_128 η m α.2).of_applyInProof h η) (restrictImpl 1 (fun _ : matrixInProof_2 κ m => q) y)
        (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (δ + oneInProof sc 2) := by
  obtain ⟨hHjj_5, hS⟩ := BaseBoxTheory.ExistsPrimeLtAndLeTwoMulFloorPosTheory.logLeOfApply_2 hH
  refine ⟨hHjj_5, fun ce hce => ?_⟩
  obtain ⟨cS, hHjj_6, hsup⟩ := hS ce hce
  refine ⟨1, max (max hHjj_6 (3 * cS)) 3000, fun C c hC hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl hMap N R _ hSt W q q₁ _ _ _ hWDvdN hqW hLeTransIdentity_10 _ y R' D o U δ e₁ Λ e _ _ _ _ _ _ _ _ _ _
    extInProof hU2Impl _ _ hAlgebraMapIffValuation _
  have hLeTransIdentity_33 := hsup C c (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) B x w sc h η ε Θ m κ kl hMap
    N R hSt
  clear hsup hS
  have hc3 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have hcSImpl : 3 * cS ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hLe_50 : (100 : ℝ) ≤ Θ := hSt.leTransLe
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hLe_50
  have hpowImpl : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneStrictBound_2 hc3) hSt.hPowBound_11
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ hOneStrictBound_2) hpowImpl
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  set s : ℝ := sc.T ^ (1 / 1000 : ℝ) with hs
  have hEquivIdentity : Θ ^ 3 ≤ s := by
    have h0 : (0 : ℝ) ≤ Θ ^ 3 := by positivity
    rw [hs, show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 hT0Impl.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact hpowImpl
  have hs1 : (1 : ℝ) ≤ s := le_trans (one_le_pow₀ hOneStrictBound_2) hEquivIdentity
  have hsTImpl : s ≤ sc.T / 4 := by
    have hTs : sc.T = s ^ 1000 := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
      norm_num
    have h4 : (4 : ℝ) ≤ s :=
      le_trans (le_trans (by linarith : (4 : ℝ) ≤ Θ) (le_self_pow₀ hOneStrictBound_2 (by norm_num))) hEquivIdentity
    have : s * 4 ≤ s ^ 1000 := by
      calc s * 4 ≤ s * s ^ 999 := mul_le_mul_of_nonneg_left (le_trans h4 (le_self_pow₀ hs1 (by norm_num)))
            (by linarith)
        _ = s ^ 1000 := by ring
    rw [hTs]
    linarith
  have hh1Impl : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hSt.isDedekindDomainNeIsIntegral.hPowLeH
  have hLogBound_37 : Real.log sc.T ≤ Θ := by
    exact le_trans (Real.log_le_log hT0Impl (le_mul_of_one_le_left hT0Impl.le hh1Impl)) hSt.hLogBound_11
  have hLogEqLogNonneg_5 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hPowEqLeTrans : 620 * Θ ≤ Θ ^ 3 := by
    have h2 : (620 : ℝ) ≤ Θ ^ 2 := by nlinarith
    calc 620 * Θ ≤ Θ ^ 2 * Θ := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = Θ ^ 3 := by ring
  have hσ : (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ s := by
    have hcard : (Fintype.card (matrixInProof_2 κ m) : ℝ) = κ * (m + 1) := by
      simp [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have hκ : (κ : ℝ) ≤ Θ := hSt.realInProof_13
    have hm : (m : ℝ) + 1 ≤ 2 * Θ := by have := hSt.realInProof_9; linarith
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul hκ hm (by positivity) (by linarith)
    have h2 : Θ * (2 * Θ) ≤ Θ ^ 3 := by
      calc Θ * (2 * Θ) = 2 * Θ ^ 2 := by ring
        _ ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = Θ ^ 3 := by ring
    linarith
  have hUT : U + 30 * Real.log sc.T ≤ s := by linarith
  have hLogLeU : Real.log N + 30 * Real.log sc.T ≤ U := by
    have := hSt.expBound_3
    linarith
  have hcoordEach_2 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ coefficientNormInProof
  have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
  have hq0Impl : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hNatDegreeBound : (q : ℝ) * sc.T ^ 4 ≤ N := by
    have h1 : (q : ℝ) * sc.T ^ 4 ≤ q * sc.T ^ 10 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) hq0Impl
    have h2 : (W : ℝ) ≤ W * sc.T ^ 10 := le_mul_of_one_le_right (Nat.cast_nonneg _) hExpBound_10
    linarith
  have hNBound_5 : sc.T ^ c ≤ (N : ℝ) := by
    have hε : (1 : ℝ) ≤ (C : ℝ) / ε := by
      rw [le_div_iff₀ hSt.ε_pos]
      have : (1 : ℝ) ≤ C := by exact_mod_cast hC
      have := hSt.cardDepLe
      linarith
    have hOneStrictBound_3 : (1 : ℝ) ≤ κ := by
      have : 1 ≤ κ := by
        rw [hSt.hPowIdentity]
        apply Nat.one_le_iff_ne_zero.mpr
        intro h0
        rw [Nat.ceil_eq_zero] at h0
        have : (0 : ℝ) < ε⁻¹ ^ 2 := by have := hSt.ε_pos; positivity
        linarith
      exact_mod_cast this
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hSt.m_pos
    have h1 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) := one_le_pow₀ hε
    have h2 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ C := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hOneStrictBound_3 hm1)
    have h3 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C := one_le_mul_of_one_le_of_one_le h1 h2
    have h4 : (0 : ℝ) ≤ sc.T ^ c := by positivity
    calc sc.T ^ c = 1 * sc.T ^ c := (one_mul _).symm
      _ ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c := mul_le_mul_of_nonneg_right h3 h4
      _ ≤ N := hSt.posCardLe
  have hLogBound_38 : (c : ℝ) * Real.log sc.T ≤ Real.log N := by
    have inlInr : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNBound_5
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hNBound_5
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hSt.hLe_33
  refine ResidueFamilyEstimates.restrictLog hSt.subfieldIdentity_2 hσ hUT (fun _ => hNatDegreeBound) (fun _ => hLogLeU) y ?_ hAlgebraMapIffValuation
  intro Q _ hQ negYInProof α
  have hValueEqZero_29 := hQ α
  obtain ⟨hlo, hhi⟩ := negYInProof α
  have hAevalGtElim : (0 : ℝ) < Q α := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (Q α)))
  have idealAbsNorm_17 : (N : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hExpBound_10) hValueEqZero_29
  have hLogLePow_12 : Real.log N ≤ Real.log (Q α) :=
    Real.log_le_log (lt_of_lt_of_le (by positivity) hNBound_5) idealAbsNorm_17
  have hLeTransIdentity_17 : (3 * cS : ℝ) ≤ c := by exact_mod_cast hcSImpl
  refine (hLeTransIdentity_33 (matrixInProof_128 η m α.2) (hjjSubringIdentity hSt.hη hSt.m_pos hSt.hLogIdentity)).1 (Q α) ?_ (by linarith)
  exact addBound_535 hn2 hLogEqLogNonneg_5 (Nat.cast_nonneg _) hLeTransIdentity_17 hLogBound_38 hLogLePow_12 hlo

end ArtinLSeries.Base.SubringMatrixCondition_2
