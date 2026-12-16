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
public import P.ResidueBoxFamilies.RationalPointProperty.ExpBound
public import P.ResidueBoxFamilies.RationalPointProperty.WLeMatrix
public import P.ResidueBoxFamilies.RationalPointProperty.SqrtBound2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.SubringMatrixCondition_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates ArtinLSeries.RampProfiles ArtinLSeries.Filter

theorem addLePow_193 {Θ : ℝ} (hΘ : 100 ≤ Θ) : Θ * (Θ + 2) ≤ Θ ^ 3 := by
  have h1 : Θ + 2 ≤ Θ ^ 2 := by nlinarith
  calc Θ * (Θ + 2) ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = Θ ^ 3 := by ring

theorem valueNonneg_265 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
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
      submoduleInProof_46 (restrictImpl 1 (fun _ : matrixInProof_2 κ m => q) y) ≤
        Real.sqrt (Fintype.card (matrixInProof_2 κ m) * (m * (Real.log ε⁻¹ + 2))) + e₁ + e + oneInProof sc 9 := by
  obtain ⟨naturalInProof_34, hC⟩ := MPosExistsPrimeLtAndLeTwoMulTheory.wLeMatrix_2 hH
  refine ⟨naturalInProof_34, fun ce hce => ?_⟩
  obtain ⟨c₀, hC⟩ := hC ce hce
  refine ⟨0, max c₀ 3000, fun C c _ hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl hMap N R _ hS W q q₁ _ _ _ hWDvdN hqW hLeTransIdentity_10 hq₁ y R' D o U δ e₁ Λ e hMapInjectiveDistinct hD0 hD1 hONonneg_2
    hElimGtFlag hδ he₁ he hValueNonneg_23 realInProof_47 extInProof hU2Impl logHeightLeNum hmodImpl hAlgebraMapIffValuation hcell
  have hc0 : c₀ ≤ c := le_trans (le_max_left _ _) hc
  have hc3 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
  have hcoordEach_2 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hLeTransIdentity_114 : (q : ℝ) ≤ W := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hExpBound_10) hqW
  have hLeTransIdentity_40 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hExpBound_10) hWDvdN
  have hLeTransIdentity_92 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hExpBound_10) hLeTransIdentity_10
  have hSubmoduleEqBy_12 : (16 / ε) ^ m * sc.T ^ c ≤ W := hq₁.trans (hLeTransIdentity_92.trans hLeTransIdentity_114)
  have hMPos_2 : W ≤ N := by exact_mod_cast hLeTransIdentity_40
  obtain ⟨ζ, hζ⟩ := hC C c hc0 B x w sc h η ε Θ m κ kl hMap N R hS W hSubmoduleEqBy_12 hMPos_2
  have hLe_50 : (100 : ℝ) ≤ Θ := hS.leTransLe
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hLe_50
  have hpowImpl : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneStrictBound_2 hc3) hS.hPowBound_11
  have hDistGtToNNReal_2 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 3 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 hT0Impl.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact hpowImpl
  have hε0 : 0 < ε := hS.ε_pos
  have hLogIdentity_71 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by
    rw [one_le_inv₀ hε0]; exact le_trans hS.cardDepLe (by norm_num))
  have hLogIdentity_125 : Real.log ε⁻¹ ≤ Θ :=
    le_trans (le_trans (Real.log_le_sub_one_of_pos (inv_pos.mpr hε0)) (by linarith)) hS.hLe_39
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
  have hMBound_6 : (m : ℝ) ≤ Θ := hS.realInProof_9
  have hLe_51 : (κ : ℝ) ≤ Θ := hS.realInProof_13
  have hLtOfLtOfLeIdentity_5 : 0 < κ := by
    rw [hS.hPowIdentity]; exact Nat.ceil_pos.mpr (by positivity)
  have hcard : (Fintype.card (matrixInProof_2 κ m) : ℝ) = κ * (m + 1) := by
    simp only [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hM0Impl : (0 : ℝ) < Fintype.card (matrixInProof_2 κ m) := by
    rw [hcard]; have : (0 : ℝ) < κ := by exact_mod_cast hLtOfLtOfLeIdentity_5
    positivity
  have hσ : (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hcard]
    refine le_trans ?_ hDistGtToNNReal_2
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 2) :=
      mul_le_mul hLe_51 (by linarith) (by positivity) (by linarith)
    exact h1.trans (addLePow_193 hLe_50)
  set mulIdentity : ℝ := Real.sqrt (m * (Real.log ε⁻¹ + 2)) with mulIdentitySqrt
  have hLogIdentity_46 : 0 ≤ (m : ℝ) * (Real.log ε⁻¹ + 2) := by positivity
  have hMulIdentityEqLog : mulIdentity ^ 2 = m * (Real.log ε⁻¹ + 2) := Real.sq_sqrt hLogIdentity_46
  have hSqrtEqOneLeSqrt : 1 ≤ mulIdentity := by
    rw [mulIdentitySqrt, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (le_trans (by norm_num : (1 : ℝ) ≤ 1 * 2)
      (mul_le_mul hm1 (by linarith) (by norm_num) (by linarith)))
  have hMulIdentityLePow : mulIdentity ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ hDistGtToNNReal_2
    have h1 : mulIdentity ≤ mulIdentity ^ 2 := le_self_pow₀ hSqrtEqOneLeSqrt (by norm_num)
    have h2 : (m : ℝ) * (Real.log ε⁻¹ + 2) ≤ Θ * (Θ + 2) :=
      mul_le_mul hMBound_6 (by linarith) (by positivity) (by linarith)
    rw [hMulIdentityEqLog] at h1
    exact h1.trans (h2.trans (addLePow_193 hLe_50))
  have transvectionInProof_6 := fun α : matrixInProof_2 κ m => (NatCastCeilEqCeilToNNRealOneTheory.ofApplyLeLog hS.hh hS.hη hS.existsCongr hε0 hS.cardDepLe hS.m_pos hS.hLogIdentity hS.finCasesEq
    α.2).2.2.2 sc.n hS.natAbsLeSubgroup
  have rangeIoi_16 : ∀ α : matrixInProof_2 κ m, rangeIoi sc.n ((logbPrimeSmul m η (-(kl : ℤ)) α.2).of_applyInProof h η)
      ((logbPrimeSmul m η (-(kl : ℤ)) α.2).of_applyInProof h η) ≤ mulIdentity ^ 2 := fun α => hMulIdentityEqLog ▸ transvectionInProof_6 α
  have hsq : Real.sqrt (Fintype.card (matrixInProof_2 κ m)) ≠ 0 := (Real.sqrt_pos.mpr hM0Impl).ne'
  have hle : Le zMod_2 y (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)
      (e₁ / Real.sqrt (Fintype.card (matrixInProof_2 κ m)) * Real.sqrt (Fintype.card (matrixInProof_2 κ m))) := by
    rw [div_mul_cancel₀ _ hsq]
    exact hcell ζ hζ
  have submoduleZMod_125 : ∀ X : MixedSampleSpace → ∀ α : matrixInProof_2 κ m, ZMod ((fun _ : matrixInProof_2 κ m => N) α), IsUniformLocal X →
      radius (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    rw [← submoduleIdentity_5 y X hX]
    exact (DiteEqRightIffIsRatTheory.submoduleLeAdd_2 hMapInjectiveDistinct hONonneg_2 logHeightLeNum).trans hElimGtFlag
  have hErrBound := SqrtEqRpowRpowNegTheory.sqrtBound_15 hS.subfieldIdentity_2 hM0Impl.le hσ hValueNonneg_23 realInProof_47
  have hsum : ∑ α : matrixInProof_2 κ m, rangeIoi sc.n ((logbPrimeSmul m η (-(kl : ℤ)) α.2).of_applyInProof h η)
      ((logbPrimeSmul m η (-(kl : ℤ)) α.2).of_applyInProof h η) ≤ Fintype.card (matrixInProof_2 κ m) * (m * (Real.log ε⁻¹ + 2)) := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun α : matrixInProof_2 κ m => rangeIoi sc.n
      ((logbPrimeSmul m η (-(kl : ℤ)) α.2).of_applyInProof h η) ((logbPrimeSmul m η (-(kl : ℤ)) α.2).of_applyInProof h η)) (m * (Real.log ε⁻¹ + 2))
      (fun α _ => transvectionInProof_6 α)
    simpa [Finset.card_univ, nsmul_eq_mul] using this
  have hNNRealEqBy := Real.sqrt_le_sqrt hsum
  have hRpowNonnegIdentity_2 : 0 ≤ oneInProof sc 9 := Real.rpow_nonneg hT0Impl.le _
  unfold submoduleInProof_46
  split_ifs with hX
  · have hb := NeZeroMeasureTheoryTheory.restrictLeCard (w := w) (sc := sc) hS.subfieldIdentity_2 hσ hSqrtEqOneLeSqrt hMulIdentityLePow (q := fun _ : matrixInProof_2 κ m => N)
      (D := fun _ : matrixInProof_2 κ m => W) (q' := fun _ : matrixInProof_2 κ m => q)
      (p' := fun α : matrixInProof_2 κ m => (logbPrimeSmul m η (-(kl : ℤ)) α.2).of_applyInProof h η) rangeIoi_16
      (fun _ => le_trans (mul_le_mul_of_nonneg_left hcoordEach_2 (Nat.cast_nonneg _)) hqW)
      (fun _ => le_trans (mul_le_mul_of_nonneg_left hcoordEach_2 (Nat.cast_nonneg _)) hWDvdN) y submoduleZMod_125 hζ hle hmodImpl
      hX.choose_spec
    refine hb.trans ?_
    have hexpImpl : (e₁ / Real.sqrt (Fintype.card (matrixInProof_2 κ m)) + artinLSeries_4 sc / 2) * Real.sqrt (Fintype.card (matrixInProof_2 κ m)) =
        e₁ + artinLSeries_4 sc / 2 * Real.sqrt (Fintype.card (matrixInProof_2 κ m)) := by
      rw [add_mul, div_mul_cancel₀ _ hsq]
    rw [hexpImpl]
    linarith
  · have := Real.sqrt_nonneg (Fintype.card (matrixInProof_2 κ m) * (m * (Real.log ε⁻¹ + 2)))
    linarith

end ArtinLSeries.Base.SubringMatrixCondition_2
