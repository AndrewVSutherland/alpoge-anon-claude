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
public import P.ResidueBoxFamilies.RationalPointProperty.WLeMatrix
public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroBound
public import P.ResidueBoxFamilies.RationalPointProperty.SqrtBound
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.SubringMatrixCondition_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates ArtinLSeries.RampProfiles ArtinLSeries.Filter

theorem valueNonneg_279 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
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
      ∀ ζ₁ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc q₁ ((logbPrimeSmul m η (-(kl : ℤ)) α.2).of_applyInProof h η), (∀ α, NeZeroSubmoduleZModData (ζ₁ α)) →
        Le zMod_2 (restrictImpl 1 (fun _ : matrixInProof_2 κ m => q) y) (FamImpl.productSubmodules fun α => (ζ₁ α).toFamImpl) (e₁ + e + oneInProof sc 9) := by
  obtain ⟨hHcomap_2, hC⟩ := MPosExistsPrimeLtAndLeTwoMulTheory.wLeMatrix_2 hH
  obtain ⟨hSubringConditionPowBound, hF⟩ := LeRpowInvIffOfPosMPosTheory.neZeroBound_4 hH
  refine ⟨max hHcomap_2 hSubringConditionPowBound, fun ce hce => ?_⟩
  obtain ⟨mvPolynomialBound, hC⟩ := hC ce (le_trans (le_max_left _ _) hce)
  obtain ⟨cF, hF⟩ := hF ce (le_trans (le_max_right _ _) hce)
  refine ⟨0, max (max mvPolynomialBound cF) 3000, fun C c _ hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl hMap N R _ hS W q q₁ _ _ _ hWDvdN hqW hLeTransIdentity_10 hq₁ y R' D o U δ e₁ Λ e hMapInjectiveDistinct hD0 hD1 hONonneg_2
    hElimGtFlag hδ he₁ he hValueNonneg_23 realInProof_47 extInProof hU2Impl logHeightLeNum hmodImpl hAlgebraMapIffValuation hcell ζ₁ hζ₁
  have hcCImpl : mvPolynomialBound ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcF : cF ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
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
  obtain ⟨ζ, hζ⟩ := hC C c hcCImpl B x w sc h η ε Θ m κ kl hMap N R hS W hSubmoduleEqBy_12 hMPos_2
  obtain ⟨Q, hQne, hWLePow, hLogLePow_11, hJImpl⟩ := hF C c hcF B x w sc h η ε Θ m κ kl hMap N R hS W hLeTransIdentity_40
  haveI : NeZero Q := hQne
  have hLe_50 : (100 : ℝ) ≤ Θ := hS.leTransLe
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hLe_50
  have hpowImpl : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneStrictBound_2 hc3) hS.hPowBound_11
  have hDistGtToNNReal_2 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 3 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 hT0Impl.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact hpowImpl
  have hMBound_6 : (m : ℝ) ≤ Θ := hS.realInProof_9
  have hLe_51 : (κ : ℝ) ≤ Θ := hS.realInProof_13
  have hLtOfLtOfLeIdentity_5 : 0 < κ := by
    rw [hS.hPowIdentity]; exact Nat.ceil_pos.mpr (by have := hS.ε_pos; positivity)
  have hcard : (Fintype.card (matrixInProof_2 κ m) : ℝ) = κ * (m + 1) := by
    simp only [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hM0Impl : (0 : ℝ) < Fintype.card (matrixInProof_2 κ m) := by
    rw [hcard]; have : (0 : ℝ) < κ := by exact_mod_cast hLtOfLtOfLeIdentity_5
    positivity
  have hσ : (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hcard]
    refine le_trans ?_ hDistGtToNNReal_2
    have : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hLe_51 (by linarith) (by linarith) (by linarith)
    nlinarith
  have hle1 := restrictInProof_121 (q' := fun _ : matrixInProof_2 κ m => q) (q₁' := fun _ : matrixInProof_2 κ m => q₁) y
    (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (hcell ζ hζ) hmodImpl hS.subfieldIdentity_2 hσ (fun _ => hWDvdN) (fun _ => hLeTransIdentity_10)
    (fun _ => le_trans hLeTransIdentity_10 hLeTransIdentity_114)
  have hByIdentity_91 : (q₁ : ℝ) * sc.T ^ 4 ≤ W :=
    le_trans (mul_le_mul_of_nonneg_left hcoordEach_2 (Nat.cast_nonneg _)) (le_trans hLeTransIdentity_10 hLeTransIdentity_114)
  have valuationAlgebraMap_5 := restrictGtCard_2 (q := fun _ : matrixInProof_2 κ m => W) (q' := fun _ : matrixInProof_2 κ m => q₁)
    (Q := fun _ : matrixInProof_2 κ m => Q) (a := fun α : matrixInProof_2 κ m => (logbPrimeSmul m η (-(kl : ℤ)) α.2).of_applyInProof h η)
    (fun _ => hByIdentity_91) (fun _ => hWLePow) (fun _ => hLogLePow_11) hS.subfieldIdentity_2 hσ (fun α => (hJImpl α).some) hζ hζ₁
  have h3 := actInProof_2 hle1 valuationAlgebraMap_5
  have hErrBound := SqrtEqRpowRpowNegOneTheory.sqrtBound_26 hS.subfieldIdentity_2 hM0Impl.le hσ hValueNonneg_23 realInProof_47
  exact actInProof h3 (by linarith)

end ArtinLSeries.Base.SubringMatrixCondition_2
