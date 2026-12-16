module

public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix
public import P.ResidueBoxFamilies.RationalPointProperty.SubringIdentityIdentity
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.RationalPointProperty.FamZMod
public import P.ResidueBoxFamilies.RationalPointProperty.MinGt
public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroLeLog
public import P.ResidueBoxFamilies.RationalPointProperty.ZModRpowNonneg
public import P.ResidueBoxFamilies.FamilyClosenessBounds.NeZeroCard

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.BaseBoxTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates ArtinLSeries.RampProfiles ArtinLSeries.Filter ArtinLSeries.Base

theorem sLePow_6 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η ε Θ : ℝ) (m κ kl hMap N R : ℕ) [NeZero N],
    InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R →
    ∀ (W : ℕ) [NeZero W], (W : ℝ) * sc.T ^ 10 ≤ N → (16 / ε) ^ m * sc.T ^ c ≤ W →
    ∀ (y : FamImpl w (BoxShearEstimates.Box fun _ : matrixInProof_2 κ m => N)) (R' D o U δ e₁ S Λ e : ℝ),
      1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → S ≤ sc.T ^ (1 / 1000 : ℝ) →
      sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      RationalPointInProof y R' D o → distLeAdd y S Λ e →
      AlgebraMapCondition_2 sc (fun α : matrixInProof_2 κ m => (matrixInProof_230 η m α.2).of_applyInProof h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc W ((matrixInProof_223 kl hMap m α.2).of_applyInProof h η), (∀ α, NeZeroSubmoduleZModData (ζ α)) →
        Le zMod_2 y (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) e₁) →
      distLeAdd (FamImpl.smul 5 (famZMod_2 (1 / 5) (fun _ : matrixInProof_2 κ m => W) y)) (sc.T ^ (1 / 1000 : ℝ)) (5 * Λ + 100) (5 * e) := by
  refine ⟨0, fun ce _ => ⟨0, 4000, fun C c _ hc => ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl hMap N R _ H W _ hWDvdN _ y R' D o U δ e₁ S Λ e _ _ _ _ _ _ _ _ hValueNonneg_23 _ hS _ _ _
    hMod _ _
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.leTransLe
  have hLe_50 : (100 : ℝ) ≤ Θ := H.leTransLe
  have hpowImpl : Θ ^ 4000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneStrictBound_2 hc) H.hPowBound_11
  have hT0Impl : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hpowImpl
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ hOneStrictBound_2) hpowImpl
  have key : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 4 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 hT0Impl (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact hpowImpl
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hPolynomialGtAlgebraMap : (0 : ℝ) < W := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne W))
  have hLogEqLogNonneg_10 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hLeTransIdentity_40 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right hPolynomialGtAlgebraMap.le (one_le_pow₀ coefficientNormInProof)) hWDvdN
  have hLogEqLeTrans_2 : Real.log W ≤ Real.log N := Real.log_le_log hPolynomialGtAlgebraMap hLeTransIdentity_40
  have hcard : (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ Θ * (2 * Θ) := by
    simp only [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have hm : (m : ℝ) ≤ Θ := H.realInProof_9
    have hκ : (κ : ℝ) ≤ Θ := H.realInProof_13
    exact mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have hSumBoundLePow : (Fintype.card (matrixInProof_2 κ m) : ℝ) * Real.log N ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hLogBound_38 : Real.log N ≤ Θ := H.expBound_3
    calc (Fintype.card (matrixInProof_2 κ m) : ℝ) * Real.log N ≤ (Θ * (2 * Θ)) * Θ :=
          mul_le_mul hcard hLogBound_38 hLogEqLogNonneg_10 (by positivity)
      _ = Θ ^ 3 * 2 := by ring
      _ ≤ Θ ^ 3 * Θ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = Θ ^ 4 := by ring
      _ ≤ _ := key
  have hRootsEqSum : (Fintype.card (matrixInProof_2 κ m) : ℝ) * Real.log W ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hLogEqLeTrans_2 (Nat.cast_nonneg _)) hSumBoundLePow
  have discriminantInProof_6 := hXUnfold hMod hValueNonneg_23 hS
  have rangeInProof_117 := famZMod_16 (q' := fun _ : matrixInProof_2 κ m => W) (θ := 1 / 5)
    (by rw [div_le_one (by norm_num)]; norm_num) discriminantInProof_6
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hSumBoundLePow)
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hRootsEqSum)
  have hsmImpl := smulInProof 5 rangeInProof_117
  refine hXValueNonneg hsmImpl ?_ ?_
  · push_cast
    linarith
  · push_cast
    exact le_rfl

end ArtinLSeries.Base.BaseBoxTheory
