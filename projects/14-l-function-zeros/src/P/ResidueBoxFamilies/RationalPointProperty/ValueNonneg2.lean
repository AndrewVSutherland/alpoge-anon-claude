module

public import P.ResidueBoxFamilies.RationalPointProperty.ValueNonneg3
public import P.ResidueBoxFamilies.RationalPointProperty.ValueNonneg
public import P.ResidueBoxFamilies.RationalPointProperty.ValueNonneg4
public import P.ResidueBoxFamilies.RationalPointProperty.ValueNonneg5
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

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates ArtinLSeries.RampProfiles ArtinLSeries.Filter

theorem valueNonneg_226 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ C c : ℕ,
    ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η ε Θ : ℝ) (m κ kl hMap N R : ℕ) [NeZero N],
    InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R → ∀ β : ℝ, β ≤ 1 / 20 →
    ∀ (W q q₁ : ℕ) [NeZero W] [NeZero q] [NeZero q₁], (W : ℝ) * sc.T ^ 10 ≤ N → (q : ℝ) * sc.T ^ 10 ≤ W →
      (q₁ : ℝ) * sc.T ^ 10 ≤ q → (16 / ε) ^ m * sc.T ^ c ≤ q₁ →
    ∀ (y : FamImpl w (BoxShearEstimates.Box fun _ : matrixInProof_2 κ m => N)) (R' D o U δ e₁ Λ e : ℝ),
      0 ≤ R' → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → R' + o ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      RationalPointInProof y R' D o → distLeAdd y (sc.T ^ (1 / 1000 : ℝ)) Λ e →
      AlgebraMapCondition_2 sc (fun α : matrixInProof_2 κ m => (matrixInProof_128 η m α.2).of_applyInProof h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc W ((logbPrimeSmul m η (-(kl : ℤ)) α.2).of_applyInProof h η), (∀ α, NeZeroSubmoduleZModData (ζ α)) →
        Le zMod_2 y (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) e₁) →
      ∃ I : NeZeroMatrixToNNRealData (w := w) sc h η β m (Fin κ) q q₁ (fun α => matrixInProof_128 η m α.2) (-(kl : ℤ))
          (D + sc.T ^ c) (R' + Θ ^ C) (o + sc.T ^ (-(49 / 50 : ℝ)))
          (Real.sqrt (Fintype.card (matrixInProof_2 κ m) * (m * (Real.log ε⁻¹ + 2))) + e₁ + e + oneInProof sc 9)
          (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (δ + oneInProof sc 2)
          ((e₁ + e + oneInProof sc 9) / Real.sqrt (Fintype.card (matrixInProof_2 κ m)))
          (sc.T ^ (1 / 1000 : ℝ)) 2 0,
        I.y = restrictImpl 1 (fun _ => q) y := by
  obtain ⟨a₁, hA₁⟩ := SubringMatrixCondition_2.valueNonneg_233 hH
  obtain ⟨a₂, hA₂⟩ := SubringMatrixCondition_2.valueNonneg_265 hH
  obtain ⟨a₃, hSumIdentity_5⟩ := SubringMatrixCondition_2.valueNonneg_285 hH
  obtain ⟨a₄, hKaehlerDifferentialIdentity_2⟩ := SubringMatrixCondition_2.valueNonneg_279 hH
  refine ⟨max (max a₁ a₂) (max a₃ a₄), fun ce hce => ?_⟩
  obtain ⟨C₁, c₁, h₁⟩ := hA₁ ce (by omega)
  obtain ⟨C₂, c₂, h₂⟩ := hA₂ ce (by omega)
  obtain ⟨C₃, c₃, h₃⟩ := hSumIdentity_5 ce (by omega)
  obtain ⟨C₄, c₄, h₄⟩ := hKaehlerDifferentialIdentity_2 ce (by omega)
  refine ⟨max (max C₁ C₂) (max C₃ C₄), max (max (max c₁ c₂) (max c₃ c₄)) 4000, ?_⟩
  intro B x w sc h η ε Θ m κ kl hMap N R _ hS β hβ W q q₁ _ _ _ hWDvdN hqW hLeTransIdentity_10 hq₁ y R' D o U δ e₁ Λ e hR' hD0 isHomogeneousTotalDegree_4
    ho hElimGtFlag hδ he₁ he hΛ hPowBound_91 extInProof hU2Impl logHeightLeNum hmodImpl hAlgebraMapIffValuation hupImpl
  have P₁ := h₁ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl hMap N R hS W q q₁ hWDvdN hqW hLeTransIdentity_10 hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 isHomogeneousTotalDegree_4 ho hElimGtFlag hδ he₁ he hΛ hPowBound_91 extInProof hU2Impl logHeightLeNum hmodImpl hAlgebraMapIffValuation hupImpl
  have P₂ := h₂ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl hMap N R hS W q q₁ hWDvdN hqW hLeTransIdentity_10 hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 isHomogeneousTotalDegree_4 ho hElimGtFlag hδ he₁ he hΛ hPowBound_91 extInProof hU2Impl logHeightLeNum hmodImpl hAlgebraMapIffValuation hupImpl
  have P₃ := h₃ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl hMap N R hS W q q₁ hWDvdN hqW hLeTransIdentity_10 hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 isHomogeneousTotalDegree_4 ho hElimGtFlag hδ he₁ he hΛ hPowBound_91 extInProof hU2Impl logHeightLeNum hmodImpl hAlgebraMapIffValuation hupImpl
  have P₄ := h₄ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl hMap N R hS W q q₁ hWDvdN hqW hLeTransIdentity_10 hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 isHomogeneousTotalDegree_4 ho hElimGtFlag hδ he₁ he hΛ hPowBound_91 extInProof hU2Impl logHeightLeNum hmodImpl hAlgebraMapIffValuation hupImpl
  have hκ : 0 < κ := by
    rw [hS.hPowIdentity]
    exact Nat.ceil_pos.2 (pow_pos (inv_pos.2 hS.ε_pos) 2)
  have hM : 0 < Real.sqrt (Fintype.card (matrixInProof_2 κ m)) :=
    Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos_iff.2 ⟨((⟨0, hκ⟩ : Fin κ), (0 : Fin (m + 1)))⟩)
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith [hS.leTransLe]
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  have hLogBound_38 : 0 ≤ Real.log N :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hcard : (Fintype.card (matrixInProof_2 κ m) : ℝ) = κ * (m + 1) := by
    simp [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
  have h4 : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hc : Θ ^ (4000 : ℝ) ≤ sc.T := by
      have h' : Θ ^ (4000 : ℝ) ≤ Θ ^ ((max (max (max c₁ c₂) (max c₃ c₄)) 4000 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (by exact_mod_cast (le_max_right _ _))
      rw [Real.rpow_natCast] at h'
      exact le_trans h' hS.hPowBound_11
    calc Θ ^ 4 = (Θ ^ (4000 : ℝ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_mul (by linarith), show (4000 : ℝ) * (1 / 1000) = ((4 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hFrameIdentity_4 _) hc (by norm_num)
  have hprodImpl : Real.log (∏ _α : matrixInProof_2 κ m, (N : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hcard]
    have hLe_51 : (κ : ℝ) ≤ Θ := hS.realInProof_13
    have hMBound_6 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith [hS.realInProof_9]
    have h3 : 0 ≤ Θ ^ 3 := pow_nonneg hFrameIdentity_4 3
    calc (κ : ℝ) * (m + 1) * Real.log N ≤ Θ * (2 * Θ) * Θ := by
          apply mul_le_mul _ hS.expBound_3 hLogBound_38 (mul_nonneg hFrameIdentity_4 (by linarith))
          exact mul_le_mul hLe_51 hMBound_6 (by positivity) hFrameIdentity_4
      _ ≤ Θ ^ 4 := by
          rw [show Θ * (2 * Θ) * Θ = 2 * Θ ^ 3 by ring, show Θ ^ 4 = Θ * Θ ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith [hS.leTransLe]) h3
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := h4
  have discriminantInProof_6 : distLeAdd (restrictImpl 1 (fun _ : matrixInProof_2 κ m => q) y) (sc.T ^ (1 / 1000 : ℝ)) 2 0 := by
    have := restrictInProof_70 (q' := fun _ : matrixInProof_2 κ m => q) 1 y hprodImpl
    rwa [NNReal.coe_one, mul_one] at this
  refine ⟨{
    hAddBound_3 := fun α j k => addBound_367 hS.m_pos α.2 j k
    hLe_24 := fun α j k => unfoldExpLtExpLe hS.hη (-(kl : ℤ)) m α.2 j k
    hValueEqZero_3 := fun α j k hk => matrixEqZero_98 hk m α.2 j
    hSubringIdentityIdentity := fun α j k hk => subringIdentityIdentity_23 (expAddOneLeExp hS.hη hS.existsCongr hβ hk) m α.2 j
    y := restrictImpl 1 (fun _ : matrixInProof_2 κ m => q) y
    rat := P₁
    filterLeB := P₂
    abv := P₃
    upper := fun ζ₁ hG => by
      rw [div_mul_cancel₀ _ hM.ne']
      exact P₄ ζ₁ hG
    mod := discriminantInProof_6
    hPowLeQ := hLeTransIdentity_10 }, rfl⟩

end ArtinLSeries.Base
