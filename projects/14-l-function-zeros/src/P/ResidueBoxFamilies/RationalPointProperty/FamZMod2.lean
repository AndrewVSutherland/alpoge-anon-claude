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
public import P.ResidueBoxFamilies.RationalPointProperty.SLePow2
public import P.ResidueBoxFamilies.RationalPointProperty.SLePow
public import P.ResidueBoxFamilies.RationalPointProperty.SLePow3
public import P.ResidueBoxFamilies.RationalPointProperty.LiftLeCard

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates ArtinLSeries.RampProfiles ArtinLSeries.Filter

def famZMod_23 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    (W : ℕ) [NeZero W] (y : FamImpl w (∀ α, ZMod (q α))) : FamImpl w (∀ α, ZMod (q α)) :=
  FamImpl.smul 5 (famZMod_2 (1 / 5) (fun _ => W) y)

theorem cellLeExp (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ C c : ℕ,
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
      RationalPointInProof (famZMod_23 W y) (5 * R' + Θ ^ C) (5 * D + sc.T ^ c) (5 * o + sc.T ^ (-(49 / 50 : ℝ))) ∧
      distLeAdd (famZMod_23 W y) (sc.T ^ (1 / 1000 : ℝ)) (5 * Λ + 100) (5 * e) ∧
      AlgebraMapCondition_2 sc (fun α : matrixInProof_2 κ m => (matrixInProof_128 η m α.2).of_applyInProof h η) (famZMod_23 W y) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T)
        (5 * δ + oneInProof sc 9) ∧
      ∀ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc W ((logbPrimeSmul m η (-(kl : ℤ)) α.2).of_applyInProof h η), (∀ α, NeZeroSubmoduleZModData (ζ α)) →
        Le zMod_2 (famZMod_23 W y) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (5 * e₁ + 5 * e + oneInProof sc 9) := by
  obtain ⟨a1, k1Impl⟩ := BaseBoxTheory.sLePow_5 hH
  obtain ⟨a2, k2Impl⟩ := BaseBoxTheory.sLePow_6 hH
  obtain ⟨a3, k3⟩ := BaseBoxTheory.sLePow_7 hH
  obtain ⟨a4Impl, k4⟩ := BaseBoxTheory.liftLeCard hH
  refine ⟨max (max a1 a2) (max a3 a4Impl), fun ce hce => ?_⟩
  obtain ⟨C1, c1, t1⟩ := k1Impl ce (le_trans ((le_max_left _ _).trans (le_max_left _ _)) hce)
  obtain ⟨C2Impl, c2, t2⟩ := k2Impl ce (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hce)
  obtain ⟨fEqFinrank, c3Impl, t3Impl⟩ := k3 ce (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hce)
  obtain ⟨logHeightDistinct, ofNatCond, univPiFinset⟩ := k4 ce (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hce)
  refine ⟨max (max C1 C2Impl) (max fEqFinrank logHeightDistinct), max (max c1 c2) (max c3Impl ofNatCond), ?_⟩
  intro B x w sc h η ε Θ m κ kl hMap N R _ H W _ hWDvdN hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
    toSInProof hMod hMatrixGtOfApply hLe
  exact ⟨t1 _ _ ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_left _ _)) B x w sc h η ε Θ m κ kl hMap N R H W hWDvdN hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ toSInProof hMod hMatrixGtOfApply hLe,
    t2 _ _ ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)) B x w sc h η ε Θ m κ kl hMap N R H W hWDvdN hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ toSInProof hMod hMatrixGtOfApply hLe,
    t3Impl _ _ ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _)) B x w sc h η ε Θ m κ kl hMap N R H W hWDvdN hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ toSInProof hMod hMatrixGtOfApply hLe,
    univPiFinset _ _ ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) B x w sc h η ε Θ m κ kl hMap N R H W hWDvdN hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ toSInProof hMod hMatrixGtOfApply hLe⟩

end ArtinLSeries.Base
