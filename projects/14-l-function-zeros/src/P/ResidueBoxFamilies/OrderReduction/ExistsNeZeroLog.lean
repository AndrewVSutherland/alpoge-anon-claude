module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.HXApprox
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EquivAddRight
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsNeZeroLog

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {a b : ℕ → ℝ → ℝ≥0}

theorem zMod_131 (hab : ∀ m μ, a m μ ≤ b m μ) {Q Q' : ℕ} [NeZero Q] [NeZero Q'] (J : w.AtTopMeasureCondition sc Q a)
    (J' : w.AtTopMeasureCondition sc Q' b) (hQ : (Q' : ℝ) * sc.T ^ 4 ≤ Q) (hT : TendstoNhdsCondition sc) (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (zMod_29 Q Q') J.toNeZeroSubmoduleZModDigitsData.toFamImpl J'.toNeZeroSubmoduleZModDigitsData.toFamImpl (oneInProof sc 1) := by
  exact AddLeftHconeTheory.zMod_152 hab J J' hQ hT

theorem zMod_52 (hab : ∀ m μ, a m μ ≤ b m μ) {Q q : ℕ} [NeZero Q] [NeZero q] (J : w.AtTopMeasureCondition sc Q a)
    (indepInProof_52 : w.AtTopMeasureCondition sc Q b)
    {Q₂ : ℕ} [NeZero Q₂] (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (hLogLePow_18 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (indepInProof_51 : w.AtTopMeasureCondition sc Q₂ a)
    {ζ : NeZeroFamZModCellData w sc q b} (hζ : NeZeroSubmoduleZModData ζ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : TendstoNhdsCondition sc) :
    Le (zMod_29 Q q) J.toNeZeroSubmoduleZModDigitsData.toFamImpl ζ.toFamImpl (oneInProof sc 1) := by
  exact FxSubRightTheory.equivAddRight hab J indepInProof_52 hQ₂ hLogLePow_18 indepInProof_51 hζ hQ hLogLePow_11 hT

theorem existsNeZeroLog_2 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {a b : ℕ → ℝ → ℝ≥0},
    (∀ m μ, a m μ ≤ b m μ) → ∀ {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q] (_J : w.AtTopMeasureCondition sc Q a)
    (_J' : w.AtTopMeasureCondition sc Q b) {Q₂ : ℕ} [NeZero Q₂] (indepInProof_51 : w.AtTopMeasureCondition sc Q₂ a) {ζ : NeZeroFamZModCellData w sc q a} {ζ' : NeZeroFamZModCellData w sc q' b}, NeZeroSubmoduleZModData ζ → NeZeroSubmoduleZModData ζ' →
    (q' : ℝ) * sc.T ^ c ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → TendstoNhdsCondition sc →
    Le (zMod_29 q q') ζ.toFamImpl ζ'.toFamImpl (oneInProof sc 2) := by
  exact ValAddOfLtRpowAddOneTheory.existsNeZeroLog_6

end ArtinLSeries.ResidueFamilyEstimates
