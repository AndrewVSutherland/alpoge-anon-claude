module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.RestrictGtCard

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem famGtCard_6 {qs Qs : σ → ℕ} [∀ α, NeZero (qs α)] [∀ α, NeZero (Qs α)]
    {as : σ → ℕ → ℝ → ℝ≥0} (hQ : ∀ α, (qs α : ℝ) * sc.T ^ 10 ≤ Qs α) (hLogLePow_11 : ∀ α, Real.log (Qs α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : TendstoNhdsCondition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (_J : ∀ α, w.AtTopMeasureCondition sc (Qs α) (as α)) {ζ : ∀ α, NeZeroFamZModCellData w sc (qs α) (as α)} (hζ : ∀ α, NeZeroSubmoduleZModData (ζ α))
    {S : ℝ} (hS : ∑ α, Real.log (Qs α) ≤ S) :
    distLeAdd (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) S 2 (2 * oneInProof sc 1 * √(Fintype.card σ)) := by
  have hR := restrictGtCard (w := w) (sc := sc) hQ hLogLePow_11 hT hσ _J hζ
  have hM : distLeAdd (restrictImpl 1 qs (FamImpl.productSubmodules fun α => (_J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) S 2 0 := by
    have h := restrictInProof_70 (q' := qs) (1 : ℝ≥0) (FamImpl.productSubmodules fun α => (_J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (S := S)
      (by
        rw [Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Qs α))]
        exact hS)
    have h2 : (2 : ℝ) * ((1 : ℝ≥0) : ℝ) = 2 := by norm_num
    rwa [h2] at h
  intro X X' hX hX' τ inlInProof_57 hτ1 hpr
  have h1 := hR X hX
  have h2 := hR X' hX'
  have h3 := hM X X' hX hX' τ inlInProof_57 hτ1 hpr
  have t := dist_triangle4 ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X)
    ((restrictImpl 1 qs (FamImpl.productSubmodules fun α => (_J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X)
    ((restrictImpl 1 qs (FamImpl.productSubmodules fun α => (_J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X')
    ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X')
  rw [dist_comm] at h1
  linarith

end ArtinLSeries.ResidueFamilyEstimates
