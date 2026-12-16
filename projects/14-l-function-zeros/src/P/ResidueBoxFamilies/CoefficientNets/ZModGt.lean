module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EntryLoc
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
import P.ResidueBoxFamilies.CoefficientNets.UnivFilterCondition
import P.ResidueBoxFamilies.CoefficientNets.ArtinLSeriesMatrixCondition
import P.ResidueBoxFamilies.CoefficientNets.FamDistGt
import P.ResidueBoxFamilies.CoefficientNets.PowBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.BijectiveRpowNonnegTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

theorem zModGt_46 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : FamImpl w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => zMod_23 Z (T γ)) (evalIdentity_2 q' v ρ₀ Y) (famInProof_14 ((r : ℝ≥0) + ρ₀) T) (ResidueFamilyEstimates.oneInProof sc 5) := by
  have hR : YChooseEqZeroOfLtTheory.UnivFilterCondition_5 v T q q' (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) := by
    exact ⟨Real.rpow_nonneg (le_trans (by positivity) hscImpl.1) _, CardFilterPiFinsetEqOfMemToNatEqTheory.univLeCard_9 hscImpl v T hT hnm,
      CardFilterPiFinsetEqOfMemToNatEqTheory.logLePow_33 hscImpl v T hq hΓ⟩
  have polynomialPadicAlgCl_2 := YChooseEqZeroOfLtTheory.famZMod_17 (w := w) (q' := q') v ρ₀ Y T (h := fun _ x => x)
    (g := fun i => artinLSeriesFilter_3 v i) (fun _ _ => rfl) hR
  have valuationAlgebraMap_5 := FamilyOperations.actInProof_2 polynomialPadicAlgCl_2 (ZeroSmulDistSelfTheory.famDistGt (w := w) T r ρ₀)
  have hbij : ∀ γ, Function.Bijective fun Z : (∀ α, ZMod (q' α)) => zMod_23 Z (T γ) := by
    intro γ
    refine ⟨fun Z Z' h => ?_, fun Z => ⟨zMod_23 Z (-T γ), ?_⟩⟩
    · funext α
      have := congrFun h α
      simpa [zMod_23] using this
    · funext α
      simp [zMod_23]
  have hpushImpl := FamilyOperations.pushInProof (hMap_290 := fun Z γ => zMod_23 Z (T γ)) hbij (fun _ _ => rfl) valuationAlgebraMap_5
  have hErrBound := RpowAddRpowLeRpowTheory.powBoundInProof_469 hscImpl hρ
  exact FamilyOperations.actInProof hpushImpl (by simpa using hErrBound)

end ArtinLSeries.ShiftedCoefficientFamilies.BijectiveRpowNonnegTheory
