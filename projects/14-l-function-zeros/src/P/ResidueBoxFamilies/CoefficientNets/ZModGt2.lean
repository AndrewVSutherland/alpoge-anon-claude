module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EntryLoc
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.CoefficientNets.UnivFilterCondition
public import P.ResidueBoxFamilies.CoefficientNets.ArtinLSeriesMatrixCondition
public import P.ResidueBoxFamilies.CoefficientNets.PowBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.InjectiveIffBijectiveBijectiveTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

theorem zModGt_56 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : FamImpl w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => zMod_23 Z (T γ)) (evalIdentity_2 q' v ρ₀ Y) (famInProof_19 r v ρ₀ T) (ResidueFamilyEstimates.oneInProof sc 5) := by
  have hR : YChooseEqZeroOfLtTheory.UnivFilterCondition_5 v T q q' (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) :=
    ⟨Real.rpow_nonneg (le_trans (by positivity) hscImpl.1) _, CardFilterPiFinsetEqOfMemToNatEqTheory.univLeCard_9 hscImpl v T hT hnm,
      CardFilterPiFinsetEqOfMemToNatEqTheory.logLePow_33 hscImpl v T hq hΓ⟩
  have h1 := YChooseEqZeroOfLtTheory.famZMod_17 (w := w) (q' := q') v ρ₀ Y T (fun i => artinLSeriesFilter_3 v i) (fun _ x => x)
    (fun _ _ => rfl) hR
  have hN : CondSuccCondition (add (CoefficientNets.InjIffRangeAddOneTheory.differentialEqAevalAeval (fun i => CoefficientNets.InjIffRangeAddOneTheory.famInProof_11 1 fun γ => artinLSeriesFilter_3 v i (T γ)) r)
      (CoefficientNets.InjIffRangeAddOneTheory.famInProof_11 ρ₀ T)) (famInProof_19 (w := w) r v ρ₀ T) 0 := by
    have := YChooseEqZeroOfLtTheory.valuationStrictBound_3
      (CondSuccCondition.add (YChooseEqZeroOfLtTheory.leAntisymmTransEq_3 (CoefficientNets.InjIffRangeAddOneTheory.famInProof_16 r v T))
        (YChooseEqZeroOfLtTheory.leAntisymmTransEq_2 (y := CoefficientNets.InjIffRangeAddOneTheory.famInProof_11 ρ₀ T) fun _ _ => rfl))
      (YChooseEqZeroOfLtTheory.leAntisymmTransEq_2 (y' := famInProof_19 (w := w) r v ρ₀ T) fun X _ => by
        simp only [add, FamImpl.famInProof_4, CoefficientNets.InjIffRangeAddOneTheory.famInProof_13]
        rfl)
    simpa using this
  have h0 : ∀ γ, Function.Bijective fun Z : (∀ α, ZMod (q' α)) => zMod_23 Z (T γ) := fun γ => by
    rw [← Finite.injective_iff_bijective]
    intro Z₁ Z₂ h
    funext α
    have := congrFun h α
    simpa [zMod_23] using this
  have h3 := pushInProof (hMap_290 := fun Z γ => zMod_23 Z (T γ)) h0 (fun _ _ => rfl) (actInProof_2 h1 hN)
  refine actInProof h3 ?_
  have := RpowAddRpowLeRpowTheory.powBoundInProof_469 hscImpl hρ
  linarith

end ArtinLSeries.ShiftedCoefficientFamilies.InjectiveIffBijectiveBijectiveTheory_2
