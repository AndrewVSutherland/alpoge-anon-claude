module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsNeZeroLog2
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsOneDivInvAnti
public import P.ResidueBoxFamilies.FamilyOperations.Restrict

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData}

theorem existsNeZeroLog_7 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q]
    {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, TendstoNhdsCondition sc → θ ≤ 1 → q' ∣ q → (q' : ℝ) * sc.T ^ c ≤ q →
    (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.AtTopMeasureCondition sc Q a) → Nonempty (w.AtTopMeasureCondition sc Q fun m μ => min (a m μ) θ) →
    Nonempty (w.AtTopMeasureCondition sc Q fun m μ => a m μ - θ) →
    (∃ ζ' : NeZeroFamZModCellData w sc q' (fun m μ => min (a m μ) θ), NeZeroSubmoduleZModData ζ') →
    ∀ {Q₂ : ℕ} [NeZero Q₂], (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.AtTopMeasureCondition sc Q₂ a) → Nonempty (w.AtTopMeasureCondition sc Q₂ fun m μ => min (a m μ) θ) →
    Nonempty (w.AtTopMeasureCondition sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ))) →
    (∃ lamInProof_89 : NeZeroFamZModCellData w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ)), NeZeroSubmoduleZModData lamInProof_89) →
    Nonempty (w.AtTopMeasureCondition sc q fun m μ => min (a m μ) θ) →
    ∀ (J : w.AtTopMeasureCondition sc q a) (J' : w.AtTopMeasureCondition sc q fun m μ => a m μ - θ),
    CondSuccCondition (univCard θ J.toNeZeroSubmoduleZModDigitsData.toFamImpl) J'.toNeZeroSubmoduleZModDigitsData.toFamImpl (oneInProof sc 4) := by
  obtain ⟨c, hc⟩ := existsNeZeroLog_4
  refine ⟨c, ?_⟩
  intro w sc q q' Q _ _ _ a θ hT hθ hdvd hq hQ hLogLePow_11 hInrEqEval hJLeIsLocalRing hInlIdentity_7 hcell Q₂ _ hQ₂ hLogLePow_18 hcellInProof_4 minInProof_25 hTLeH tmInProof hcellInProof_2 J J'
  have hLogLePow_13 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have coefficientNormInProof : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith [sc.tEqLeSelfPowLe])
    have hqQ : (q : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right hq0Impl.le coefficientNormInProof) hQ
    exact le_trans (Real.log_le_log hq0Impl hqQ) hLogLePow_11
  obtain ⟨ζ, hPowEqYIdentity, hζ⟩ := existsOneDivInvAnti hT hLogLePow_13 J
  obtain ⟨minInProof_12, rpowNeg, minInProof_13⟩ := existsOneDivInvAnti hT hLogLePow_13 J'
  obtain ⟨Jm⟩ := hcellInProof_2
  obtain ⟨hMinGt_3, -, hValueNeZero_28⟩ := existsOneDivInvAnti hT hLogLePow_13 Jm
  have h := hc hT hθ hdvd hq hQ hLogLePow_11 hInrEqEval hJLeIsLocalRing hInlIdentity_7 hcell hQ₂ hLogLePow_18 hcellInProof_4 minInProof_25 hTLeH tmInProof hζ hValueNeZero_28 minInProof_13
  rw [hPowEqYIdentity, rpowNeg] at h
  exact h

end ArtinLSeries.ResidueFamilyEstimates
