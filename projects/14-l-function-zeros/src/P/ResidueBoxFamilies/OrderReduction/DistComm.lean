module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsOneDivInvAnti
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.CoefficientNormLeTrans

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NEqSqrtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

open Classical

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem distComm {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {q : ℕ} [NeZero q] {p : ℕ → ℝ → ℝ≥0}
    (hq : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∃ (Q : ℕ) (_ : NeZero Q), (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      Nonempty (w.AtTopMeasureCondition sc Q p))
    (ζ : NeZeroFamZModCellData w sc q p) (J : w.AtTopMeasureCondition sc q p) :
    CondSuccCondition ζ.toFamImpl J.toNeZeroSubmoduleZModDigitsData.toFamImpl (2 / sc.T) ∧ CondSuccCondition J.toNeZeroSubmoduleZModDigitsData.toFamImpl ζ.toFamImpl (2 / sc.T) := by
  obtain ⟨Q, _, hQq, hLogLePow_11, ⟨hjj_2⟩⟩ := hQ
  obtain ⟨hIndep_13, hArithmeticIdentity_4, -⟩ := ResidueFamilyEstimates.existsOneDivInvAnti hT hq J
  have h1 := ResidueFamilyEstimates.coefficientNormLeTrans hQq hLogLePow_11 hjj_2 ζ hIndep_13
  rw [hArithmeticIdentity_4] at h1
  refine ⟨h1, fun X hX => ?_⟩
  rw [dist_comm]
  exact h1 X hX

end ArtinLSeries.RampProfiles.NEqSqrtTheory
