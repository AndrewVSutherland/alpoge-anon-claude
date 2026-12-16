module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.CoeToNNRealPowLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem icoEqToNNReal (E : LocalResolutionData L) {r q : ℕ} (hr : 1 ≤ r) (t : ℝ) (X : MixedSampleSpace → expIdentity E.w.D q) :
    E.icoInProof (fun j => if j < r then max t 0 else 0) r X = t.toNNReal • entropyFiltration E.w.W (E.finrankBound r X) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hk : k ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_self k)
  have h0 : ∀ i ∈ Finset.range (k + 1), i ≠ k →
      ((fun j : ℕ => if j < k + 1 then max t 0 else 0) i -
          (fun j : ℕ => if j < k + 1 then max t 0 else 0) (i + 1)).toNNReal •
        entropyFiltration E.w.W (E.finrankBound (i + 1) X) = 0 := by
    intro i hi hik
    have h1 : i < k + 1 := Finset.mem_range.1 hi
    have h2 : i + 1 < k + 1 := by omega
    simp only [if_pos h1, if_pos h2, sub_self, Real.toNNReal_zero]
    exact RadialMetricAction.zero_smul' _
  unfold ArtinLSeries.LocalResolutionData.icoInProof
  rw [ZeroFreeHalfPlane.spanIdentity_47 _ _ hk h0]
  simp only [if_pos (Nat.lt_succ_self k), if_neg (lt_irrefl (k + 1)), sub_zero]
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal', Real.coe_toNNReal', max_eq_left (le_max_right t 0)]

end ArtinLSeries.LocalResolutionData.CoeToNNRealPowLeTheory

end

