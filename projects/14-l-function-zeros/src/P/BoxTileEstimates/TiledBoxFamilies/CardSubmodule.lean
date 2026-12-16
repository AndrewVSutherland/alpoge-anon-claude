module

public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.SpanUniv
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxAbsSumLeSumAbsTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem cardSubmodule_8 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {Pl rInProof_4 σ : Type} [Fintype σ] [DecidableEq σ]
    (e : InjectiveElimCondition Pl rInProof_4 σ) {st : σ → ℕ → ℝ → ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ) (V : MixedSampleSpace → Box Q) (hV : IsUniformLocal V) :
    |radius ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y V) ^ 2 - rangeIoi_4 sc.n st| ≤
      Fintype.card σ * (100 * sc.e * sc.T) := by
  set X : MixedSampleSpace → Box Q := fun o => e.mvPolynomialDvdAeval u (V o) with hX
  have hXLeExp : IsUniformLocal X := FamilyOperations.comapGt (e.submoduleCondition_3 u) V hV
  have hpi := iffCardSubmoduleIndep.mp (show IsUniformLocal fun ω α => (fun α ω => X ω α) α ω from hXLeExp)
  have hc : ∀ α, ((J α).Y (fun o => X o α)).firstMoment = 0 ∧ IsFixedByStabilizer (fun o => X o α) ((J α).Y (fun o => X o α)) :=
    fun α => ⟨(J α).mean _ (hpi.1 α), (J α).fix _ (hpi.1 α)⟩
  obtain ⟨-, hn, -⟩ := zMod_8 hpi.2 hc hc
  have hY : (famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y V =
      boxSum Finset.univ fun α => (J α).Y (fun o => X o α) := rfl
  rw [hY, hn, rangeIoi_4, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ α, |radius ((J α).Y (fun o => X o α)) ^ 2 - rangeIoi sc.n (st α) (st α)|
      ≤ ∑ _α : σ, 100 * sc.e * sc.T :=
        Finset.sum_le_sum fun α _ => (J α).rangeIoiLeMul w (hpi.1 α)
    _ = Fintype.card σ * (100 * sc.e * sc.T) := by simp

end ArtinLSeries.BoxTileEstimates.BoxAbsSumLeSumAbsTheory
