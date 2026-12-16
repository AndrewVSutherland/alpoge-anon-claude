module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MLeNNeZero
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistLePow

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NeZeroSubmoduleExpIdentityMLeNData
variable {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData)

theorem distBound_280 (u v : E.w.W.M.F) :
    dist (E.mLeN_2 u) (E.mLeN_2 v) ≤ (E.A : ℝ) * dist u v := by
  have h1 := (E.S.surjectiveIffValuation.integralIdentityIdentity (E.A • u) (E.A • v)).1
  have h2 : dist (E.A • u).shiftByNegFirstMoment (E.A • v).shiftByNegFirstMoment ≤ dist (E.A • u) (E.A • v) :=
    L2Filtration.distBound_2 E.S.surjectiveIffValuation.totalRank_eq_one _ _
  calc dist (E.mLeN_2 u) (E.mLeN_2 v) ≤ dist (E.A • u) (E.A • v) := h1.trans h2
    _ = (E.A : ℝ) * dist u v := distIdentity _ _ _

theorem distLeSubgroupEquiv : dist F.x' (E.mLeN_2 F.p) ≤ (E.A : ℝ) * radius F.subgroupEquiv_3 := by
  refine (distBound_280 _ _).trans (le_of_eq ?_)
  rw [dist_comm, distIdentity_4]

theorem distBound_283 (j : Fin F.M) : dist F.x' (F.commuteIdentity j) ≤ (E.A : ℝ) * dist (F.matrixInProof_23 j) F.subgroupEquiv_3 := by
  refine (distBound_280 _ _).trans (mul_le_mul_of_nonneg_left ?_ (E.A).2)
  have h := distBound F.p F.subgroupEquiv_3 F.p (F.matrixInProof_23 j)
  rw [dist_self, zero_add, dist_comm F.subgroupEquiv_3] at h
  exact h

theorem spanUnivDist {n n' : E.S.X} (hn : E.S.integralIdentity n = 0) (hn' : E.S.integralIdentity n' = 0) :
    |(E.S.b F.Y n - E.S.b F.spanUniv_3 n) - (E.S.b F.Y n' - E.S.b F.spanUniv_3 n')| ≤ radius F.mLeN * dist n n' := by
  have h := (E.S.surjectiveIffValuation.integralIdentityIdentity F.Y F.spanUniv_3).2.2.2.2 n n' hn hn'
  have h2 : dist F.Y.shiftByNegFirstMoment F.spanUniv_3.shiftByNegFirstMoment ≤ radius F.mLeN := by
    refine (L2Filtration.distBound_2 E.S.surjectiveIffValuation.totalRank_eq_one _ _).trans (le_of_eq ?_)
    rw [NeZeroSubmoduleExpIdentityMLeNData.Y, boxMidIdentityEq, dist_comm, distIdentity_4]
  exact h.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)

theorem integralIdentityEqZero_5 (u : E.w.W.M.F) : E.S.integralIdentity (E.mLeN_2 u) = 0 :=
  (E.S.surjectiveIffValuation.integralIdentityIdentity (E.A • u) (E.A • u)).2.1

theorem valueNonneg_370 : 0 ≤ F.distBound_89 := by
  have hM : (1 : ℝ) ≤ F.M := by exact_mod_cast F.addBound_30
  have : (F.M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  exact mul_nonneg (sq_nonneg _) (by linarith)

theorem distLePow_35 {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hc : ∀ j, dist (F.matrixInProof_23 j) F.subgroupEquiv_3 ≤ Real.sqrt (F.distBound_89 + δ))
    (spanUniv_33 : ∑ j, (E.S.b (F.matrixInProof_23 j) F.grpOver - E.S.b F.subgroupEquiv_3 F.grpOver) ≤ (F.M : ℝ) * ε)
    (hβ : ∀ j, (E.A : ℝ) * F.distBound_89 - ε ≤ E.S.b (F.matrixInProof_23 j) (F.commuteIdentity j) - E.S.b F.subgroupEquiv_3 (F.commuteIdentity j)) :
    dist F.grpOver F.x' ^ 2 ≤ 3 * (E.A : ℝ) ^ 2 * δ + 4 * (E.A : ℝ) * ε := by
  have : Nonempty E.S.surjectiveIffValuation.T.toLatticeSystem.X := ⟨E.S.isUnitIffEval 0⟩
  have hs : (Finset.univ : Finset (Fin F.M)).Nonempty := ⟨⟨0, F.addBound_30⟩, Finset.mem_univ _⟩
  have hcard : ((Finset.univ : Finset (Fin F.M)).card : ℝ) = F.M := by simp
  refine LocalImpl.MetricSpaceDivPowTheory.distLePow_38 E.S.surjectiveIffValuation hs F.matrixInProof_23 F.subgroupEquiv_3 F.commuteIdentity
    (fun j _ => ⟨E.S.surjectiveIffValuation.integralIdentityMem _, integralIdentityEqZero_5 _⟩) F.valueNonneg_370 hδ hε (E.A).2 (fun j _ => hc j)
    (by rw [hcard]; exact spanUniv_33) (fun j _ => hβ j) ⟨E.S.surjectiveIffValuation.integralIdentityMem _, integralIdentityEqZero_5 _⟩ (fun j _ => ?_)
  exact (F.distBound_283 j).trans (mul_le_mul_of_nonneg_left (hc j) (E.A).2)

theorem subgroupEquivEqMul (n : E.S.X) : E.S.b F.subgroupEquiv_3 n = (F.M : ℝ)⁻¹ * E.S.b F.C n := by
  have h := E.S.surjectiveIffValuation.natAbsEqMul ((F.M : ℝ≥0)⁻¹) 0 F.C n
  rw [L2Filtration.natAbsEqX] at h
  simpa [NeZeroSubmoduleExpIdentityMLeNData.subgroupEquiv_3] using h


end NeZeroSubmoduleExpIdentityMLeNData

end ArtinLSeries.LocalResolutionData

end
