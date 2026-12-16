module
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.BoxTileEstimates.RationalApproximation.DistLeMul
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory_3

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem famProductSubmodules {N : ℕ} {Γ : Type} [Fintype Γ] {F : Fin N → FamImpl w Γ} {S Λ e : ℝ}
    (h : ∀ l, distLeAdd (F l) S Λ e) : distLeAdd (FamImpl.productSubmodules F) S (N * Λ) (N * e) := by
  intro X X' hX hX' τ inlInProof_57 hτ1 hpr
  have hExpLeMul_4 : ∀ l, IsUniformLocal fun o => X o l := fun l =>
    ((iffCardSubmoduleIndep (E := fun l o => X o l)).mp hX).1 l
  have hHX_5 : ∀ l, IsUniformLocal fun o => X' o l := fun l =>
    ((iffCardSubmoduleIndep (E := fun l o => X' o l)).mp hX').1 l
  have hHX_4 : ∀ l, eventProbability (fun o => X o l ≠ X' o l) ≤ τ := fun l =>
    le_trans (measureReal_mono fun o (ho : X o l ≠ X' o l) (hc : X o = X' o) => ho (congrFun hc l)) hpr
  have hl : ∀ l, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l) ≤ e + Λ * toFunToLex τ S :=
    fun l => h l _ _ (hExpLeMul_4 l) (hHX_5 l) τ inlInProof_57 hτ1 (hHX_4 l)
  show dist (FamImpl.spanUniv_5 F X) (FamImpl.spanUniv_5 F X') ≤ N * e + N * Λ * toFunToLex τ S
  unfold FamImpl.spanUniv_5
  refine (LeDivSelfDistTriangleRightTheory.distBound_60 _ _ _).trans ?_
  calc ∑ l ∈ Finset.univ, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l)
      ≤ ∑ _l : Fin N, (e + Λ * toFunToLex τ S) := Finset.sum_le_sum fun l _ => hl l
    _ = N * e + N * Λ * toFunToLex τ S := by simp; ring

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory_3
