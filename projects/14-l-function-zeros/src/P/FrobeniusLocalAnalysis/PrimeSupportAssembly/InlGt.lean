module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.Vright
public import P.ResidueBoxFamilies.FamilyOperations.Restrict

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ScMulDivCancelRightTheory

theorem distBound_49 {X σ : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (u v : σ → X) (l : List σ) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun k => dist (u k) (v k)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

theorem distBound_28 {X σ : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (s : Finset σ) (u v : σ → X) :
    dist (boxSum s u) (boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  exact distBound_49 u v s.toList

theorem inlGt_11 {α β Γ Φ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype Γ]
    [Fintype Φ] (Z : MixedSampleSpace → (α ⊕ β → Γ) × Φ) (hZImpl : IsUniformLocal Z) : IsUniformLocal fun o a => (Z o).1 (Sum.inl a) := by
  have h₁ := ArtinLSeries.FamilyOperations.comapGt ArtinLSeries.FamilyOperations.toFunInvFunMap_2 Z hZImpl
  have h₂ := ArtinLSeries.FamilyOperations.comapGt (ArtinLSeries.FamilyOperations.uniqueApplySymmApply (Equiv.sumArrowEquivProdArrow α β Γ)) _ h₁
  exact ArtinLSeries.FamilyOperations.comapGt ArtinLSeries.FamilyOperations.toFunInvFunMap_2 _ h₂

end ScMulDivCancelRightTheory

end ArtinLSeries
