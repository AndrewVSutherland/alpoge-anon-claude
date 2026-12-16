module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistIdentity
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleMatrixGtSpan

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.HfHyTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L}

theorem artinLSeriesLocalResolutionData_4 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, MixedSampleSpace → Γ i} (hX : IsUniformLocal (fun o i => X i o)) (i : ν) : IsUniformLocal (X i) :=
  (iffCardSubmoduleIndep.mp hX).1 i

theorem spanIdentity_26 {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Option ι → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, MixedSampleSpace → Γ i} (hX : IsUniformLocal (fun o i => X i o)) (y : Option ι → w.W.M.F) (hy : ∀ i, IsPolarToInvariants (y i))
    (hf : ∀ i, IsFixedByStabilizer (X i) (y i)) :
    boxSum Finset.univ y = y none ⊞₂ boxSum Finset.univ (fun i => y (some i)) :=
  ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.spanIdentity_26 hX y hy hf

theorem matrixEqZero_106 {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Option ι → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, MixedSampleSpace → Γ i} (hX : IsUniformLocal (fun o i => X i o)) (y y' : Option ι → w.W.M.F) (hy : ∀ i, IsPolarToInvariants (y i))
    (hy' : ∀ i, IsPolarToInvariants (y' i)) (hf : ∀ i, IsFixedByStabilizer (X i) (y i)) (hf' : ∀ i, IsFixedByStabilizer (X i) (y' i)) :
    conePairing (y none) (boxSum Finset.univ fun i => y' (some i)) = 0 := by
  have h0 : IsPolarToInvariants (0 : w.W.M.F) := fun p _ => by simp
  let u : Option ι → w.W.M.F := fun i => Option.elim i (y none) fun _ => 0
  let u' : Option ι → w.W.M.F := fun i => Option.elim i 0 fun j => y' (some j)
  have isUnitSubmoduleSubfield : ∀ i, IsPolarToInvariants (u i) := by
    intro i; rcases i with _ | j
    · exact hy none
    · exact h0
  have matrixCondition_95 : ∀ i, IsPolarToInvariants (u' i) := by
    intro i; rcases i with _ | j
    · exact h0
    · exact hy' (some j)
  have huf : ∀ i, IsFixedByStabilizer (X i) (u i) := by
    intro i; rcases i with _ | j
    · exact hf none
    · exact fun g _ => valueEqZero_4 g
  have hSubmoduleMatrixEqBy_3 : ∀ i, IsFixedByStabilizer (X i) (u' i) := by
    intro i; rcases i with _ | j
    · exact fun g _ => valueEqZero_4 g
    · exact hf' (some j)
  have hb : boxSum Finset.univ u = y none :=
    LevelLift.spanIdentity_9 (Finset.mem_univ none) fun i _ hi => by
      rcases i with _ | j
      · exact absurd rfl hi
      · rfl
  have hb' : boxSum Finset.univ u' = boxSum Finset.univ fun i => y' (some i) := by
    rw [ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.spanIdentity_26 hX u' matrixCondition_95 hSubmoduleMatrixEqBy_3]
    show (0 : w.W.M.F) ⊞₂ boxSum Finset.univ (fun i => y' (some i)) = _
    simp
  have key := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixIdentity_40 hX u u' isUnitSubmoduleSubfield matrixCondition_95 huf hSubmoduleMatrixEqBy_3
  rw [hb, hb'] at key
  rw [key]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases i with _ | j
  · show conePairing (y none) 0 = 0
    simp
  · show conePairing 0 (y' (some j)) = 0
    simp

end ArtinLSeries.LocalResolutionData.HfHyTheory

end
