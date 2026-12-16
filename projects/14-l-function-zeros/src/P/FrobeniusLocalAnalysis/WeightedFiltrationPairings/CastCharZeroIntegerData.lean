module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MLeNNeZero

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NodupConsNodupToListTheory_2

variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem foldrIdentity_9 (t : ℝ≥0) (l : List X) :
    t • l.foldr (· ⊞₂ ·) 0 = (l.map (t • ·)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show t • (0 : X) = 0
    rw [← RadialMetricAction.zero_smul' (0 : X), smul_smul, mul_zero]
  | cons x l ih => rw [List.foldr_cons, List.map_cons, List.foldr_cons, boxIdentity, ih]

theorem spanIdentity_129 {σ : Type} (t : ℝ≥0) (s : Finset σ) (u : σ → X) :
    t • boxSum s u = boxSum s fun i => t • u i := by
  unfold boxSum
  rw [foldrIdentity_9, List.map_map]
  rfl

theorem foldrEqZero_8 (l : List X) (h : ∀ x ∈ l, x = 0) : l.foldr (· ⊞₂ ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldr_cons, h x (by simp), ih fun y hy => h y (by simp [hy]), xIdentity]

theorem foldrIdentity_5 {σ : Type} (u : σ → X) (a : σ) (l : List σ) (hl : l.Nodup) (ha : a ∈ l)
    (hu : ∀ i ∈ l, i ≠ a → u i = 0) : (l.map u).foldr (· ⊞₂ ·) 0 = u a := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.map_cons, List.foldr_cons]
    rw [List.nodup_cons] at hl
    by_cases hx : x = a
    · subst hx
      rw [foldrEqZero_8 _ fun y hy => ?_, boxEqTop]
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      exact hu i (by simp [hi]) fun h => hl.1 (h ▸ hi)
    · rw [hu x (by simp) hx, xIdentity]
      exact ih hl.2 ((List.mem_cons.1 ha).resolve_left (Ne.symm hx)) fun i hi => hu i (by simp [hi])

end NodupConsNodupToListTheory_2

namespace NeZeroSubmoduleExpIdentityMLeNData

variable {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData)

def CastCharZeroIntegerData (w : Fin F.M → ℝ≥0) : E.w.W.M.F := boxSum Finset.univ fun j => w j • F.matrixInProof_23 j

theorem unfoldSpanIdentityEq_3 : F.CastCharZeroIntegerData 1 = F.C := by
  unfold CastCharZeroIntegerData C
  exact spanIdentity fun j _ => by rw [Pi.one_apply, one_smul]

theorem subgroupEquivIdentity_4 : F.CastCharZeroIntegerData (fun _ => (F.M : ℝ≥0)⁻¹) = F.subgroupEquiv_3 := by
  unfold CastCharZeroIntegerData subgroupEquiv_3 C
  rw [NodupConsNodupToListTheory_2.spanIdentity_129]

theorem singleEqMatrix_2 (j : Fin F.M) : F.CastCharZeroIntegerData (Pi.single j 1) = F.matrixInProof_23 j := by
  unfold CastCharZeroIntegerData
  unfold boxSum
  refine (NodupConsNodupToListTheory_2.foldrIdentity_5 _ j _ (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ _))
    fun i _ hi => ?_).trans ?_
  · rw [Pi.single_eq_of_ne hi, RadialMetricAction.zero_smul']
  · rw [Pi.single_eq_same, one_smul]

theorem unfoldSpanIdentityEq_5 (t : ℝ≥0) (w : Fin F.M → ℝ≥0) : t • F.CastCharZeroIntegerData w = F.CastCharZeroIntegerData (t • w) := by
  unfold CastCharZeroIntegerData
  rw [NodupConsNodupToListTheory_2.spanIdentity_129]
  exact spanIdentity fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

end NeZeroSubmoduleExpIdentityMLeNData

end ArtinLSeries.LocalResolutionData

end
