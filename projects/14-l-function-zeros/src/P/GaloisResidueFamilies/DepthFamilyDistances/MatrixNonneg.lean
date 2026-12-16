module

public import P.GaloisResidueFamilies.DepthFamilyDistances.ZModLePow
import P.ResidueConePoints.ProfileSpans.ValuePos
import P.ResidueConePoints.ProfileLinks.SpanRange
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Core
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.IsGaloisDistTriangleTheory.IsGaloisLeSqrtOfSqLeTheory.CoreHATheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixNonneg_32 (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) (P : Nat.Primes) {ν ν' : Type} [Fintype ν] [Fintype ν']
    {n n' : ℕ} {A : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {A' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, MeasurableCondition n (A i)) (hA' : ∀ i, MeasurableCondition n' (A' i))
    {E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} {E' : ν' × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n')}
    {V : ν → MixedSampleSpace → 𝓞 L} {V' : ν' → MixedSampleSpace → 𝓞 L} {ε ε' : ℝ} (hE : w.ScCondition P n ε E V) (hEImpl : w.ScCondition P n' ε' E' V') :
    0 ≤ conePairing (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P n (A i) (E i))
      (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P n' (A' i) (E' i)) := by
  classical
  have hE0 : IsUniformLocal fun o i => E i o := hE.1
  have hAlgebraMapNeRatFunc : IsUniformLocal fun o i => E' i o := hEImpl.1
  have hEi : ∀ i, IsUniformLocal (E i) := (ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep.mp hE0).1
  have hHA : ∀ j, IsUniformLocal (E' j) := (ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep.mp hAlgebraMapNeRatFunc).1
  have single : ∀ i j, 0 ≤ conePairing (w.derivationInProof.coneImpl P n (A i) (E i)) (w.derivationInProof.coneImpl P n' (A' j) (E' j)) := by
    intro i j
    simp only [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl]
    split_ifs with h
    · rw [((w.derivationInProof.core P).isometryDistEqEq_2 _ _).1]
      exact ZeroFreeHalfPlane.Cone.valuePos_11 _ (hA i) (hEi i)
        ((ZeroFreeHalfPlane.Cone.NatCastZmodValOnePointTheory.submoduleMatrixSpanRange _ (hA' j) (hHA j)).impMono (hHA j).1)
    · simp
  set u := fun i => w.derivationInProof.coneImpl P n (A i) (E i)
  set v := fun j => w.derivationInProof.coneImpl P n' (A' j) (E' j)
  calc (0 : ℝ) ≤ ∑ i, ∑ j, conePairing (u i) (v j) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => single i j
    _ ≤ ∑ i, conePairing (u i) (boxSum Finset.univ v) := Finset.sum_le_sum fun i _ => matrixBound_2 _ _ _
    _ = ∑ i, conePairing (boxSum Finset.univ v) (u i) := Finset.sum_congr rfl fun i _ => matrixIdentity _ _
    _ ≤ conePairing (boxSum Finset.univ v) (boxSum Finset.univ u) := matrixBound_2 _ _ _
    _ = conePairing (boxSum Finset.univ u) (boxSum Finset.univ v) := matrixIdentity _ _

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.IsGaloisDistTriangleTheory.IsGaloisLeSqrtOfSqLeTheory.CoreHATheory
