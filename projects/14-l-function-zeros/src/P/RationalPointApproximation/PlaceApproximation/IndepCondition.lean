module

public import P.RationalPointApproximation.PlaceApproximation.DistBound2
public import P.RationalPointApproximation.PlaceApproximation.DerivationIntermediateFieldConditionDrop

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def artinLSeries_12 (h : Ext L) (r' : ℝ) : Set h.W.M.F :=
  {z | CardFilterCondition z ∧ StepConditionCondition z ∧ radius z ≤ r' ∧ ∃ I : Finset MixedAlphabetIndex, AtTopHQCondition I ∧ RenamingDisjointCondition I z}

structure IndepCondition (h : SubmoduleMaskElimMaskData L) (p : valuationSubringInProof L) {ι : Type} (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (ρ o : ℝ) where
  hMap_8 : ι → h.W.M.F × h.W.M.F
  I₀ : Finset MixedAlphabetIndex
  overLine : ∀ i, RenamingDisjointCondition I₀ (hMap_8 i).1 ∧ RenamingDisjointCondition I₀ (hMap_8 i).2
  θ : ℝ
  hValuePos_15 : 0 < θ
  isOpenMemTarget : ∀ i, o + dist (hMap_8 i).1 (ℓ i).1 ≤ θ ∧ o + dist (hMap_8 i).2 (ℓ i).2 ≤ θ
  norm_le : ∀ i, radius (hMap_8 i).1 ≤ ρ ∧ radius (hMap_8 i).2 ≤ ρ
  s : MvPolynomialSmallAevalIsLeftData h p
  Y : Finset h.W.M.F
  PrImpl : Finset (h.W.M.F × h.W.M.F)
  mem : ∀ i, (inlInProof_7 h.toExt).φ (hMap_8 i).1 ∈ Y ∧ A • (inlInProof_7 h.toExt).φ (hMap_8 i).2 ∈ Y ∧
    ((inlInProof_7 h.toExt).φ (hMap_8 i).1, A • (inlInProof_7 h.toExt).φ (hMap_8 i).2) ∈ PrImpl ∧
    ((inlInProof_7 h.toExt).φ (hMap_8 i).1, 0) ∈ PrImpl
  e : ℝ
  ε : ℝ
  κ : ℝ
  r : ℝ
  r' : ℝ
  t : ℝ≥0
  polynomialMvPolynomial_10 : ComputableMultisetCondition Y PrImpl r
  adm : MatrixCondition_29 Y r' κ (artinLSeries_12 h.toExt r')
  intermediateFieldAlgebraicNumbers : (PairCondition.subInProof_54 (h.detEqFromCols p)).DerivationIntermediateFieldCondition (artinLSeries_12 h.toExt r') Y PrImpl e ε s.mvPolynomialEqAeval
  hValueNonneg_3 : 0 ≤ κ
  addLeLog : e + 2 * κ ≤ 1
  valuePos_5 : 0 < t
  wLeV : t * (ρ + θ) ≤ r'
  rBound_4 : 1 ≤ A
  powBoundInProof_5 : A * (ρ + θ) ≤ r'
  one_le : 1 ≤ r'

end ArtinLSeries.PlaceApproximation
