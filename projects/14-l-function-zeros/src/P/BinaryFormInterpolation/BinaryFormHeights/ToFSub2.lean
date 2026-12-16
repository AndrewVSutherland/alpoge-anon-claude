module
public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.Move

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights

open ArithmeticProofFramework ZeroFreeHalfPlane ZeroFreeHalfPlane.Field RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L) {k : ℕ}

def evalIdentity (k b : ℕ) : ℕ := 2 * k * b

def normLeN {h : SubmoduleMaskElimMaskData L} (E : h.SupportMonomialDataMatrixExtData k) (v : Fin k) : (𝓞 L)[X] := BinaryForms.rowPolynomial (E.existsIsUnitFactorial v) 0

def supportMonomialMatrixMatrix {h : SubmoduleMaskElimMaskData L} (E : h.SupportMonomialDataMatrixExtData k) (v : Fin k) : (𝓞 L)[X] := BinaryForms.rowPolynomial (E.existsIsUnitFactorial v) 1

def coeffMembershipIdentity {h : SubmoduleMaskElimMaskData L} (E : h.SupportMonomialDataMatrixExtData k) : (𝓞 L)[X] := ∏ v, normLeN E v

def rangeCoeff (F : (𝓞 L)[X]) (d : ℕ) (p : L × L) : L :=
  ∑ i ∈ Finset.range (d + 1), ((F.coeff i : 𝓞 L) : L) * p.1 ^ i * p.2 ^ (d - i)

def subInProof_90 {h : SubmoduleMaskElimMaskData L} (E : h.SupportMonomialDataMatrixExtData k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e : ℕ) : h.W.M.Sub (Fin e) :=
  SubmoduleSystem.Sub.map (BinaryForms.symPowMatrix (E.g v) e) (BinaryForms.piSubspace fun i : Fin e => (z v).step ((a : ℝ) - (i : ℝ)))

def subInProof_38 (z : Fin k → h.W.M.F) (b : ℕ) : h.W.M.Sub (Fin k × Fin (2 * b)) :=
  BinaryForms.piSubspace fun p : Fin k × Fin (2 * b) => (z p.1).step ((b : ℝ) - (p.2 : ℝ))

def trdegEqCardinal {h : SubmoduleMaskElimMaskData L} (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) : Matrix (Fin k × Fin (2 * b)) (Fin (evalIdentity k b)) (𝓞 L) :=
  fun p j => (BinaryForms.rowPolynomial (E.existsIsUnitFactorial p.1)⁻¹ 0 ^ (j : ℕ) * BinaryForms.rowPolynomial (E.existsIsUnitFactorial p.1)⁻¹ 1 ^ (evalIdentity k b - 1 - j)).coeff p.2

def isPullbackSpec {h : SubmoduleMaskElimMaskData L} (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) (𝓞 L) :=
  fun r p => (normLeN E p.1 ^ (p.2 : ℕ) * supportMonomialMatrixMatrix E p.1 ^ (2 * b - 1 - p.2) *
    ∏ v' ∈ Finset.univ.erase p.1, normLeN E v' ^ (2 * b)).coeff r

def bbImpl {h : SubmoduleMaskElimMaskData L} (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) : Matrix (Fin (evalIdentity k b)) (Fin (evalIdentity k b)) (𝓞 L) :=
  fun r m => (coeffMembershipIdentity E ^ ((evalIdentity k b - 1 - m) / k) * X ^ (m : ℕ)).coeff r

def gam (E : h.SupportMonomialDataMatrixExtData k) (z : Fin k → h.W.M.F) (b : ℕ) : h.W.M.Sub (Fin (evalIdentity k b)) :=
  SubmoduleSystem.Sub.comap (toF (trdegEqCardinal E b)) (subInProof_38 h z b)

def subEvalIdentity (E : h.SupportMonomialDataMatrixExtData k) (z : Fin k → h.W.M.F) (b : ℕ) : h.W.M.Sub (Fin (evalIdentity k b)) :=
  SubmoduleSystem.Sub.comap (toF (bbImpl E b)) (gam h E z b)

def matrixIdentity_10 (E : h.SupportMonomialDataMatrixExtData k) (z : Fin k → h.W.M.F) (b : ℕ) : ℝ :=
  h.onePoint (subEvalIdentity h E z b) - h.onePoint (subInProof_38 h z b)

def artinLSeriesSubring (z : Fin k → h.W.M.F) (b : ℕ) : Fin k → h.W.M.F := fun v => (z v).truncate (b : ℝ≥0)

end ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights
