module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ActIdentity
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogCardLeAdd

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry
namespace IsGaloisSubTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {k : ℕ}

def subInProof_26 (E : h.SupportMonomialDataMatrixExtData k) (v : Fin k) (a : ℤ) (e : ℕ) : h.W.M.Sub (Fin e) :=
  SubmoduleSystem.Sub.map (BinaryForms.symPowMatrix (E.g v) e) (BinaryForms.piSubspace fun i : Fin e => (E.z v).step ((a : ℝ) - (i : ℝ)))

def subInProof_20 (E : h.SupportMonomialDataMatrixExtData k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : h.W.M.Sub (Fin e) :=
  ⨅ v, subInProof_26 E v (n * s v) e

open Polynomial in
def subInProof_59 (h : SubmoduleMaskElimMaskData L) (q : ℕ) {r : ℕ} (G : h.W.M.Sub (Fin r)) : h.W.M.Sub (Fin (r - q)) :=
  SubmoduleSystem.Sub.comap (toF (BinaryForms.polyMulMatrix (X ^ q : (𝓞 L)[X]) (r - q) r)) G

def subInProof_27 (h : SubmoduleMaskElimMaskData L) (i : ℕ) {r : ℕ} (G : h.W.M.Sub (Fin r)) : h.W.M.Sub Unit :=
  SubmoduleSystem.Sub.map (toF (BinaryForms.coordImpl (𝓞 L) (r - i) 0)) (subInProof_59 h i G)

theorem toFEqSupportMonomial (e : ℕ) :
    (toF (BinaryForms.coordImpl (𝓞 L) e 0) : Matrix Unit (Fin e) L) = BinaryForms.monomialRow ((0 : L), (1 : L)) e := by
  ext u j
  by_cases hj : (j : ℕ) = 0
  · simp [toF, BinaryForms.coordImpl, BinaryForms.monomialRow, hj]
  · simp [toF, BinaryForms.coordImpl, BinaryForms.monomialRow, hj, zero_pow hj]

end IsGaloisSubTheory
end ZeroFreeHalfPlane.Field
