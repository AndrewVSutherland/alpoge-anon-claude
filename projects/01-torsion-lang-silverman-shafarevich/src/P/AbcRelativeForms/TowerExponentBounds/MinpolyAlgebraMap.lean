import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

namespace Arithmetic.RelativeForm.NumberFieldLogHeightCondition_6
open Polynomial

theorem minpolyAlgebraMap {k F L : Type} [Field k] [Field F] [Algebra k F] [FiniteDimensional k F]
    [Field L] [Algebra k L] (x : F) (r : L)
    (hr : ((Algebra.lmul k F x).charpoly.map (algebraMap k L)).IsRoot r) :
    ((minpoly k x).map (algebraMap k L)).IsRoot r := by
  classical
  have : Nonempty (Fin (Module.finrank k F)) := ⟨⟨0, Module.finrank_pos⟩⟩
  set b := Module.finBasis k F
  set A := Algebra.leftMulMatrix b x with hAEqAdd
  have hA : aeval A (minpoly k x) = 0 := by
    rw [hAEqAdd, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  set SubmoduleCompletionIterateCondition := A.map (algebraMap k L) with algebraMapInProof_195
  have hCoeffMemL : aeval SubmoduleCompletionIterateCondition ((minpoly k x).map (algebraMap k L)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    have hmapImpl : SubmoduleCompletionIterateCondition = (Algebra.ofId k L).mapMatrix A := rfl
    rw [hmapImpl, Polynomial.aeval_algHom_apply, hA, map_zero]
  have hch : (Algebra.lmul k F x).charpoly = A.charpoly := by
    rw [hAEqAdd, Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix]
  rw [hch, ← Matrix.charpoly_map] at hr
  have hspec : r ∈ spectrum L SubmoduleCompletionIterateCondition := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hr
  have hmem := spectrum.subset_polynomial_aeval SubmoduleCompletionIterateCondition ((minpoly k x).map (algebraMap k L)) ⟨r, hspec, rfl⟩
  rw [hCoeffMemL, spectrum.zero_eq] at hmem
  exact Set.mem_singleton_iff.mp hmem

end Arithmetic.RelativeForm.NumberFieldLogHeightCondition_6
