import P.LocalDegreesAtPrimes.ImageDefectEstimates.ArithmeticAllDegreesFormCondition
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.WithBotHomogenize
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.Matrix

open Polynomial Matrix

namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

open ArithmeticProofFramework.BinaryForms

private theorem matrixIdentity_674 {R : Type} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) (α β : R) (e : ℕ) :
    symPowMatrix g (e + 1) * linearMulMatrix α β e =
      linearMulMatrix (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * symPowMatrix g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) = C α * rowPolynomial g 0 + C β * rowPolynomial g 1 := by
    simp only [rowPolynomial, map_add, map_mul]
    ring
  ext i j
  have hc : (polyMulMatrix (C α * rowPolynomial g 0 + C β * rowPolynomial g 1) e (e + 1) * symPowMatrix g e) i j =
      (polyMulMatrix (C α * rowPolynomial g 0 + C β * rowPolynomial g 1) e (e + 1) *ᵥ
        ValInjValAddNatTheory.prodGt e (rowPolynomial g 0 ^ (j : ℕ) * rowPolynomial g 1 ^ (e - 1 - j))) i := rfl
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  rw [matrixIdentity_30 (α * g 0 0 + β * g 1 0), hl, hc,
    ValInjValAddNatTheory.matrixEqProdGt _ (ValInjValAddNatTheory.matrixMatrixLtE g j), supportMonomialEqSucc]
  simp only [symPowMatrix, ValInjValAddNatTheory.prodGt, Fin.val_succ, Fin.val_castSucc, h₁, h₂, ← coeff_mul_C, ← coeff_add]
  exact congrArg (coeff · i) (by ring)

theorem matrixMatrix_7 : IsCoprimeMatrixCondition := by
  intro R _ s Q hSMemQ
  obtain ⟨u, v, huv⟩ := hSMemQ
  refine ⟨fun e => symPowMatrix !![v, s; -u, Q] e, fun e => symPowMatrix !![Q, -s; u, v] e, fun e => ⟨?_, ?_, ?_⟩⟩
  · have hg : !![v, s; -u, Q] * !![Q, -s; u, v] = (1 : Matrix (Fin 2) (Fin 2) R) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination huv
    rw [← matrixIdentity_16, hg, matrixEqOne_3]
  · rw [matrixIdentity_38]
    simp
  · rw [matrixIdentity_674]
    have h₀ : Q * !![v, s; -u, Q] 0 0 + -s * !![v, s; -u, Q] 1 0 = 1 := by
      simp
      linear_combination huv
    have h₁ : Q * !![v, s; -u, Q] 0 1 + -s * !![v, s; -u, Q] 1 1 = 0 := by
      simp
      ring
    rw [h₀, h₁]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
