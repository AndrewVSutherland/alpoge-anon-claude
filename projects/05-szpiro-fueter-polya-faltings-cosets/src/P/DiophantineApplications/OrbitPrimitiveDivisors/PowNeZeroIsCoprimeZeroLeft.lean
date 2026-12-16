module

public import P.DiophantineApplications.OrbitPrimitiveDivisors.FinrankConditionCondition
public import P.DiophantineApplications.OrbitPrimitiveDivisors.MvPolynomialSucc

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open MvPolynomial FormMvPolynomialHomogeneousFormData IsHomogeneousSquarefreeCondition

theorem powNeZeroIsCoprimeZeroLeft : MvPolynomialCondition_26 := by
  intro F _ d f β i hd h
  have hpos : d ^ i ≠ 0 := pow_ne_zero _ (by omega)
  have hc := isCoprimeMvPolynomial f β i
  rw [h, isCoprime_zero_left] at hc
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp hc
  have hA : pNeTotalDegree (f.mvPolynomialInProof_90 i 0) = Polynomial.C β * pNeTotalDegree (f.mvPolynomialInProof_90 i 1) := by
    rw [← sub_eq_zero, ← h]
    simp [pNeTotalDegree, mvPolynomialInProof_110, Polynomial.C_eq_algebraMap]
  have h1 : eval ![1, 0] (f.mvPolynomialInProof_90 i 1) = 0 := by
    rw [← coeffEqEval_2 (mvPolynomialIsHomogeneous_8 f i 1), ← hr,
      Polynomial.coeff_C_of_ne_zero hpos]
  have h0 : eval ![1, 0] (f.mvPolynomialInProof_90 i 0) = 0 := by
    rw [← coeffEqEval_2 (mvPolynomialIsHomogeneous_8 f i 0), hA, ← hr,
      ← Polynomial.C_mul, Polynomial.coeff_C_of_ne_zero hpos]
  have hx : (![1, 0] : Fin 2 → F) ≠ 0 := fun h => by simpa using congrFun h 0
  apply f.powNeZero_12 hx i
  rw [mvPolynomialSucc_2]
  funext e
  fin_cases e <;> simp [h0, h1]

end Corollaries.EffectiveNumberFieldBounds
