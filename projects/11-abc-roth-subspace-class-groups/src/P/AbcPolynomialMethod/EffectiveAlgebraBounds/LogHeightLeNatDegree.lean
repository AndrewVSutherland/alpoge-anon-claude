import P.AbcPolynomialMethod.EffectiveAlgebraBounds.HeightBound
import Mathlib.NumberTheory.Height.NumberField

section

namespace ExplicitBounds.NumberFieldAbc.NumberFieldMvPolynomialCondition_42.ExplicitInequalitiesImpl

open NumberField Height Module

namespace LangCondition

theorem logHeightLeNatDegree {F : Type} [Field F] [NumberField F] (p : Polynomial F) (hp : p ≠ 0) :
    logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) ≤
      ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff) := by
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hsmulImpl : logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) =
      logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e / p.leadingCoeff) := by
    rw [← logHeight_smul_eq_logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) (inv_ne_zero hl)]
    congr 1
    funext e
    simp [div_eq_inv_mul]
  rw [hsmulImpl, ← logHeight_comp_equiv Fin.revPerm]
  have honeImpl : ((fun e : Fin (p.natDegree + 1) => p.coeff e / p.leadingCoeff) ∘ Fin.revPerm)
      0 = 1 := by
    simp [Polynomial.coeff_natDegree, hl]
  refine (AdmissibleAbsValuesLogHeightTheory.HyperbolicUniformPointsCondition.heightBound_6 F _ honeImpl).trans (le_of_eq ?_)
  exact Equiv.sum_comp Fin.revPerm (fun e : Fin (p.natDegree + 1) =>
      logHeight₁ (p.coeff e / p.leadingCoeff))

end LangCondition

end ExplicitBounds.NumberFieldAbc.NumberFieldMvPolynomialCondition_42.ExplicitInequalitiesImpl
