import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.MordellLangCurves.FoundationsLemmas
import P.TranscendenceValuations.UltraproductPlaces.Trans
import P.TranscendenceValuations.MordellLangCurves.Cone
import P.TranscendenceValuations.MordellLangCurves.MvPolynomial2
import P.TranscendenceValuations.MordellLangCurves.AddSubmonoidSquarefreeCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ProjectiveDynamics.ArithmeticUnivCondition
open MvPolynomial NumberField Filter IntermediateField ValuationHeightToolkit FunctionFieldHeights
open EffectiveEliminationInputs.EffectiveForm (Bounded)
theorem aevalEqMul {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (x v : ι → F) (k : ι) (c : F) :
    ∑ l, v l * (aeval x (pderiv l (X k : MvPolynomial ι ℤ)) * c) = v k * c := by
  rw [Finset.sum_eq_single k (fun l _ h => by rw [pderiv_X_of_ne h.symm]; simp) (by simp), pderiv_X_self]; simp

section
open Module EffectiveEliminationInputs.EffectiveForm
end

variable {Ω : Type} [Field Ω]
theorem differentialEqAevalAeval {R τ : Type} [CommRing R] [Algebra R Ω] [Fintype τ] (D : Derivation R Ω Ω) (ξ : τ → Ω)
    (P : MvPolynomial τ ℤ) : D (aeval ξ P) = ∑ l, D (ξ l) * aeval ξ (pderiv l P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [algHom_C, eq_intCast (algebraMap ℤ Ω), Derivation.map_intCast]
    simp only [pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    have := aevalEqMul ξ (fun l => D (ξ l)) k (aeval ξ p)
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_comm (aeval ξ p), this, mul_left_comm (ξ k)]
    exact add_comm _ _

end ProjectiveDynamics.ArithmeticUnivCondition
