module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.SuperellipticCurves.Frame.LocalImpl
open Polynomial Arithmetic.SuperellipticCurves.Frame

variable {F : Type} [Field F]

def resultantEvalTaylor (f : F[X]) (t : F) : F := resultant (evalTaylor_2 f t) (derivative (evalTaylor_2 f t))

def natDegreeInProof_14 (w : AbsoluteValue F ℝ) (g : F[X]) : ℝ := ⨆ i, w (natDegreeInProof_3 g i)

def arithmeticFrame_2 (N M : ℕ) : ℝ := 1 / ((N : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) - 2))

def logNatDegree_2 (N : ℕ) (w : AbsoluteValue F ℝ) (f : F[X]) (t y : F) (i : ℕ) : ℝ :=
  Real.log (w (natDegreeDerivative N f t y i)) - arithmeticFrame_2 N f.natDegree * Real.log (w (resultantEvalTaylor f t)) -
    valuationIdentity_5 N f.natDegree / (f.natDegree.factorial : ℝ) * Real.log (natDegreeInProof_14 w (evalTaylor_2 f t))

def SpaceDetIdentityCondition (N : ℕ) (w : AbsoluteValue F ℝ) (f : F[X]) : Prop :=
  (∀ i, w (f.coeff i) ≤ 1) ∧ w (resultant f (derivative f)) = 1 ∧ w ((N * f.natDegree.factorial : ℕ) : F) = 1

end Arithmetic.SuperellipticCurves.Frame.LocalImpl
