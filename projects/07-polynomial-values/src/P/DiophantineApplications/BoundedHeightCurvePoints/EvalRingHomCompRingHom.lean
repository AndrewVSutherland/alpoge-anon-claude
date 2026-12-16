module
public import P.DiophantineApplications.BoundedHeightCurvePoints.ShiftConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
open Polynomial

private theorem evalIdentity_342 (G : ℚ[X][X]) (c : ℚ[X]) (x : ℚ) :
    (G.eval c).eval x = G.eval₂ (evalRingHom x) (c.eval x) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [eval₂_add, hp, hq]
  | monomial n r => simp [eval₂_monomial]

theorem evalRingHomCompRingHom : ShiftEvalEvalCondition := by
  intro G a b x y
  have hφ : (evalRingHom x).comp (compRingHom (X + C a)) = evalRingHom (x + a) := by
    ext q <;> simp
  simp only [shift, evalEval, eval_comp, eval_add, eval_X, eval_C]
  rw [← C_add, evalIdentity_342, evalIdentity_342, eval_C, eval₂_map, hφ, eval_C]

end Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
