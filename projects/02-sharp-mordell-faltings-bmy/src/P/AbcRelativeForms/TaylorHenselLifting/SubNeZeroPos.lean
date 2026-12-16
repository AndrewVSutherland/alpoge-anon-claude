module
public import P.AbcRelativeForms.TaylorHenselLifting.ArithmeticVariantsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.SymbolBound
namespace AbsoluteValueEvalCondition
open Polynomial

variable {L : Type} [Field L]

theorem addEqTaylor (g : L[X]) (a t : L) :
    g.comp (C a + C t * X) = (taylor a g).comp (C t * X) := by
  rw [taylor_apply, comp_assoc]
  congr 1
  simp only [add_comp, X_comp, C_comp]
  ring

theorem coeffEqHasseDeriv_2 (g : L[X]) (a t : L) (k : ℕ) :
    (g.comp (C a + C t * X)).coeff k = (hasseDeriv k g).eval a * t ^ k := by
  rw [addEqTaylor, comp_C_mul_X_coeff, taylor_coeff]

theorem derivativeIdentity_7 (g : L[X]) (a t b : L) :
    (derivative (g.comp (C a + C t * X))).eval b = t * (derivative g).eval (a + t * b) := by
  simp [derivative_comp, eval_comp]

theorem evalIdentity_136 (g : L[X]) (x a : L) :
    (g.comp (C a + C (x - a) * X)).eval 1 = g.eval x := by
  simp [eval_comp]

end AbsoluteValueEvalCondition

open Polynomial AbsoluteValueEvalCondition in
theorem subNeZeroPos : AbsoluteValueEvalCondition := by
  intro L _ w g x a hx hax valuationAlgebraMap_5
  have ht : x - a ≠ 0 := sub_ne_zero.mpr hax.symm
  have hwt : 0 < w (x - a) := w.pos ht
  refine ⟨by rw [evalIdentity_136, hx], ?_, ?_, ?_, coeffEqHasseDeriv_2 g a (x - a)⟩
  · rw [derivativeIdentity_7]
    congr 2
    ring
  · intro h
    have := valuationAlgebraMap_5 x h
    rw [sub_self, map_zero] at this
    exact absurd this (not_le.mpr hwt)
  · intro b hb
    rw [derivativeIdentity_7] at hb
    have hcrit : (derivative g).eval (a + (x - a) * b) = 0 := (mul_eq_zero.mp hb).resolve_left ht
    have h := valuationAlgebraMap_5 _ hcrit
    have hx' : x - (a + (x - a) * b) = (x - a) * (1 - b) := by ring
    rw [hx', map_mul, w.map_sub 1 b] at h
    exact (le_mul_iff_one_le_right hwt).mp (by simpa using h)

end Arithmetic.Variants.Toolkit.SymbolBound
