import P.AbcRelativeForms.TowerExponentBounds.ArithmeticRelativeFormCondition
import P.AbcRelativeForms.TaylorHenselLifting.ApplyIntCastLeOneMapNeg
import P.AbcRelativeForms.TaylorHenselLifting.InlInrLtTrans
import P.AbcRelativeForms.TaylorHenselLifting.RangeHGdef2
import P.AbcRelativeForms.TaylorHenselLifting.InlInrOnePos
import P.AbcRelativeForms.TaylorHenselLifting.PowerSeriesCoeff
import P.AbcRelativeForms.TaylorHenselLifting.HunitOrder
import P.AbcRelativeForms.TaylorHenselLifting.SubNeZeroPos
import P.AbcRelativeForms.TaylorHenselLifting.HasseDerivEval

namespace Arithmetic.RelativeForm
open Polynomial Arithmetic.One Arithmetic.Variants.Toolkit.SymbolBound

private theorem hcongStep (hU : PowerSeriesMonicCondition) (hT : PowerSeriesEvalCondition) (hN : AbsoluteValueEvalCondition) (hP : ArithmeticVariantsCondition_5)
    (hC : AbsoluteValuePrimeCondition) (h₂ : AbsoluteValuePrimeCondition_3) (h₃ : CharZeroAbsoluteValueCondition_5) (hS : ArithmeticRelativeFormCondition_14) : ArithmeticRelativeFormCondition_13 := by
  intro subfieldInvFun hSp hB L _ _ _ w d n q N ρ g x hn hg hdegImpl hx hx0 hsym hq hDLtQ hna hwq hN1 hρ hcong
  have step := hS hC hB hU hT hN (hP hSp subfieldInvFun hU) h₂ h₃
  have base : PowerSeriesMonicCondition_2 w q N ρ 0 := by
    intro g hg hd _ _ x hx _
    rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
    exact absurd hx one_ne_zero
  have all : ∀ m ≤ d, PowerSeriesMonicCondition_2 w q N ρ m := by
    intro m
    induction m with
    | zero => intro _; exact base
    | succ m ih => intro hm; exact step L w q m N ρ hq (by omega) hna hwq hN1 hρ (ih (by omega))
  exact all n hn g hg hdegImpl (fun s hs => hsym s hs) (fun s hs h => hcong s hs h) x hx hx0

theorem hcongStepHunitOrder : ArithmeticRelativeFormCondition_13 :=
  hcongStep hunitOrder powerSeriesCoeff_2 subNeZeroPos hasseDerivEval applyIntCastLeOneMapNeg inlInrLtTrans rangeHGdef_2 inlInrOnePos

end Arithmetic.RelativeForm
