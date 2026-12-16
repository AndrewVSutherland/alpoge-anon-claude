import P.TranscendenceValuations.MordellLangCurves.Curves
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MaxSynthPendingDepthCharZeroTheory

def MatrixCondition_61 (k : Type) [Field k] : Prop := ∀ (ι : Type) [Fintype ι] (f : ι → Polynomial k) (x : ι → k)
  (W : Set (MvPolynomial ι k)),
  FunctionFieldHeights.IsHomogeneousCondition_5 {n | ∀ A ∈ W, MvPolynomial.eval (fun i => (fun a => (f i).eval a)^[n] (x i)) A = 0}

def ArithmeticCondition : Prop := ∀ (k : Type) [Field k] [CharZero k], MatrixCondition_61 k

end MaxSynthPendingDepthCharZeroTheory
