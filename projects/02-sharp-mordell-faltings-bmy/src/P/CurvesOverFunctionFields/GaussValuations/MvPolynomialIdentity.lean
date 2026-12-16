import P.CurvesOverFunctionFields.GaussValuations.FoundationsLemmas

noncomputable section

namespace Arithmetic.Parshin.Val.TraceEqNegCharpolyNextCoeffProdTheory

open Module FunctionFieldCurves IntermediateField Polynomial
open scoped Classical

theorem mvPolynomialIdentity_3 {k L : Type} [Field k] [Field L] [Algebra k L] [IrreducibleSubmoduleCondition k L] (hC : CardInjectiveSupportMonomialPrimes)
    (P : PlaceImpl k L) {t : L} {c : k} (ht : P.oneLeFinrank 1 (t - algebraMap k L c)) (p : k[X]) :
    P.val (aeval t p) = p.eval c := by
  have ht0Impl : P.oneLeFinrank 0 t := by
    have h2 : t = (t - algebraMap k L c) + algebraMap k L c := by ring
    rw [h2]
    exact hC.addValuationWithTop k L P 0 _ _ (P.leTransInProof (by norm_num) ht) (P.algebraMapInProof_4 hC.ratFunc c)
  have hq : ∀ q : k[X], P.oneLeFinrank 0 (aeval t q) := by
    intro q
    induction q using Polynomial.induction_on with
    | C a => simpa using P.algebraMapInProof_4 hC.ratFunc a
    | add p q hp hq => simpa using hC.addValuationWithTop k L P 0 _ _ hp hq
    | monomial n a h =>
      have := P.algebraMapInProof_3 hC.unfoldVAdd h ht0Impl
      simpa [pow_succ, mul_assoc] using this
  apply P.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2
  have hp : p = C (p.eval c) + (X - C c) * (p /ₘ (X - C c)) := by
    conv_lhs => rw [← modByMonic_add_div p (X - C c), modByMonic_X_sub_C_eq_C_eval]
  have he : aeval t p - algebraMap k L (p.eval c) =
      (t - algebraMap k L c) * aeval t (p /ₘ (X - C c)) := by
    conv_lhs => rw [hp]
    simp
  rw [he]
  simpa using P.algebraMapInProof_3 hC.unfoldVAdd ht (hq _)

end Arithmetic.Parshin.Val.TraceEqNegCharpolyNextCoeffProdTheory
