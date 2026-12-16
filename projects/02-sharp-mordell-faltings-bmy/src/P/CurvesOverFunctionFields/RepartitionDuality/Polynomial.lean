import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.CoprimePoleTheory

open Arithmetic.FunctionFieldCurves

theorem mvPolynomialAeval_30 {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
    (hL : CardInjectiveSupportMonomialPrimes) (Q : PlaceImpl k F) (v : Fin 2 → F) (p : Fin 2 → k) {m : ℤ}
    (hreg : ∀ i, Q.oneLeFinrank 0 (v i)) (hvImpl : ∀ i, Q.oneLeFinrank m (v i - algebraMap k F (p i)))
    (g : MvPolynomial (Fin 2) k) :
    Q.oneLeFinrank m (MvPolynomial.aeval v g - algebraMap k F (MvPolynomial.eval p g)) := by
  induction g using MvPolynomial.induction_on with
  | C c => exact Or.inl (by simp)
  | add g h hg hh =>
    have e : MvPolynomial.aeval v (g + h) - algebraMap k F (MvPolynomial.eval p (g + h)) =
        (MvPolynomial.aeval v g - algebraMap k F (MvPolynomial.eval p g)) +
          (MvPolynomial.aeval v h - algebraMap k F (MvPolynomial.eval p h)) := by
      simp only [map_add]; ring
    rw [e]
    exact hL.addValuationWithTop k F Q m _ _ hg hh
  | mul_X g i hg =>
    have e : MvPolynomial.aeval v (g * MvPolynomial.X i) -
        algebraMap k F (MvPolynomial.eval p (g * MvPolynomial.X i)) =
        (MvPolynomial.aeval v g - algebraMap k F (MvPolynomial.eval p g)) * v i +
          algebraMap k F (MvPolynomial.eval p g) * (v i - algebraMap k F (p i)) := by
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]; ring
    rw [e]
    refine hL.addValuationWithTop k F Q m _ _ ?_ ?_
    · simpa using Q.algebraMapInProof_3 hL.unfoldVAdd hg (hreg i)
    · simpa using Q.algebraMapInProof_3 hL.unfoldVAdd (Q.algebraMapInProof_4 hL.ratFunc _) (hvImpl i)

theorem mvPolynomialAeval_22 {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
    (hL : CardInjectiveSupportMonomialPrimes) (Q : PlaceImpl k F) (v : Fin 2 → F) (hreg : ∀ i, Q.oneLeFinrank 0 (v i))
    (g : MvPolynomial (Fin 2) k) : Q.oneLeFinrank 0 (MvPolynomial.aeval v g) := by
  have h := mvPolynomialAeval_30 hL Q v (fun _ => 0) hreg (fun i => by simpa using hreg i) g
  have e : MvPolynomial.aeval v g = (MvPolynomial.aeval v g -
      algebraMap k F (MvPolynomial.eval (fun _ => 0) g)) +
      algebraMap k F (MvPolynomial.eval (fun _ => 0) g) := by ring
  rw [e]
  exact hL.addValuationWithTop k F Q 0 _ _ h (Q.algebraMapInProof_4 hL.ratFunc _)

noncomputable def polynomialInProof_37 {k : Type} [Field k] (l : Fin 2) (g : MvPolynomial (Fin 2) k) :
    Polynomial (Polynomial k) :=
  MvPolynomial.aeval (fun i => if i = l then Polynomial.X else Polynomial.C Polynomial.X) g

end Arithmetic.FunctionFieldCurves.FieldOfModuli.CoprimePoleTheory
