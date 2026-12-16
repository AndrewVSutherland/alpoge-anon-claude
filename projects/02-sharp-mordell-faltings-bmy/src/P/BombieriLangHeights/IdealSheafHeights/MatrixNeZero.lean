module
public import P.BombieriLangHeights.IdealSheafHeights.DEqZero
public import P.BombieriLangHeights.IdealSheafHeights.MatrixNeZero2

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.PairRegularCondition
open AbcStatement

private theorem sumIdentity_9 {K ι : Type} [Field K] [CharZero K] (s : Finset ι) (c : ι → K)
    (d : ι → Derivation ℚ K K) (y : K) : (∑ a ∈ s, c a • d a) y = ∑ a ∈ s, c a * d a y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, Derivation.smul_apply, ih,
      smul_eq_mul]

theorem matrixNeZero_22 (P : Pair) (b : Fin (P.M + 1)) :
    ∃ σ : Fin P.n → Fin (P.M + 1), (Matrix.of fun i j => P.aevalEqPolynomial j (P.x (σ i) / P.x b)).det ≠ 0 := by
  refine matrixNeZero_34 (fun l j => P.aevalEqPolynomial j (P.x l / P.x b)) fun c hc => ?_
  have hE : ∑ j, c j • P.aevalEqPolynomial j = 0 := by
    refine dEqZero_16 P b _ fun l => ?_
    rw [sumIdentity_9 (K := P.K)]
    simpa only [mul_comm (c _)] using hc l
  funext j
  exact Fintype.linearIndependent_iff.mp P.aevalEqPolynomial.linearIndependent c hE j

end Arithmetic.ExplicitHeights.PairRegularCondition
