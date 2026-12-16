module
public import P.BombieriLangHeights.ExplicitHeights.Regular
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.NotAlgebraicIndependent

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.PairLiftCondition
open AbcStatement MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm

theorem matrixDetNeZero_7 (P : Pair) {w : Fin P.n → P.K}
    (hw : IsTranscendenceBasis ℚ w) : P.matrixDet w ≠ 0 := by
  classical
  have hw0 : ∀ i, w i ≠ 0 := fun i => hw.1.ne_zero i
  set A : Matrix (Fin P.n) (Fin P.n) P.K := Matrix.of fun i j => P.aevalEqPolynomial j (w i) with hA
  have hsplit : (Matrix.of fun i j => P.aevalEqPolynomial j (w i) / w i) =
      Matrix.diagonal (fun i => (w i)⁻¹) * A := by
    ext i j
    simp [hA, Matrix.diagonal_mul, div_eq_inv_mul]
  have hsurj : Function.Surjective A.mulVec := by
    intro v
    obtain ⟨D, hD⟩ := Arithmetic.V.LastSumUnivCastSuccTheory.algebraMapIdentity_46 hw v
    refine ⟨P.aevalEqPolynomial.repr D, funext fun i => ?_⟩
    have h := congrArg (fun E : Derivation ℚ P.K P.K => E (w i)) (P.aevalEqPolynomial.sum_repr D)
    have key : ∀ (t : Finset (Fin P.n)) (f : Fin P.n → Derivation ℚ P.K P.K),
        (∑ j ∈ t, f j) (w i) = ∑ j ∈ t, f j (w i) := by
      intro t f
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => simp [Finset.sum_insert ha, ih]
    simp only [key, Derivation.smul_apply, smul_eq_mul] at h
    rw [← hD i, ← h]
    simp [Matrix.mulVec, dotProduct, hA, mul_comm]
  have hdetImpl : A.det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det A).1 (Matrix.mulVec_surjective_iff_isUnit.1 hsurj) |>.ne_zero
  unfold Pair.matrixDet
  rw [hsplit, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hw0 i)) hdetImpl

end Arithmetic.ExplicitHeights.PairLiftCondition
