import P.PureShimuraBounds.ZariskiClosureBounds.Vright
import P.PureShimuraBounds.SpreadingOutSubrings.PriorityUp

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.E
open Matrix PureShimuraBounds PureShimuraBounds.K PureShimuraBounds.AckLeAckLtAckRightTheory PureShimuraBounds.K.P Submodule

variable {s : Sc} {i j k R : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ] {q : ℚ}
theorem existsNeZeroInjective {A : Matrix σ τ ℚ} (h : ∀ x y, IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 j) (A x y)) : CsImpl ℚ s A j := ⟨fun y => h y.1 y.2.1⟩
theorem coeffGt (s : Sc) (n : ℕ) {j : ℕ} [h : MvPolynomialCarrier_3 ℚ s (fun _ : Unit => q) j] (l : j ≤ n := by first | decide | omega) : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 n) q :=
  (integralBound s n (h := h) l : MvPolynomialMatrixCondition ℚ _ q) ()
instance instInvMatrix [DecidableEq σ] [mulIdentity s (Fintype.card σ) k] {A : Matrix σ σ ℚ} [h : CsImpl ℚ s A i] : CsImpl ℚ s A⁻¹ (max k i + 7) := existsNeZeroInjective fun x y => by
  have : CsImpl ℚ s (A.updateRow y (Pi.single x 1)) (i + 1) := existsNeZeroInjective fun a b => by
    rw [updateRow_apply]
    split_ifs <;> exact coeffGt s _
  have : CsImpl ℚ s A.det (max k i + 3) := ⟨integralBound s _⟩
  rw [inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', adjugate_apply, smul_eq_mul]
  exact coeffGt s _
theorem pNeNatDegree_3 (h : q.num.natAbs ≤ R) (h' : q.den ≤ R) : IsAlgebraicSubringCondition R q := by
  refine ⟨Polynomial.C (q.den : ℤ) * Polynomial.X - Polynomial.C q.num, fun e => ?_, ?_, fun i => ?_, by simp⟩
  · simpa [-map_natCast, -eq_intCast] using congrArg (Polynomial.coeff · 1) e
  · rw [Polynomial.natDegree_sub_C]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (q.pos.trans_le h'))
  · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    split_ifs <;> rw [abs_le] <;> omega
variable (denIsIntegral : IsIntegralFactorialCondition)
include denIsIntegral
theorem denLeNum (h : IsAlgebraicSubringCondition R q) : q.den ≤ R ∧ |q.num| ≤ R := (denIsIntegral R q (algebraMapIff_2 (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl
theorem rBound_16 {z : ℤ} (h : IsAlgebraicSubringCondition R (z : ℚ)) : |z| ≤ R := (denLeNum denIsIntegral h).2
theorem den (h : IsAlgebraicSubringCondition R q) : ∃ z : ℤ, (z : ℚ) = R.factorial * q := by
  obtain ⟨c, e⟩ := Nat.dvd_factorial q.pos (denLeNum denIsIntegral h).1
  exact ⟨c * q.num, by rw [e]; push_cast; linear_combination -(c : ℚ) * q.den_mul_eq_num⟩
omit denIsIntegral
theorem addIdentity_4 (a b R : ℕ) : A a (A b R) = A (a + b) R := (Function.iterate_add_apply _ _ _ _).symm
theorem elimBound (w : ContainsSpecialLinearElimCard_4) (rtImpl : SubringContainsSpecialLinear_6) (B : ContainsSpecialLinearImpl R) {β : Type} [LstSubgroupCondition ℝ β] [mulIdentity (sAImpl B) (contDiffAtEqFderiv ℝ β) i] {S : β → Prop} (h : logDet intermediateFieldInProof_9 (sAImpl B) (fun _ => S) i) {x : β} (m : S x)
    (c : {x | S x}.Countable) : CsImpl ℝ (sAImpl B) x (i + 5) := by
  have := (w Unit β _ ((sAImpl B).factorialBoundIdentity (i + 2)) (subgroupEquivEval _ _ _) (subgroupEquivEval _ _ _) (fun _ p => S p.2) (h.comp (Unit × β) Prod.snd _).up.h () () x m).2 c
  rw [show A 2 ((sAImpl B).mvPolynomialInProof_3 (i + 2)) = (sAImpl B).mvPolynomialInProof_3 (i + 4) from (addIdentity_4 2 (i + 2) R).trans (congrArg (A · R) (by omega))] at this
  exact ⟨((sAImpl B).succImpl (i + 4)).symm ▸ rtImpl.2.1 Unit β _ ((sAImpl B).factorialBoundIdentity (i + 4)) (subgroupEquivEval _ _ _) (subgroupEquivEval _ _ _) () x (·.elim) this.1⟩
end MixedShimuraBounds.E
