import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



namespace hsurjSurjective

open MvPolynomial

variable {A : Type} [CommRing A] {n : ℕ}

def rNeAlgebraMap (f : Fin n → MvPolynomial (Fin (n + 1)) A) (j : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) A :=
  (-1) ^ (j : ℕ) * ((Matrix.of fun i k => pderiv k (Fin.cons (α := fun _ => _) 0 f i)).submatrix
    Fin.succ j.succAbove).det

def aevalEqPolynomial (f : Fin n → MvPolynomial (Fin (n + 1)) A) :
    Derivation A (MvPolynomial (Fin (n + 1)) A) (MvPolynomial (Fin (n + 1)) A) :=
  ∑ j, rNeAlgebraMap f j • pderiv j

theorem mulIdentity_82 {ι : Type} (s : Finset ι)
    (D : ι → Derivation A (MvPolynomial (Fin (n + 1)) A) (MvPolynomial (Fin (n + 1)) A))
    (p : MvPolynomial (Fin (n + 1)) A) : (∑ i ∈ s, D i) p = ∑ i ∈ s, D i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem shiftCoeff (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) :
    aevalEqPolynomial f p = jacobianWith f p := by
  rw [jacobianWith, Matrix.det_succ_row_zero]
  simp only [aevalEqPolynomial, mulIdentity_82, Derivation.smul_apply, smul_eq_mul,
    rNeAlgebraMap, Matrix.of_apply, Fin.cons_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (Matrix.of fun i k => pderiv k (Fin.cons (α := fun _ => _) 0 f i)).submatrix
      Fin.succ j.succAbove =
      (Matrix.of fun i k => pderiv k (Fin.cons (α := fun _ => _) p f i)).submatrix
      Fin.succ j.succAbove := by
    ext i k
    simp [Fin.cons_succ]
  rw [this]
  ring

end hsurjSurjective

theorem hsurjSurjective : TangentConditionComplexCarrier := by
  intro _ A B _ _ _ n P
  classical
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := A) P.val) :=
    fun b => ⟨P.σ b, P.aeval_val_σ b⟩
  have hK : ∀ y ∈ Ideal.span (Set.range P.relation), MvPolynomial.aeval P.val y = 0 := by
    intro y hy
    rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val] at hy
    exact hy
  have hspanImpl : ∀ x ∈ Ideal.span (Set.range P.relation),
      MvPolynomial.aeval P.val (hsurjSurjective.aevalEqPolynomial P.relation x) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [hsurjSurjective.shiftCoeff, jacobianWith,
        Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm]
      · simp
      · ext k
        simp
    | zero => simp
    | add y z _ _ ihy ihz => rw [map_add, map_add, ihy, ihz, add_zero]
    | smul a y hy ihy =>
      rw [smul_eq_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        ihy, hK y hy]
      simp
  have hkerImpl : ∀ x, MvPolynomial.aeval P.val x = 0 →
      MvPolynomial.aeval P.val (hsurjSurjective.aevalEqPolynomial P.relation x) = 0 := by
    intro x hx
    refine hspanImpl x ?_
    rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val]
    exact hx
  exact ⟨Derivation.liftOfSurjective hsurj hkerImpl, fun p => by
    rw [Derivation.liftOfSurjective_apply, hsurjSurjective.shiftCoeff]⟩

end Arithmetic.SmoothCurve.NodalFamilyLemmas
