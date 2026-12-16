module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.BasisDerivation

@[expose] public section

namespace Arithmetic.V.LastSumUnivCastSuccTheory

open MvPolynomial AbcStatement

variable (k : ℕ)

noncomputable def mvPolynomialInProof_499 : Fin (k + 2) → MvPolynomial (Fin k) ℚ :=
  Fin.cons (α := fun _ => MvPolynomial (Fin k) ℚ) 1
    (Fin.snoc (α := fun _ => MvPolynomial (Fin k) ℚ) X (-(1 + ∑ i, X i)))

@[simp] theorem mvPolynomialEqOne_13 : mvPolynomialInProof_499 k 0 = 1 := by
  simp [mvPolynomialInProof_499]

@[simp] theorem mvPolynomialIdentity_155 (i : Fin k) : mvPolynomialInProof_499 k i.castSucc.succ = X i := by
  simp [mvPolynomialInProof_499]

@[simp] theorem mvPolynomialEqSum_13 : mvPolynomialInProof_499 k (Fin.last (k + 1)) = -(1 + ∑ i, X i) := by
  rw [← Fin.succ_last]
  simp [mvPolynomialInProof_499]

theorem mvPolynomialEqZero_65 : ∑ i, mvPolynomialInProof_499 k i = 0 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.succ_last, mvPolynomialEqOne_13, mvPolynomialIdentity_155, mvPolynomialEqSum_13]
  ring

theorem mvPolynomialNeZero_43 (i : Fin (k + 2)) : mvPolynomialInProof_499 k i ≠ 0 := by
  induction i using Fin.cases with
  | zero => simp
  | succ j =>
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, mvPolynomialEqSum_13]
      intro h
      have := congrArg (eval (0 : Fin k → ℚ)) h
      simp at this
    | cast i => rw [mvPolynomialIdentity_155]; exact X_ne_zero i

noncomputable def algebraMapMvPolynomial_2 (i : Fin (k + 2)) : FractionRingMvPolynomialCarrier_3 k :=
  algebraMap (MvPolynomial (Fin k) ℚ) (FractionRingMvPolynomialCarrier_3 k) (mvPolynomialInProof_499 k i)

theorem valueNeZero_112 (i : Fin (k + 2)) : algebraMapMvPolynomial_2 k i ≠ 0 := by
  rw [algebraMapMvPolynomial_2, Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact mvPolynomialNeZero_43 k i

theorem sumEqZero_7 : ∑ i, algebraMapMvPolynomial_2 k i = 0 := by
  simp only [algebraMapMvPolynomial_2, ← map_sum, mvPolynomialEqZero_65, map_zero]

theorem algebraMapMemIntermediateField_4 (p : MvPolynomial (Fin k) ℚ) :
    algebraMap (MvPolynomial (Fin k) ℚ) (FractionRingMvPolynomialCarrier_3 k) p ∈
      IntermediateField.adjoin ℚ (Set.range (algebraMapMvPolynomial_2 k)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i.castSucc.succ, ?_⟩)
    simp [algebraMapMvPolynomial_2]

theorem intermediateFieldEqTop_36 : IntermediateField.adjoin ℚ (Set.range (algebraMapMvPolynomial_2 k)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin k) ℚ) z
  exact div_mem (algebraMapMemIntermediateField_4 k p) (algebraMapMemIntermediateField_4 k q)

noncomputable def mvPolynomialInProof_399 : MvPolynomial (Fin (k + 2)) ℤ := ∏ i, X i

theorem mvPolynomialIsHomogeneous_54 : (mvPolynomialInProof_399 k).IsHomogeneous (k + 2) := by
  have := IsHomogeneous.prod (Finset.univ : Finset (Fin (k + 2))) (fun i => (X i : MvPolynomial (Fin (k + 2)) ℤ))
    (fun _ => 1) (fun i _ => isHomogeneous_X ℤ i)
  simpa [mvPolynomialInProof_399] using this

noncomputable def pairInProof_5 : Pair where
  K := FractionRingMvPolynomialCarrier_3 k
  M := k + 1
  x := algebraMapMvPolynomial_2 k
  x_zero := by simp [algebraMapMvPolynomial_2]
  x_ne := valueNeZero_112 k
  hIntermediateFieldEqTop := intermediateFieldEqTop_36 k
  n := k
  aevalEqPolynomial := basisDerivation_5 k
  r := 1
  g := fun _ => mvPolynomialInProof_399 k
  deg := fun _ => k + 2
  homogeneous := fun _ => mvPolynomialIsHomogeneous_54 k
  proper := ⟨0, by
    simp only [mvPolynomialInProof_399, map_prod, aeval_X]
    exact Finset.prod_ne_zero_iff.2 fun i _ => valueNeZero_112 k i⟩

end Arithmetic.V.LastSumUnivCastSuccTheory
