module
public import P.DiophantineApplications.SphereLatticePoints.LiftCondition
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.OrderLinearOrderCondition
open MvPolynomial Arithmetic.IntegerPointCounting.TopIntSmulSubData

namespace MvPolynomialRingKrullDimCondition

def mvPolynomialInProof_683 (m : ℕ) : MvPolynomial (Fin 3) ℚ := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - C (m : ℚ)

def dependentInProof_10 (c : Fin 3) : Fin 3 → Fin 3 := ![![2, 0, 1], ![0, 2, 1], ![0, 1, 2]] c

def dependent (c : Fin 3) (x₀ : Fin 3 → ℤ) : Fin 9 → MvPolynomial (Fin 3) ℚ :=
  let y : Fin 3 → MvPolynomial (Fin 3) ℚ := fun i => X (dependentInProof_10 c i)
  ![y 0 - C (x₀ 0 : ℚ), y 1 - C (x₀ 1 : ℚ), y 2 - C (x₀ 2 : ℚ), y 0 + 1, y 1 + 1, y 2 + 1,
    y 0 - C (x₀ 0 : ℚ) + 1, y 1 - C (x₀ 1 : ℚ) + 1, y 2 - C (x₀ 2 : ℚ) + 1]

theorem renameIdentity_15 (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) :
    rename finSumFinEquiv (aeval (Sum.elim (fun j => C (arithmeticInProof_106 m x₀ j)) X) (mvPolynomialInProof_239 c 0)) =
      (rename (Fin.castAdd 9) (mvPolynomialInProof_683 m) : MvPolynomial (Fin (2 + 10)) ℚ) := by
  fin_cases c <;> simp [mvPolynomialInProof_239, mvPolynomialInProof_208, mvPolynomialInProof_683, arithmeticInProof_106] <;> ring!

theorem renameEqNatAdd (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (j : Fin 9) :
    rename finSumFinEquiv (aeval (Sum.elim (fun j => C (arithmeticInProof_106 m x₀ j)) X) (mvPolynomialInProof_239 c j.succ)) =
      (X (Fin.natAdd 3 j) - rename (Fin.castAdd 9) (dependent c x₀ j) : MvPolynomial (Fin (2 + 10)) ℚ) := by
  fin_cases c <;> fin_cases j <;> simp [mvPolynomialInProof_239, mvPolynomialInProof_208, dependent, dependentInProof_10, arithmeticInProof_106] <;> ring!

theorem renameIdentity_25 (H : MvPolynomial (Fin 2) ℚ) :
    rename (fun a => finSumFinEquiv (Sum.inl a : Fin 2 ⊕ Fin 10)) H =
      (rename (Fin.castAdd 9) (rename (Fin.castAdd 1) H) : MvPolynomial (Fin (2 + 10)) ℚ) := by
  rw [rename_rename]
  congr 1

theorem idealEqGraphRelationIdeal (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (H : MvPolynomial (Fin 2) ℚ) :
    Ideal.span (idealMvPolynomial_14 (mvPolynomialInProof_239 c) (arithmeticInProof_106 m x₀) H) =
      graphRelationIdeal (Ideal.span {mvPolynomialInProof_683 m} ⊔ Ideal.span {rename (Fin.castAdd 1) H}) (dependent c x₀) := by
  unfold graphRelationIdeal
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro g (rfl | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, renameIdentity_25]
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    · induction i using Fin.cases with
      | zero =>
        rw [SetLike.mem_coe]
        dsimp only
        rw [renameIdentity_15]
        exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
      | succ j =>
        rw [SetLike.mem_coe]
        dsimp only
        rw [renameEqNatAdd]
        exact Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)
  · refine sup_le (Ideal.map_le_iff_le_comap.mpr (sup_le ?_ ?_)) (Ideal.span_le.mpr ?_)
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, ← renameIdentity_15 c m x₀]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, ← renameIdentity_25]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe]
      dsimp only
      rw [← renameEqNatAdd c m x₀ j]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j.succ, rfl⟩)

def mvPolynomialPolynomial_18 : MvPolynomial (Fin 3) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 2) ℚ) :=
  (renameEquiv ℚ (Equiv.swap 0 2)).trans (finSuccEquiv ℚ 2)

theorem polynomialIdentity_125 (q : ℚ) : mvPolynomialPolynomial_18 (C q) = Polynomial.C (C q) := by
  have h := mvPolynomialPolynomial_18.commutes q
  rwa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] at h

theorem finSuccEquivIdentity_8 (i : Fin 3) : mvPolynomialPolynomial_18 (X i) = finSuccEquiv ℚ 2 (X (Equiv.swap 0 2 i)) := by
  rw [mvPolynomialPolynomial_18, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]

theorem mvPolynomialEqPolynomial_32 (m : ℕ) : mvPolynomialPolynomial_18 (mvPolynomialInProof_683 m) =
    Polynomial.X ^ 2 + Polynomial.C (X 0 ^ 2 + X 1 ^ 2 - C (m : ℚ)) := by
  have h0 : mvPolynomialPolynomial_18 (X 0) = Polynomial.C (X 1) := by
    rw [finSuccEquivIdentity_8, Equiv.swap_apply_left, show (2 : Fin 3) = Fin.succ 1 from rfl, finSuccEquiv_X_succ]
  have h1 : mvPolynomialPolynomial_18 (X 1) = Polynomial.C (X 0) := by
    rw [finSuccEquivIdentity_8, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), show (1 : Fin 3) = Fin.succ 0 from rfl,
      finSuccEquiv_X_succ]
  have h2 : mvPolynomialPolynomial_18 (X 2) = Polynomial.X := by
    rw [finSuccEquivIdentity_8, Equiv.swap_apply_right, finSuccEquiv_X_zero]
  rw [mvPolynomialInProof_683, map_sub, map_add, map_add, map_pow, map_pow, map_pow, h0, h1, h2, polynomialIdentity_125]
  simp only [map_sub, map_add, map_pow]
  ring

theorem renameEqPolynomial (H : MvPolynomial (Fin 2) ℚ) :
    mvPolynomialPolynomial_18 (rename (Fin.castAdd 1) H) = Polynomial.C (rename (Equiv.swap 0 1) H) := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, rename_C, polynomialIdentity_125]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, Polynomial.C_add]
  | mul_X p i hp =>
    rw [map_mul, rename_X, map_mul, hp, map_mul, rename_X, Polynomial.C_mul, finSuccEquivIdentity_8]
    congr 1
    match i with
    | 0 =>
      rw [show Equiv.swap (0 : Fin 3) 2 (Fin.castAdd 1 0) = Fin.succ 1 by decide, finSuccEquiv_X_succ,
        Equiv.swap_apply_left]
    | 1 =>
      rw [show Equiv.swap (0 : Fin 3) 2 (Fin.castAdd 1 1) = Fin.succ 0 by decide, finSuccEquiv_X_succ,
        Equiv.swap_apply_right]

theorem renameNotMemIdeal (m : ℕ) (H : MvPolynomial (Fin 2) ℚ) (hH : H ≠ 0) :
    rename (Fin.castAdd 1) H ∉ Ideal.span {mvPolynomialInProof_683 m} := by
  rw [Ideal.mem_span_singleton]
  intro hdvd
  have h := map_dvd mvPolynomialPolynomial_18 hdvd
  rw [mvPolynomialEqPolynomial_32, renameEqPolynomial] at h
  have hNeInProof : Polynomial.C (rename (Equiv.swap (0 : Fin 2) 1) H) ≠ 0 := by
    rw [Ne, Polynomial.C_eq_zero, map_eq_zero_iff _ (rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective)]
    exact hH
  have hdegImpl := Polynomial.natDegree_le_of_dvd h hNeInProof
  rw [Polynomial.natDegree_X_pow_add_C, Polynomial.natDegree_C] at hdegImpl
  omega

theorem irreducibleMvPolynomial_3 (m : ℕ) : Irreducible (mvPolynomialInProof_683 m) := by
  refine (MulEquiv.irreducible_iff mvPolynomialPolynomial_18).mp ?_
  rw [mvPolynomialEqPolynomial_32]
  have hmonic := Polynomial.monic_X_pow_add_C (X 0 ^ 2 + X 1 ^ 2 - C (m : ℚ) : MvPolynomial (Fin 2) ℚ) two_ne_zero
  rw [hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [Polynomial.natDegree_X_pow_add_C])
    (by rw [Polynomial.natDegree_X_pow_add_C]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  rw [Polynomial.mem_roots hmonic.ne_zero, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hr
  have h := congrArg (MvPolynomial.eval ![(m : ℚ) + 1, 0]) hr
  simp only [map_add, map_sub, map_pow, eval_X, eval_C, map_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  nlinarith [sq_nonneg (MvPolynomial.eval ![(m : ℚ) + 1, 0] r), (Nat.cast_nonneg m : (0 : ℚ) ≤ m)]

end MvPolynomialRingKrullDimCondition

open MvPolynomialRingKrullDimCondition in
theorem hprimeIdealIdentity (drop : IdealMvPolynomialCondition_41) (idealIdentity_8 : MvPolynomialIrreducibleCondition_4) (graph : IdealMvPolynomialCondition_47) : MvPolynomialRingKrullDimCondition := by
  intro c m x₀ H hH
  obtain ⟨hprime, hdim⟩ := idealIdentity_8 3 (mvPolynomialInProof_683 m) (irreducibleMvPolynomial_3 m)
  have hCutEqMin := drop 3 _ _ hprime (by rw [hdim]; norm_num) (renameNotMemIdeal m H hH)
  rw [idealEqGraphRelationIdeal]
  exact (graph 3 9 _ (dependent c x₀)).2.trans_le hCutEqMin

end Arithmetic.IntegerPointCounting.OrderLinearOrderCondition
