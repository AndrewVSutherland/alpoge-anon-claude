import P.AbcPolynomialMethod.AbcNullCertificates.MvPolynomialMvPolynomialCondition

noncomputable section
namespace Arithmetic.A
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard

theorem univIdentity_48 {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (f : ι → M) (g : ι → ℕ) :
    ∏ i, (∏ j ∈ Finset.univ.erase i, f j) ^ g i =
      ∏ j, f j ^ (∑ i ∈ Finset.univ.erase j, g i) := by
  simp_rw [← Finset.prod_pow]
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  have e : ∀ a : ι, Finset.univ.erase a = Finset.univ.filter (fun b => b ≠ a) := fun a => by
    ext b; simp
  simp_rw [e, Finset.prod_filter]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

theorem univFilter_28 : MvPolynomialMvPolynomialCondition := by
  intro K _ d r κ δ h
  have h0 : Finset.univ.filter (fun i : Fin d => d ≤ (i : ℕ)) = ∅ :=
    Finset.filter_false_of_mem fun i _ => by have := i.isLt; omega
  have h1 : Finset.univ.filter (fun i : Fin d => (i : ℕ) < d) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  unfold mvPolynomialInProof_43
  rw [h0, h1, Finset.prod_empty, one_mul]
  unfold mvPolynomialInProof_82 univErase_4 arithmeticInProof_115
  simp_rw [Finset.prod_mul_distrib, pow_add, Finset.prod_mul_distrib]
  rw [univIdentity_48 (fun i => (X (LtImpl.c, i) : MvPolynomial (LtImpl r × Fin d) K)) (subgroupEquivMvPolynomial d κ)]
  ring

end Arithmetic.A
