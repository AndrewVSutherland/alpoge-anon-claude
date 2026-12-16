module
public import P.EffectiveVojtaInequality.DegreeOneCharPStep.DataAt

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.PrimeCharPCondition_33
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof

private theorem finsuppEqOne_3 (p : ℕ) [Fact p.Prime] {κ : Type} {n : ℕ} (hn : 0 < n) (v : elimInr fun _ : κ => n)
    (hvImpl : v.1.2 = 0) : asIdealEqP p (1 : κ → ℝ) (Finsupp.single v (p ^ (n - 1))) = 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [asIdealEqP, Finsupp.weight_single]
  simp only [natDegreeBound, hvImpl, Pi.one_apply, one_mul, zero_add, pow_one, nsmul_eq_mul]
  rw [show (p : ℝ) ^ n = p ^ (n - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hn]]
  push_cast
  field_simp

theorem elimInrSubmodule_2 : PrimeCharPCondition_180 := by
  intro p _ K _ _ n k ι κ r q hn hk
  classical
  let v : elimInr fun _ : κ => n := ⟨(q, 0), hn⟩
  have hdegImpl := finsuppEqOne_3 p hn v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), ?_, ?_⟩
  · rw [X_pow_eq_monomial]
    refine ⟨?_, ?_⟩
    · rw [submoduleDep_3, SetLike.mem_coe, mem_restrictSupport_iff]
      simp [support_monomial, hdegImpl]
    · rw [submoduleDep, SetLike.mem_coe, mem_restrictSupport_iff]
      simp only [support_monomial, one_ne_zero, ite_false, Finset.coe_singleton, Set.singleton_subset_iff,
        Set.mem_ofPred_eq, hdegImpl]
      exact_mod_cast hk
  · rw [AlgHom.toLinearMap_apply, map_pow, ev, aeval_X]

end Arithmetic.Variants.DegreeOneTransferLemmas.PrimeCharPCondition_33
