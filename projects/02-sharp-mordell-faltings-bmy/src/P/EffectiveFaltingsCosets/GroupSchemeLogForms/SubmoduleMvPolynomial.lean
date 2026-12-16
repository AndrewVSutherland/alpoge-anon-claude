module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.AevalToRingHomCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace AevalToRingHomCondition
variable (F : AevalToRingHomCondition ρ)

def submoduleMvPolynomial_4 (n : ℕ) : Submodule k (MvPolynomial (Fin (r + 1)) k) where
  carrier := {q | ∃ p : MvPolynomial (Fin (F.r₁ + 1)) k, p.IsHomogeneous n ∧
    aeval F.Φ p - q ∈ Ideal.span (Set.range ρ)}
  add_mem' := by
    rintro q q' ⟨p, hp, h⟩ ⟨p', hp', h'⟩
    refine ⟨p + p', hp.add hp', ?_⟩
    rw [map_add]
    convert (Ideal.span (Set.range ρ)).add_mem h h' using 1
    ring
  zero_mem' := ⟨0, isHomogeneous_zero _ _ _, by simp⟩
  smul_mem' := by
    rintro c q ⟨p, hp, h⟩
    refine ⟨c • p, (homogeneousSubmodule _ k n).smul_mem c hp, ?_⟩
    rw [map_smul, ← smul_sub, smul_eq_C_mul]
    exact (Ideal.span (Set.range ρ)).mul_mem_left _ h

theorem mulLeAdd_53 (a b : ℕ) : F.submoduleMvPolynomial_4 a * F.submoduleMvPolynomial_4 b ≤ F.submoduleMvPolynomial_4 (a + b) := by
  rw [Submodule.mul_le]
  rintro q ⟨p, hp, h⟩ q' ⟨p', hp', h'⟩
  refine ⟨p * p', hp.mul hp', ?_⟩
  rw [map_mul]
  have : aeval F.Φ p * aeval F.Φ p' - q * q' =
      (aeval F.Φ p - q) * aeval F.Φ p' + q * (aeval F.Φ p' - q') := by ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h) (Ideal.mul_mem_left _ _ h')

theorem homogeneousSubmoduleBound : homogeneousSubmodule (Fin (r + 1)) k F.D ≤ F.submoduleMvPolynomial_4 1 := by
  intro q hq
  rw [mem_homogeneousSubmodule] at hq
  rw [q.as_sum]
  refine Submodule.sum_mem _ fun ν hν => ?_
  have hdegImpl : ν.degree = F.D := by
    rw [Finsupp.degree_eq_weight_one]
    exact hq (mem_support_iff.mp hν)
  obtain ⟨p, hp, h⟩ := F.genInProof ν hdegImpl
  have hm : monomial ν (q.coeff ν) = q.coeff ν • monomial ν (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm]
  exact Submodule.smul_mem _ _ ⟨p, hp, h⟩

theorem powBoundInProof_1199 (n : ℕ) : F.submoduleMvPolynomial_4 1 ^ n ≤ F.submoduleMvPolynomial_4 n := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact ⟨1, isHomogeneous_one _ _, by simp⟩
  | succ n ih =>
    rw [pow_succ]
    exact (mul_le_mul' ih le_rfl).trans (F.mulLeAdd_53 n 1)

theorem isHomogeneousMemIdeal (n : ℕ) {q : MvPolynomial (Fin (r + 1)) k}
    (hq : q.IsHomogeneous (n * F.D)) : ∃ p : MvPolynomial (Fin (F.r₁ + 1)) k, p.IsHomogeneous n ∧
      aeval F.Φ p - q ∈ Ideal.span (Set.range ρ) := by
  have hle : homogeneousSubmodule (Fin (r + 1)) k (n * F.D) ≤ F.submoduleMvPolynomial_4 n := by
    rw [← homogeneousSubmodule_one_pow, mul_comm, pow_mul, homogeneousSubmodule_one_pow]
    have hpowImpl : ∀ m : ℕ, homogeneousSubmodule (Fin (r + 1)) k F.D ^ m ≤ F.submoduleMvPolynomial_4 1 ^ m := by
      intro m
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        rw [pow_succ, pow_succ]
        exact mul_le_mul' ih F.homogeneousSubmoduleBound
    exact (hpowImpl n).trans (F.powBoundInProof_1199 n)
  exact hle hq

end AevalToRingHomCondition
end Corollaries.LogCotangent
