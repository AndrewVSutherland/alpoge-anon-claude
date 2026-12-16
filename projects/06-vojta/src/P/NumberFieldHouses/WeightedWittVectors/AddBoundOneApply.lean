import P.NumberFieldHouses.WeightedWittVectors.PrimeGrpOverCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BinaryForms
open Arithmetic.BinaryForms (submoduleMaxBeta cardInProof inlInProof_4)

namespace PrimeGrpOverCondition_2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private abbrev elimInrDep_8 (r m : ℕ) (y : IhCases r) : elimInr (arithmeticInProof_2 r m) := ⟨(y, 0), Nat.succ_pos m⟩

omit [Fact p.Prime] in
private theorem grpOverEqMonomial_3 (y : IhCases r) (N : ℕ) :
    grpOver p (arithmeticInProof_2 r m) K (X y ^ N) = monomial (Finsupp.single (elimInrDep_8 r m y) (p ^ m * N)) 1 := by
  rw [map_pow, ← X_pow_eq_monomial]
  simp [grpOver, aevalIdentity, arithmeticInProof_2, elimInrDep_8, ← pow_mul]

private theorem finsuppEqMul (y : IhCases r) (N : ℕ) (ω : IhCases r → ℝ) :
    asIdealEqP p ω (Finsupp.single (elimInrDep_8 r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]
  simp only [natDegreeBound, arithmeticInProof_2]
  push_cast
  field_simp
  ring

private theorem grpOverMembership_2 (y : IhCases r) (N : ℕ) {ω : IhCases r → ℝ} {γ : ℝ} (h : N * ω y ≤ γ) :
    grpOver p (arithmeticInProof_2 r m) K (X y ^ N) ∈ submoduleDep p (arithmeticInProof_2 r m) K ω γ := by
  rw [grpOverEqMonomial_3]
  refine depIffSupport.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsuppEqMul]
  exact h

private theorem addBound_396 {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    submoduleMaxBeta q s l m + κ ≤ cardInProof 1 q r s l m κ := by
  unfold cardInProof
  have hr4 : 0 < r ^ 4 := by positivity
  have hst : submoduleMaxBeta q s l m + κ ≤ Arithmetic.BinaryForms.submoduleMaxBeta_3 1 q s l m κ (1 + 1) := by
    simp only [Arithmetic.BinaryForms.submoduleMaxBeta_3, Arithmetic.BinaryForms.submoduleMaxBeta_5]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hc : 0 < 100 * 1 * q * r ^ 4 := Nat.mul_pos (Nat.mul_pos (by norm_num) hq) hr4
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hc)

end PrimeGrpOverCondition_2

open PrimeGrpOverCondition_2 in
theorem addBoundOneApply : PrimeGrpOverCondition_2 := by
  intro q s l m κ r hq hr p _ K _ δ hδ τ hτ
  have hN : submoduleMaxBeta q s l m + δ ≤ submoduleMaxBeta q s l m + κ := by omega
  have hS := addBound_396 (s := s) (l := l) (m := m) (κ := κ) hq hr
  refine ⟨grpOverMembership_2 _ _ ?_, grpOverMembership_2 _ _ ?_⟩
  · simp only [Pi.one_apply, mul_one]
    exact_mod_cast hN.trans hS
  · have hw : τ IhCases.polynomialMvPolynomial_4 ≤ Arithmetic.BinaryForms.maxBeta q r (τ ∘ elimInl r) := le_max_left _ _
    have h0 : 0 ≤ τ IhCases.polynomialMvPolynomial_4 := hτ _
    have hN' : ((submoduleMaxBeta q s l m + δ : ℕ) : ℝ) ≤ (submoduleMaxBeta q s l m : ℝ) + κ := by exact_mod_cast hN
    simp only [inlInProof_4, Nat.cast_one, one_mul, sub_self, zero_mul, add_zero]
    exact (mul_le_mul_of_nonneg_right hN' h0).trans (mul_le_mul_of_nonneg_left hw (by positivity))

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
