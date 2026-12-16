module

public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Closed

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.RationalValues
open Polynomial

namespace UniformlyEncardCondition

theorem coeffEqDerivative_2 (G : BinaryPolynomialImpl) (n : ℕ) : (diagonalEqSubmoduleZMod G).coeff n = derivative (G.coeff n) := by
  simp only [diagonalEqSubmoduleZMod, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

theorem mulEqAdd_25 (p q : BinaryPolynomialImpl) : diagonalEqSubmoduleZMod (p * q) = diagonalEqSubmoduleZMod p * q + p * diagonalEqSubmoduleZMod q := by
  ext1 n
  simp only [coeffEqDerivative_2, coeff_mul, coeff_add, map_sum, derivative_mul, Finset.sum_add_distrib]

theorem isUnitInProof_53 {G h : BinaryPolynomialImpl} (hs : SmoothImpl G) (hd : h * h ∣ G) : IsUnit h := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨p, q, r, e⟩ := hs
  refine isUnit_of_dvd_one ?_
  rw [← e]
  have h₁ : h ∣ diagonalEqSubmoduleZMod (h * h * k) := by
    rw [mul_assoc, mulEqAdd_25, mulEqAdd_25]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)
  have h₂ : h ∣ derivative (h * h * k) := by
    rw [mul_assoc, derivative_mul, derivative_mul]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _))
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)

theorem monicEqNatDegree_10 (f : BinaryPolynomialImpl) (c : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree) :
    (f - C (C c)).Monic ∧ (f - C (C c)).natDegree = f.natDegree := by
  refine ⟨hm.sub_of_left ?_, natDegree_sub_C⟩
  refine (degree_C_le).trans_lt ?_
  rw [degree_eq_natDegree hm.ne_zero]
  exact_mod_cast hd

theorem valuationDistinct_12 (f : BinaryPolynomialImpl) (a b : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree) (hab : a ≠ b)
    (hs : SmoothImpl (f - C (C a))) (v : E) : v ^ 3 ≠ ι (f - C (C a)) / ι (f - C (C b)) := by
  intro hvImpl
  obtain ⟨ha, hda⟩ := monicEqNatDegree_10 f a hm hd
  obtain ⟨hb, -⟩ := monicEqNatDegree_10 f b hm hd
  set ValuationMvPolynomialCondition := f - C (C a)
  set MatrixAevalIffCondition := f - C (C b)
  have hPolynomialEqZero_2 : ValuationMvPolynomialCondition ≠ 0 := ha.ne_zero
  have hBaseMembership : MatrixAevalIffCondition ≠ 0 := hb.ne_zero
  have hua : ¬ IsUnit ValuationMvPolynomialCondition := fun hu => by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨h, hi, hh⟩ := WfDvdMonoid.exists_irreducible_factor hua hPolynomialEqZero_2
  have hp : Prime h := UniqueFactorizationMonoid.irreducible_iff_prime.1 hi
  have hnb : ¬ h ∣ MatrixAevalIffCondition := fun hb' => by
    have hc : h ∣ C (C (b - a)) := by
      have := dvd_sub hh hb'
      simpa [ValuationMvPolynomialCondition, MatrixAevalIffCondition, map_sub] using this
    exact hi.not_isUnit (isUnit_of_dvd_unit hc
      (isUnit_C.2 (isUnit_C.2 (sub_ne_zero.2 hab.symm).isUnit)))
  have hsq : ¬ h ^ 2 ∣ ValuationMvPolynomialCondition := fun h2 =>
    hi.not_isUnit (isUnitInProof_53 hs (by simpa [sq] using h2))
  obtain ⟨m, n, hn, rfl⟩ := IsFractionRing.div_surjective (A := BinaryPolynomialImpl) v
  have hn0Impl : n ≠ 0 := nonZeroDivisors.ne_zero hn
  have hMapNeZeroIffDistinct_5 : ι n ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomialImpl E)).2 hn0Impl
  have hMapNeZeroIffDistinct : ι MatrixAevalIffCondition ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomialImpl E)).2 hBaseMembership
  have key : m ^ 3 * MatrixAevalIffCondition = ValuationMvPolynomialCondition * n ^ 3 := by
    apply IsFractionRing.injective BinaryPolynomialImpl E
    have e : (algebraMap BinaryPolynomialImpl E m / algebraMap BinaryPolynomialImpl E n) ^ 3 * ι MatrixAevalIffCondition = ι ValuationMvPolynomialCondition := by
      rw [hvImpl, div_mul_cancel₀ _ hMapNeZeroIffDistinct]
    simp only [ι] at e hMapNeZeroIffDistinct_5
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hMapNeZeroIffDistinct_5)] at e
    simpa [map_mul, map_pow] using e
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp [hPolynomialEqZero_2, hn0Impl] at key
  have e := congrArg (emultiplicity h) key
  rw [emultiplicity_mul hp, emultiplicity_mul hp, emultiplicity_pow hp, emultiplicity_pow hp,
    emultiplicity_eq_zero.2 hnb, (emultiplicity_eq_coe (n := 1)).2 ⟨by simpa using hh, hsq⟩,
    (FiniteMultiplicity.of_prime_left hp hm0).emultiplicity_eq_multiplicity,
    (FiniteMultiplicity.of_prime_left hp hn0Impl).emultiplicity_eq_multiplicity] at e
  rw [add_zero, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ENat.natCast_inj] at e
  omega

end UniformlyEncardCondition
end Arithmetic.Deduction.RationalValues
