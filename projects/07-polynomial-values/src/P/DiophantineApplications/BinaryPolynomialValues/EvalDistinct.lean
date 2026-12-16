module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

noncomputable section

namespace Arithmetic.Deduction.BinaryValues
namespace IsIntegralAdjoinCondition.NatDegreeCLeadingCoeffSubOfDegreeTheory

open MvPolynomial
open scoped Polynomial

section Field

variable {K : Type*} [Field K]

theorem aevalIdentity_27 (F : MvPolynomial (Fin 2) K) (p q c : K[X]) :
    aeval ![p.comp c, q.comp c] F = (aeval ![p, q] F).comp c := by
  rw [show ((aeval ![p, q]) F).comp c = Polynomial.aeval c (aeval ![p, q] F) from rfl,
    ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  refine congrArg (fun g => aeval g F) (funext fun i => ?_)
  fin_cases i <;> rfl

theorem fEqZero_9 {f c : K[X]} (hc : 0 < c.natDegree) (h : f.comp c = 0) : f = 0 := by
  rcases Polynomial.comp_eq_zero_iff.mp h with h | ⟨-, h⟩
  · exact h
  · have := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_C] at this
    omega

end Field

def evalDistinct_2 (w : ℚ[X]) (A B : BinaryPolynomial) : BinaryPolynomial :=
  ∑ i ∈ Finset.range (w.natDegree + 1), C (w.coeff i) * A ^ i * B ^ (w.natDegree - i)

theorem evalDistinctEqNatDegree {S : Type*} [CommRing S] [Algebra ℚ S] (f : BinaryPolynomial →ₐ[ℚ] S) (w : ℚ[X]) (A B : BinaryPolynomial)
    (s : S) (h : f A = s * f B) : f (evalDistinct_2 w A B) = f B ^ w.natDegree * Polynomial.aeval s w := by
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  simp only [evalDistinct_2, map_sum, map_mul, map_pow, MvPolynomial.algHom_C, h]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ w.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Algebra.smul_def]
  conv_rhs => rw [← pow_mul_pow_sub (f B) hi']
  ring

theorem finitePlaceEqAlgebraMap (w : ℚ[X]) (hw : 0 < w.natDegree) :
    ∃ a : ℚ, a ≠ 0 ∧ ∀ (τ : ℚ) (m : ℤ), w.eval τ = m → ∃ t : ℤ, (t : ℚ) = a * τ := by
  classical
  obtain ⟨b, hb, hP⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) w
  set P := IsLocalization.integerNormalization (nonZeroDivisors ℤ) w
  have hb0Impl : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hdegImpl : P.natDegree = w.natDegree := by
    have := congrArg Polynomial.natDegree hP
    rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int,
      Polynomial.natDegree_smul _ hb0Impl] at this
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdegImpl; omega
  refine ⟨(P.leadingCoeff : ℚ), by exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hP0, ?_⟩
  intro τ m hτ
  have oneLeExpExp : Polynomial.aeval τ (P - Polynomial.C (b * m)) = 0 := by
    have h1 : Polynomial.aeval τ P = b * m := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hP, Polynomial.eval_smul, hτ]
      simp
    rw [map_sub, h1, Polynomial.aeval_C]
    simp
  have hlc : (P - Polynomial.C (b * m)).leadingCoeff = P.leadingCoeff := by
    apply Polynomial.leadingCoeff_sub_of_degree_lt
    refine lt_of_le_of_lt Polynomial.degree_C_le ?_
    rw [Polynomial.degree_eq_natDegree hP0]
    exact_mod_cast (hdegImpl ▸ hw)
  obtain ⟨k, hk⟩ := hlc ▸ den_dvd_of_is_root oneLeExpExp
  refine ⟨IsFractionRing.num ℤ τ * k, ?_⟩
  have hd : ((IsFractionRing.den ℤ τ : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.ne_zero (IsFractionRing.den ℤ τ).2
  have hIsFractionRingIdentity : (IsFractionRing.num ℤ τ : ℚ) = ((IsFractionRing.den ℤ τ : ℤ) : ℚ) * τ := by
    have := IsFractionRing.mk'_num_den' ℤ τ
    simp only [algebraMap_int_eq, eq_intCast] at this
    rw [div_eq_iff hd] at this
    linarith
  rw [hk]
  push_cast
  rw [hIsFractionRingIdentity]
  ring

end IsIntegralAdjoinCondition.NatDegreeCLeadingCoeffSubOfDegreeTheory

end Arithmetic.Deduction.BinaryValues
