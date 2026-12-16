module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

noncomputable section

namespace Arithmetic.Deduction.BinaryValues
namespace IsIntegralAdjoinCondition.NatDegreeCLeadingCoeffSubOfDegreeTheory

open MvPolynomial
open scoped Polynomial

variable {K : Type*} [Field K]

theorem polynomialEqCoeff_2 (p : K[X][X]) (j k : ℕ) :
    ((Polynomial.Bivariate.swap p).coeff j).coeff k = (p.coeff k).coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, Polynomial.coeff_add, hf, hg]
    | monomial m r =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      by_cases hm : m = j <;> by_cases hn : n = k <;> simp [Polynomial.coeff_monomial, hm, hn]

theorem polynomialEqNatDegree_3 (c : K[X]) :
    (c.map Polynomial.C - Polynomial.C c).natDegree = c.natDegree := by
  rw [Polynomial.natDegree_sub_C,
    Polynomial.natDegree_map_eq_of_injective (Polynomial.C_injective) c]

theorem natDegreeBound_17 {Φ : K[X][X]} {c : K[X]} {i : ℕ}
    (hi : Φ.coeff i = c) (hc : 0 < c.natDegree)
    (hdvd : Φ ∣ c.map Polynomial.C - Polynomial.C c) : c.natDegree ≤ Φ.natDegree := by
  classical
  set D : K[X][X] := c.map Polynomial.C - Polynomial.C c with hD
  obtain ⟨χ, hχ⟩ := hdvd
  have hNatDegreeIdentity_6 : D.natDegree = c.natDegree := polynomialEqNatDegree_3 c
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hlc : c.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hc0
  have hLeadingCoeffEqPolynomial : D.leadingCoeff = Polynomial.C c.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hNatDegreeIdentity_6, hD, Polynomial.coeff_sub,
      Polynomial.coeff_C_of_ne_zero (Nat.pos_iff_ne_zero.mp hc), sub_zero, Polynomial.coeff_map]
    rfl
  have hD0 : D ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hNatDegreeIdentity_6; omega
  have boundedDegree_140 : Polynomial.Bivariate.swap D = -D := by
    rw [hD, map_sub, Polynomial.Bivariate.swap_C, Polynomial.Bivariate.swap_map_C, neg_sub]
  have mvPowerSeriesConstantCoeff_4 : Φ ≠ 0 := by rintro rfl; exact hD0 (by simpa using hχ)
  have hValueEqZero_20 : χ ≠ 0 := by rintro rfl; exact hD0 (by simpa using hχ)
  have hPolynomialDistinct_18 : Polynomial.Bivariate.swap Φ ≠ 0 := by
    simpa using (Polynomial.Bivariate.swap (R := K)).injective.ne mvPowerSeriesConstantCoeff_4
  have zero_ne_oneInProof : Polynomial.Bivariate.swap χ ≠ 0 := by
    simpa using (Polynomial.Bivariate.swap (R := K)).injective.ne hValueEqZero_20
  have hNatDegreeEqBy_25 : c.natDegree ≤ (Polynomial.Bivariate.swap Φ).natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    intro h
    have := congrArg (fun q : K[X] => q.coeff i) h
    simp only [polynomialEqCoeff_2, hi, Polynomial.coeff_zero] at this
    exact hlc this
  have hprodImpl : Polynomial.Bivariate.swap D =
      Polynomial.Bivariate.swap Φ * Polynomial.Bivariate.swap χ := by
    rw [hχ, map_mul]
  have hNatDegreeEqNatDegreeMul := congrArg Polynomial.natDegree hprodImpl
  rw [Polynomial.natDegree_mul hPolynomialDistinct_18 zero_ne_oneInProof, boundedDegree_140, Polynomial.natDegree_neg, hNatDegreeIdentity_6] at hNatDegreeEqNatDegreeMul
  have hPolynomialIdentity_45 : (Polynomial.Bivariate.swap χ).natDegree = 0 := by omega
  set w := (Polynomial.Bivariate.swap χ).coeff 0 with hw
  have hPolynomialIdentity_19 : Polynomial.Bivariate.swap χ = Polynomial.C w :=
    Polynomial.eq_C_of_natDegree_eq_zero hPolynomialIdentity_45
  have hw0 : w ≠ 0 := by
    intro h; rw [h, map_zero] at hPolynomialIdentity_19; exact zero_ne_oneInProof hPolynomialIdentity_19
  have hPolynomialIdentity_42 := congrArg Polynomial.leadingCoeff hprodImpl
  rw [hPolynomialIdentity_19, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, boundedDegree_140,
    Polynomial.leadingCoeff_neg, hLeadingCoeffEqPolynomial] at hPolynomialIdentity_42
  have hNatDegreeIdentity_11 : w.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree hPolynomialIdentity_42
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_C,
      Polynomial.natDegree_mul (Polynomial.leadingCoeff_ne_zero.mpr hPolynomialDistinct_18) hw0] at h1
    omega
  obtain ⟨e, he⟩ : ∃ e : K, w = Polynomial.C e := ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hNatDegreeIdentity_11⟩
  have he0 : e ≠ 0 := by
    intro h; rw [h, map_zero] at he; exact hw0 he
  have hDerivationEqAlgebraMap : χ = Polynomial.C (Polynomial.C e) := by
    rw [← Polynomial.Bivariate.swap_swap_apply χ, hPolynomialIdentity_19, he, Polynomial.Bivariate.swap_C_C]
  have hfin := congrArg Polynomial.natDegree hχ
  rw [hDerivationEqAlgebraMap, Polynomial.natDegree_mul_C (by simpa using he0), hNatDegreeIdentity_6] at hfin
  exact hfin.le

end IsIntegralAdjoinCondition.NatDegreeCLeadingCoeffSubOfDegreeTheory

end Arithmetic.Deduction.BinaryValues
