module
public import P.SmallPlaneModels.ChartEquations.AevalAevalIdentity

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k : Type} [Field k]

private theorem polynomialEqCoeff_2 {R : Type} [CommRing R] (u : R[X][Y]) (i j : ℕ) :
    ((Bivariate.swap u).coeff i).coeff j = (u.coeff j).coeff i := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]

private theorem bivariateIffCoeff (u : k[X][Y]) (m : ℕ) :
    (Bivariate.swap u).natDegree ≤ m ↔ ∀ j, (u.coeff j).natDegree ≤ m := by
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h j i hi
    rw [← polynomialEqCoeff_2, h i hi, coeff_zero]
  · intro h i hi
    ext j
    rw [polynomialEqCoeff_2, h j i hi, coeff_zero]

private theorem bivariateNeZero {u : k[X][Y]} (hu : u ≠ 0) : Bivariate.swap u ≠ 0 := by
  rwa [Ne, AddEquivClass.map_eq_zero_iff]

private theorem coeffLeN_4 {n : ℕ} {G A B : k[X][Y]} (h : G = A * B) (hG : G ≠ 0)
    (hX : ∀ j, (G.coeff j).natDegree ≤ n) (j : ℕ) : (A.coeff j).natDegree ≤ n := by
  have hA : A ≠ 0 := by rintro rfl; exact hG (by rw [h, zero_mul])
  have hB : B ≠ 0 := by rintro rfl; exact hG (by rw [h, mul_zero])
  rw [← bivariateIffCoeff] at hX
  revert j
  rw [← bivariateIffCoeff]
  rw [h, map_mul, natDegree_mul (bivariateNeZero hA) (bivariateNeZero hB)] at hX
  omega

private theorem derivativeLeM {m : ℕ} {A : k[X][Y]} (h : ∀ j, (A.coeff j).natDegree ≤ m)
    (j : ℕ) : ((derivative A).coeff j).natDegree ≤ m := by
  rw [coeff_derivative]
  refine natDegree_mul_le.trans ?_
  have : ((j : k[X]) + 1).natDegree = 0 := by exact_mod_cast natDegree_natCast (R := k) (j + 1)
  rw [this, add_zero]
  exact h _

private theorem oneLeNatDegree_3 {G A : k[X][Y]} (hm : G.Monic) (hA : A ∣ G) (hu : ¬IsUnit A) :
    1 ≤ A.natDegree := by
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  apply hu
  have hl := hm.isUnit_leadingCoeff_of_dvd hA
  rw [leadingCoeff, h0] at hl
  rw [eq_C_of_natDegree_eq_zero h0]
  exact hl.map C

theorem irreducibleInProof_11 {n : ℕ} {G : k[X][Y]} (hm : G.Monic) (hn : G.natDegree = n) (hn0Impl : 0 < n)
    (hX : ∀ j, (G.coeff j).natDegree ≤ n) (hchar : ∀ i : ℕ, 0 < i → i ≤ n → (i : k) ≠ 0)
    (hkerImpl : ∀ u : k[X][Y], u.natDegree + 2 ≤ n → (∀ j, (u.coeff j).natDegree ≤ n) →
      G ∣ arithmeticGt G (derivative G) u → u = 0) : Irreducible G := by
  have hG0Impl : G ≠ 0 := hm.ne_zero
  have hIdealIdentityNotMem : ¬IsUnit G := fun h => by
    have := natDegree_eq_zero_of_isUnit h
    omega
  by_contra hirr
  obtain ⟨A, hIrreducibleIdentity_4, B, hAB⟩ := WfDvdMonoid.exists_irreducible_factor hIdealIdentityNotMem hG0Impl
  have hA0Impl : A ≠ 0 := hIrreducibleIdentity_4.ne_zero
  have hB0 : B ≠ 0 := by rintro rfl; exact hG0Impl (by rw [hAB, mul_zero])
  have hn1 : 1 ≤ A.natDegree := oneLeNatDegree_3 hm ⟨B, hAB⟩ hIrreducibleIdentity_4.not_isUnit
  have hdegImpl : n = A.natDegree + B.natDegree := by rw [← hn, hAB, natDegree_mul hA0Impl hB0]
  by_cases hdivImpl : A ∣ B
  ·
    obtain ⟨Q, rfl⟩ := hdivImpl
    have hAevalGtElim : Q ≠ 0 := by rintro rfl; exact hB0 (mul_zero A)
    have hNatDegreeLeN_2 : Q.natDegree + 2 ≤ n := by rw [natDegree_mul hA0Impl hAevalGtElim] at hdegImpl; omega
    have hQLeX := coeffLeN_4 (show G = Q * (A * A) by rw [hAB]; ring) hG0Impl hX
    refine hAevalGtElim (hkerImpl Q hNatDegreeLeN_2 hQLeX ⟨A ^ 2 * (arithmeticGt_5 Q * derivative (derivative Q) -
        derivative Q * arithmeticGt_5 (derivative Q)) + A * Q * (2 * arithmeticGt_5 A * derivative (derivative Q) -
        2 * derivative A * arithmeticGt_5 (derivative Q) - 2 * arithmeticGt_5 (derivative A) * derivative Q +
        2 * derivative (derivative A) * arithmeticGt_5 Q) + A * (-4 * arithmeticGt_5 A * derivative Q ^ 2 +
        4 * derivative A * arithmeticGt_5 Q * derivative Q) + Q ^ 2 * (4 * arithmeticGt_5 A * derivative (derivative A) -
        4 * derivative A * arithmeticGt_5 (derivative A)) + Q * (-2 * arithmeticGt_5 A * derivative A * derivative Q +
        2 * derivative A ^ 2 * arithmeticGt_5 Q), ?_⟩)
    rw [hAB]
    simp only [arithmeticGt, arithmeticGt_4, derivative_mul, derivative_add, mulEqAdd_67, addIdentity_534]
    ring
  ·
    have hBuImpl : ¬IsUnit B := fun h => hirr (hAB ▸ (irreducible_mul_isUnit h).mpr hIrreducibleIdentity_4)
    have hn2 : 1 ≤ B.natDegree := oneLeNatDegree_3 hm ⟨A, by rw [hAB, mul_comm]⟩ hBuImpl
    set n1 := A.natDegree with natDegreeInProof_36
    set n2Impl := B.natDegree with natDegreeInProof_34
    obtain ⟨m, hmn⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    set u0 : k[X][Y] := C (n2Impl : k[X]) * (derivative A * B) - C (n1 : k[X]) * (A * derivative B) with hu0
    have hCNotMemAdjoin : (derivative A).coeff (n1 - 1) = A.leadingCoeff * (n1 : k[X]) := by
      rw [coeff_derivative, Nat.sub_add_cancel hn1, ← Nat.cast_add_one, Nat.sub_add_cancel hn1]
      rfl
    have hCBound_2 : (derivative B).coeff (n2Impl - 1) = B.leadingCoeff * (n2Impl : k[X]) := by
      rw [coeff_derivative, Nat.sub_add_cancel hn2, ← Nat.cast_add_one, Nat.sub_add_cancel hn2]
      rfl
    have hdA := natDegree_derivative_le A
    have hdB := natDegree_derivative_le B
    have hdu : (derivative A * B).natDegree ≤ m + 1 := natDegree_mul_le.trans (by omega)
    have hRangeNotMem : (A * derivative B).natDegree ≤ m + 1 := natDegree_mul_le.trans (by omega)
    have hNatDegreeEqBy_11 : u0.natDegree + 2 ≤ n := by
      suffices u0.natDegree ≤ m by omega
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hu0, coeff_sub, coeff_C_mul, coeff_C_mul]
      rcases (Nat.succ_le_of_lt hN).eq_or_lt with h | h
      · have hcu : (derivative A * B).coeff N = (derivative A).coeff (n1 - 1) * B.coeff n2Impl := by
          rw [show N = n1 - 1 + n2Impl by omega]
          exact coeff_mul_add_eq_of_natDegree_le hdA le_rfl
        have hcvImpl : (A * derivative B).coeff N = A.coeff n1 * (derivative B).coeff (n2Impl - 1) := by
          rw [show N = n1 + (n2Impl - 1) by omega]
          exact coeff_mul_add_eq_of_natDegree_le le_rfl hdB
        rw [hcu, hcvImpl, hCNotMemAdjoin, hCBound_2]
        simp only [leadingCoeff]
        ring
      · rw [coeff_eq_zero_of_natDegree_lt (hdu.trans_lt h), coeff_eq_zero_of_natDegree_lt (hRangeNotMem.trans_lt h)]
        ring
    have hXLeExp : ∀ j, (u0.coeff j).natDegree ≤ n := by
      rw [← bivariateIffCoeff]
      have hMvPolynomialEqZero := (bivariateIffCoeff G n).mpr hX
      rw [hAB, map_mul, natDegree_mul (bivariateNeZero hA0Impl) (bivariateNeZero hB0)] at hMvPolynomialEqZero
      have hsA := (bivariateIffCoeff _ _).mpr
        (derivativeLeM ((bivariateIffCoeff A _).mp le_rfl))
      have hsB := (bivariateIffCoeff _ _).mpr
        (derivativeLeM ((bivariateIffCoeff B _).mp le_rfl))
      have key : ∀ (c : ℕ) (p q : k[X][Y]), (Bivariate.swap (C (c : k[X]) * (p * q))).natDegree ≤
          (Bivariate.swap p).natDegree + (Bivariate.swap q).natDegree := by
        intro c p q
        rw [map_mul, map_mul, Bivariate.swap_C, Polynomial.map_natCast]
        refine natDegree_mul_le.trans ?_
        rw [natDegree_natCast, zero_add]
        exact natDegree_mul_le
      rw [hu0, map_sub]
      exact (natDegree_sub_le _ _).trans (max_le ((key _ _ _).trans (by omega)) ((key _ _ _).trans (by omega)))
    have hW : G ∣ arithmeticGt G (derivative G) u0 := by
      refine ⟨(C (n1 : k[X]) + C (n2Impl : k[X])) * (A * derivative A * arithmeticGt_5 B * derivative (derivative B) -
        A * derivative A * derivative B * arithmeticGt_5 (derivative B) +
        A * arithmeticGt_5 (derivative A) * derivative B ^ 2 -
        A * derivative (derivative A) * arithmeticGt_5 B * derivative B +
        arithmeticGt_5 A * derivative A * B * derivative (derivative B) -
        2 * arithmeticGt_5 A * derivative A * derivative B ^ 2 -
        arithmeticGt_5 A * derivative (derivative A) * B * derivative B -
        derivative A ^ 2 * B * arithmeticGt_5 (derivative B) + 2 * derivative A ^ 2 * arithmeticGt_5 B * derivative B +
        derivative A * arithmeticGt_5 (derivative A) * B * derivative B), ?_⟩
      rw [hu0, hAB]
      simp only [arithmeticGt, arithmeticGt_4, derivative_mul, derivative_add, derivative_sub, derivative_C,
        mulEqAdd_67, addIdentity_534, arithmeticGtIdentity, derivativeIdentity_19, derivative_natCast, C_0]
      ring
    have h0 := hkerImpl u0 hNatDegreeEqBy_11 hXLeExp hW
    rw [hu0, sub_eq_zero] at h0
    have hdvd : A ∣ C (n2Impl : k[X]) * (derivative A * B) := by
      rw [h0]
      exact ⟨C (n1 : k[X]) * derivative B, by ring⟩
    have hcast : ∀ i : ℕ, 0 < i → i ≤ n → (i : k[X]) ≠ 0 := fun i hi hinImpl => by
      rw [← map_natCast C i]
      exact C_ne_zero.mpr (hchar i hi hinImpl)
    have hunit : IsUnit (C (n2Impl : k[X]) : k[X][Y]) := by
      rw [← map_natCast C n2Impl]
      exact isUnit_C.mpr (isUnit_C.mpr (hchar n2Impl (by omega) (by omega)).isUnit)
    rcases hIrreducibleIdentity_4.prime.dvd_or_dvd hdvd with h | h
    · exact hIrreducibleIdentity_4.not_isUnit (isUnit_of_dvd_unit h hunit)
    rcases hIrreducibleIdentity_4.prime.dvd_or_dvd h with h | h
    · have hDerivativeDistinct_3 : derivative A ≠ 0 := by
        intro h'
        rw [h', coeff_zero] at hCNotMemAdjoin
        exact mul_ne_zero (leadingCoeff_ne_zero.mpr hA0Impl) (hcast n1 (by omega) (by omega)) hCNotMemAdjoin.symm
      have h1 := natDegree_le_of_dvd h hDerivativeDistinct_3
      have h2 := natDegree_derivative_lt (p := A) (by omega)
      omega
    · exact hdivImpl h

end Arithmetic.CurveReduction
