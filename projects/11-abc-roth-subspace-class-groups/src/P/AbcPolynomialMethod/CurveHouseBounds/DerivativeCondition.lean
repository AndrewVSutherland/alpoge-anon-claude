import Mathlib

noncomputable section

namespace ExplicitBounds

open Polynomial

section CommRing

variable {R : Type} [CommRing R]

def supportMonomial_13 (u : R[X][X]) : R[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def derivationMvPolynomial_2 (G u : R[X][X]) : R[X][X] :=
  derivative G * supportMonomial_13 u - supportMonomial_13 G * derivative u

def derivativeInProof_4 (G u : R[X][X]) : R[X][X] :=
  derivative G * derivationMvPolynomial_2 G u - u * derivationMvPolynomial_2 G (derivative G)

end CommRing

def DerivativeCondition_3 {K : Type} [Field K] (G u w : K[X][X]) : Prop := derivativeInProof_4 G u = G * w

section CommRing

variable {R : Type} [CommRing R]

theorem supportMonomialEqDerivative (u : R[X][X]) (i : ℕ) :
    (supportMonomial_13 u).coeff i = derivative (u.coeff i) := by
  classical
  simp only [supportMonomial_13, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

end CommRing

theorem supportMonomialEqZero_5 {K : Type} [Field K] : supportMonomial_13 (0 : K[X][X]) = 0 := by
  simp [supportMonomial_13]

theorem supportMonomialIdentity_38 {R : Type} [CommRing R] (P Q : R[X][X]) :
    supportMonomial_13 (P + Q) = supportMonomial_13 P + supportMonomial_13 Q := by
  ext1 i
  simp [supportMonomialEqDerivative]

section Field

variable {K : Type} [Field K]

theorem supportMonomialIdentity_36 (a b : K[X][X]) :
    supportMonomial_13 (a * b) = supportMonomial_13 a * b + a * supportMonomial_13 b := by
  ext1 n
  simp [supportMonomialEqDerivative, coeff_mul, derivative_mul, Finset.sum_add_distrib]

theorem supportMonomialEqDerivative_2 (q : K[X]) : supportMonomial_13 (C q) = C (derivative q) := by
  ext1 i
  rcases eq_or_ne i 0 with rfl | hi <;> simp [supportMonomialEqDerivative, coeff_C, *]

theorem supportMonomialEqZero_4 (c : K) : supportMonomial_13 (C (C c) : K[X][X]) = 0 := by
  rw [supportMonomialEqDerivative_2, derivative_C, map_zero]

end Field

theorem supportMonomialIdentity_39 {R : Type} [CommRing R] (c : R) (P : R[X][X]) :
    supportMonomial_13 (C (C c) * P) = C (C c) * supportMonomial_13 P := by
  ext1 i
  simp [supportMonomialEqDerivative, coeff_C_mul]

theorem supportMonomialLeNatDegree {K : Type} [Field K] (Q : K[X][X]) :
    (supportMonomial_13 Q).natDegree ≤ Q.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [supportMonomialEqDerivative, coeff_eq_zero_of_natDegree_lt hn, derivative_zero]

theorem supportMonomialIdentity_33 {R : Type} [CommRing R] {K : Type} [CommRing K] (φ : R →+* K)
    (u : R[X][X]) :
    (supportMonomial_13 u).map (mapRingHom φ) = supportMonomial_13 (u.map (mapRingHom φ)) := by
  ext1 i
  simp [supportMonomialEqDerivative, derivative_map]

section Field

variable {K : Type} [Field K]
variable (G : K[X][X])

private theorem supportMonomialIdentity_31 {ι : Type} (s : Finset ι) (f : ι → K[X][X]) :
    supportMonomial_13 (∑ i ∈ s, f i) = ∑ i ∈ s, supportMonomial_13 (f i) := by
  ext1 n
  simp [supportMonomialEqDerivative, finsetSum_coeff]

theorem addIdentity_1118 (a b : K[X][X]) :
    derivationMvPolynomial_2 G (a + b) = derivationMvPolynomial_2 G a + derivationMvPolynomial_2 G b := by
  simp only [derivationMvPolynomial_2, supportMonomialIdentity_38, derivative_add]
  ring

theorem sumIdentity_312 {ι : Type} (s : Finset ι) (f : ι → K[X][X]) :
    derivationMvPolynomial_2 G (∑ i ∈ s, f i) = ∑ i ∈ s, derivationMvPolynomial_2 G (f i) := by
  simp only [derivationMvPolynomial_2, supportMonomialIdentity_31, derivative_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]

theorem mulEqAdd_56 (a b : K[X][X]) :
    derivationMvPolynomial_2 G (a * b) = derivationMvPolynomial_2 G a * b + a * derivationMvPolynomial_2 G b := by
  simp only [derivationMvPolynomial_2, supportMonomialIdentity_36, derivative_mul]
  ring

theorem derivativeIdentity_24 (q : K[X]) :
    derivationMvPolynomial_2 G (C q) = derivative G * C (derivative q) := by
  simp [derivationMvPolynomial_2, supportMonomialEqDerivative_2]

theorem valueEqZero_757 : derivationMvPolynomial_2 G 1 = 0 := by
  simpa using derivativeIdentity_24 G 1

theorem valueEqZero_791 : derivationMvPolynomial_2 G G = 0 := by
  rw [derivationMvPolynomial_2, mul_comm, sub_self]

end Field

section Field

variable {K : Type} [Field K]

theorem mulIdentity_780 (G u : K[X][X]) (c : K) :
    derivationMvPolynomial_2 G (C (C c) * u) = C (C c) * derivationMvPolynomial_2 G u := by
  simp only [derivationMvPolynomial_2, supportMonomialIdentity_39, derivative_C_mul]
  ring

theorem mapRingHomIdentity_29 {L : Type} [Field L] (f : K →+* L) (G u : K[X][X]) :
    (derivationMvPolynomial_2 G u).map (mapRingHom f) =
      derivationMvPolynomial_2 (G.map (mapRingHom f)) (u.map (mapRingHom f)) := by
  simp [derivationMvPolynomial_2, derivative_map, supportMonomialIdentity_33]

end Field

section CommRing

variable {R : Type} [CommRing R]

theorem addIdentity_489 (G P Q : R[X][X]) :
    derivativeInProof_4 G (P + Q) = derivativeInProof_4 G P + derivativeInProof_4 G Q := by
  simp only [derivativeInProof_4, derivationMvPolynomial_2, supportMonomialIdentity_38, derivative_add]
  ring

theorem mulIdentity_743 (G : R[X][X]) (c : R) (P : R[X][X]) :
    derivativeInProof_4 G (C (C c) * P) = C (C c) * derivativeInProof_4 G P := by
  simp only [derivativeInProof_4, derivationMvPolynomial_2, supportMonomialIdentity_39, derivative_C_mul]
  ring

theorem sumIdentity_214 (G : R[X][X]) {ι : Type} (s : Finset ι) (v : ι → R) (m : ι → R[X][X]) :
    derivativeInProof_4 G (∑ k ∈ s, C (C (v k)) * m k) = ∑ k ∈ s, C (C (v k)) * derivativeInProof_4 G (m k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [derivativeInProof_4, derivationMvPolynomial_2, supportMonomial_13]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, addIdentity_489, mulIdentity_743, ih]

theorem derivativeEqZero_2 (G : R[X][X]) : derivativeInProof_4 G (derivative G) = 0 := by
  rw [derivativeInProof_4, mul_comm, sub_self]

theorem mapRingHomIdentity_15 {K : Type} [CommRing K] (φ : R →+* K) (G u : R[X][X]) :
    (derivativeInProof_4 G u).map (mapRingHom φ) =
      derivativeInProof_4 (G.map (mapRingHom φ)) (u.map (mapRingHom φ)) := by
  simp [derivativeInProof_4, derivationMvPolynomial_2, derivative_map, supportMonomialIdentity_33]

end CommRing

section Field

variable {K : Type} [Field K]

theorem derivativeConditionMapRingHom {L : Type} [Field L] (f : K →+* L) {G u w : K[X][X]}
    (h : DerivativeCondition_3 G u w) :
    DerivativeCondition_3 (G.map (mapRingHom f)) (u.map (mapRingHom f)) (w.map (mapRingHom f)) := by
  unfold DerivativeCondition_3 at *
  rw [← mapRingHomIdentity_15, h, Polynomial.map_mul]

theorem derivativeConditionDerivative (G₁ G₂ : K[X][X]) :
    DerivativeCondition_3 (G₁ * G₂) (derivative G₁ * G₂)
      (-(2 * (derivative G₁ * derivative G₂ *
          (derivative G₂ * supportMonomial_13 G₁ - supportMonomial_13 G₂ * derivative G₁))) +
        derivative G₂ * derivationMvPolynomial_2 (G₁ * G₂) (derivative G₁) -
          derivative G₁ * derivationMvPolynomial_2 (G₁ * G₂) (derivative G₂)) := by
  simp only [DerivativeCondition_3, derivativeInProof_4, derivationMvPolynomial_2, derivative_mul, derivative_add,
    supportMonomialIdentity_36, supportMonomialIdentity_38]
  ring

theorem derivativeNeZero_3 {P : K[X][X]} (hP : P.Monic) (hk : 1 ≤ P.natDegree)
    (hc : (P.natDegree : K) ≠ 0) : derivative P ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
  have h' := congrArg (coeff · m) h
  simp only [coeff_derivative, coeff_zero, ← hm, hP.coeff_natDegree, one_mul] at h'
  exact hc (by simpa [hm] using congrArg (coeff · 0) h')

end Field

end ExplicitBounds
