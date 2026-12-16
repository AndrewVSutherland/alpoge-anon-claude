module
public import P.ArithmeticVariants.ParameterDependence.MvPolynomialTotalDegreeCondition

@[expose] public section

noncomputable section

namespace Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl.SizedImpl

open MvPolynomial

namespace ArithmeticExplicitInequalities_12

theorem supportCoeffEqZero_7 {σ : Type} : supportCoeff_2 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [supportCoeff_2]

theorem supportCoeffEqNatAbs_2 {σ : Type} (c : ℤ) : supportCoeff_2 (C c : MvPolynomial σ ℤ) = c.natAbs := by
  by_cases hc : c = 0
  · subst hc
    simp [supportCoeff_2]
  · unfold supportCoeff_2
    classical
    rw [support_C, ite_eq_right hc, Finset.sum_singleton, coeff_C, ite_eq_left rfl]

theorem supportCoeffBound_4 (hA : MvPolynomialSupportCoeffCondition_2) {ι σ : Type} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : supportCoeff_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeffEqZero_7]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hA _ _).trans (Nat.add_le_add_left ih _)

theorem supportCoeffBound_10 (hM : MvPolynomialSupportCoeffCondition) {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ) :
    supportCoeff_2 (P ^ n) ≤ supportCoeff_2 P ^ n := by
  induction n with
  | zero => simpa using (supportCoeffEqNatAbs_2 (σ := σ) 1).le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (hM _ _).trans (Nat.mul_le_mul_right _ ih)

theorem supportCoeffLeCard (hM : MvPolynomialSupportCoeffCondition) {ι σ : Type} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : supportCoeff_2 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, supportCoeff_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (supportCoeffEqNatAbs_2 (σ := σ) 1).le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (hM _ _).trans (Nat.mul_le_mul_left _ ih)

theorem supportCoeffLeNatAbs_11 (hM : MvPolynomialSupportCoeffCondition) {σ τ : Type}
    (f : σ → MvPolynomial τ ℤ) (L : ℕ) (hL : 1 ≤ L) (hf : ∀ v, supportCoeff_2 (f v) ≤ L)
    (m : σ →₀ ℕ) (c : ℤ) (D : ℕ) (hD : (∑ v ∈ m.support, m v) ≤ D) :
    supportCoeff_2 (bind₁ f (monomial m c)) ≤ c.natAbs * L ^ D := by
  rw [bind₁_monomial]
  refine (hM _ _).trans ?_
  rw [supportCoeffEqNatAbs_2]
  refine Nat.mul_le_mul_left _ ?_
  refine (supportCoeffLeCard hM _ _).trans ?_
  calc ∏ v ∈ m.support, supportCoeff_2 (f v ^ m v)
      ≤ ∏ v ∈ m.support, L ^ m v :=
        Finset.prod_le_prod fun v _ => (supportCoeffBound_10 hM _ _).trans (Nat.pow_le_pow_left (hf v) _)
    _ = L ^ (∑ v ∈ m.support, m v) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ L ^ D := Nat.pow_le_pow_right hL hD

end ArithmeticExplicitInequalities_12

open ArithmeticExplicitInequalities_12 in
theorem convLhsAsSumMap : MvPolynomialSupportCoeffCondition_2 → MvPolynomialSupportCoeffCondition → MvPolynomialSupportCoeffCondition_3 := by
  intro hA hM σ τ G f L hL hf
  conv_lhs => rw [G.as_sum, map_sum]
  refine (supportCoeffBound_4 hA _ _).trans ?_
  unfold supportCoeff_2
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun m hm =>
    supportCoeffLeNatAbs_11 hM f L hL hf m _ _ (le_totalDegree hm)

end Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl.SizedImpl
