import P.CurvesOverFunctionFields.RepartitionDuality.Polynomial
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.CoprimePoleTheory

open Arithmetic.FunctionFieldCurves Polynomial

theorem toFinsetIdentity_4 {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
    (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) (t : F) (n : ℕ) (hn : 1 ≤ n) (hP : P.valuationIdentity t = -n)
    (hreg : ∀ Q : PlaceImpl k F, Q ≠ P → Q.oneLeFinrank 0 t) : (evalLePow k t).sumMax = n := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [PlaceImpl.valuationEqWithZero] at hP
    omega
  unfold EqnLocallyOpensToBaseData.sumMax
  rw [Finsupp.sum_eq_single P]
  · rw [valuationIdentityIdentity_4 hL.ratFunc_4 ht, hP]
    omega
  · intro Q _ hQ
    rw [valuationIdentityIdentity_4 hL.ratFunc_4 ht]
    have := (hreg Q hQ).resolve_left ht
    omega
  · intro _
    simp

private theorem expBoundStrictBound {a b : ℕ} (ha : 1 ≤ a) (hab : a.Coprime b) {p : ℕ × ℕ}
    (hp : p ∈ FieldOfModuli.finitePlaceEqFinrank a b) (hNeInProof : p ≠ (b, 0)) : a * p.1 + b * p.2 < a * b := by
  simp only [FieldOfModuli.finitePlaceEqFinrank, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
  obtain ⟨⟨_, hj⟩, hle⟩ := hp
  refine lt_of_le_of_ne hle fun heq => hNeInProof ?_
  have hdvd : a ∣ p.2 * b := by
    refine ⟨b - p.1, ?_⟩
    rw [Nat.mul_sub, ← heq, Nat.add_sub_cancel_left, mul_comm]
  have hj0 : p.2 = 0 := by
    by_contra h0
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (hab.dvd_of_dvd_mul_right hdvd)) (by omega)
  rw [hj0, mul_zero, add_zero] at heq
  have hi : p.1 = b := Nat.eq_of_mul_eq_mul_left (by omega) heq
  exact Prod.ext hi hj0

theorem valueNeZero_287 {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
    (hL : CardInjectiveSupportMonomialPrimes) {a b : ℕ} {c : ℕ × ℕ → k} {x y : F} {P : PlaceImpl k F}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a.Coprime b) (hIs : FieldOfModuli.CoeffConditionCondition F a b c x y P) :
    c (b, 0) ≠ 0 := by
  intro h0
  have hx0 : x ≠ 0 := by
    intro hx
    have := hIs.pole.1
    rw [hx, PlaceImpl.valuationEqWithZero] at this
    omega
  have hy0 : y ≠ 0 := by
    intro hy
    have := hIs.pole.2
    rw [hy, PlaceImpl.valuationEqWithZero] at this
    omega
  have heq : y ^ a + ∑ p ∈ FieldOfModuli.finitePlaceEqFinrank a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 = 0 := by
    have := hIs.eq
    simpa only [FieldOfModuli.finsuppEqAdd, map_add, map_sum, map_mul, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] using this
  have hS : P.oneLeFinrank (1 - ((a * b : ℕ) : ℤ))
      (∑ p ∈ FieldOfModuli.finitePlaceEqFinrank a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2) := by
    refine P.sumMembership hL.addValuationWithTop _ _ _ fun p hp => ?_
    by_cases hp0 : p = (b, 0)
    · subst hp0
      exact Or.inl (by simp [h0])
    have hlt := expBoundStrictBound (by omega) hab hp hp0
    have hxp : P.oneLeFinrank ((p.1 : ℤ) * -a) (x ^ p.1) :=
      Or.inr (le_of_eq (by rw [P.orderIdentity_3 hL.unfoldVAdd hx0, hIs.pole.1]))
    have hyp : P.oneLeFinrank ((p.2 : ℤ) * -b) (y ^ p.2) :=
      Or.inr (le_of_eq (by rw [P.orderIdentity_3 hL.unfoldVAdd hy0, hIs.pole.2]))
    refine P.leTransInProof ?_ (P.algebraMapInProof_3 hL.unfoldVAdd (P.algebraMapInProof_3 hL.unfoldVAdd (P.algebraMapInProof_4 hL.ratFunc _) hxp) hyp)
    have : ((a * p.1 + b * p.2 + 1 : ℕ) : ℤ) ≤ ((a * b : ℕ) : ℤ) := by exact_mod_cast hlt
    push_cast at this ⊢
    nlinarith
  have hya : P.valuationIdentity (y ^ a) = (a : ℤ) * -b := by rw [P.orderIdentity_3 hL.unfoldVAdd hy0, hIs.pole.2]
  have hneg : y ^ a = -∑ p ∈ FieldOfModuli.finitePlaceEqFinrank a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 :=
    eq_neg_of_add_eq_zero_left heq
  have hSneImpl : (∑ p ∈ FieldOfModuli.finitePlaceEqFinrank a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2) ≠ 0 := by
    intro hz
    rw [hz, neg_zero] at hneg
    exact pow_ne_zero a hy0 hneg
  have h1 := hS.resolve_left hSneImpl
  rw [← P.valuationIdentityIdentity_6 hL.unfoldVAdd, ← hneg, hya] at h1
  push_cast at h1
  nlinarith

theorem polynomialEqA_2 {k : Type} [Field k] {a b : ℕ} (c : ℕ × ℕ → k) :
    (polynomialInProof_37 1 (FieldOfModuli.finsuppEqAdd a b c)).Monic ∧ (polynomialInProof_37 1 (FieldOfModuli.finsuppEqAdd a b c)).natDegree = a := by
  have hexpImpl : polynomialInProof_37 1 (FieldOfModuli.finsuppEqAdd a b c) =
      X ^ a + ∑ p ∈ FieldOfModuli.finitePlaceEqFinrank a b, C (C (c p) * X ^ p.1) * X ^ p.2 := by
    simp [polynomialInProof_37, FieldOfModuli.finsuppEqAdd, Polynomial.algebraMap_apply, C_mul, C_pow]
  have hdegImpl : (∑ p ∈ FieldOfModuli.finitePlaceEqFinrank a b, C (C (c p) * X ^ p.1) * X ^ p.2).degree < (a : WithBot ℕ) := by
    rw [← mem_degreeLT]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [mem_degreeLT]
    simp only [FieldOfModuli.finitePlaceEqFinrank, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast hp.1.2)
  rw [hexpImpl]
  refine ⟨monic_X_pow_add hdegImpl, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem polynomialEqB {k : Type} [Field k] {a b : ℕ} (c : ℕ × ℕ → k) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hc : c (b, 0) ≠ 0) :
    (polynomialInProof_37 0 (MvPolynomial.C (c (b, 0))⁻¹ * FieldOfModuli.finsuppEqAdd a b c)).Monic ∧
      (polynomialInProof_37 0 (MvPolynomial.C (c (b, 0))⁻¹ * FieldOfModuli.finsuppEqAdd a b c)).natDegree = b := by
  have hmem : ((b, 0) : ℕ × ℕ) ∈ FieldOfModuli.finitePlaceEqFinrank a b := by
    simp only [FieldOfModuli.finitePlaceEqFinrank, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  set R : (Polynomial k)[X] := C X ^ a + ∑ p ∈ (FieldOfModuli.finitePlaceEqFinrank a b).erase (b, 0),
    C (C (c p)) * X ^ p.1 * C X ^ p.2 with hR
  have hexpImpl : polynomialInProof_37 0 (MvPolynomial.C (c (b, 0))⁻¹ * FieldOfModuli.finsuppEqAdd a b c) =
      X ^ b + C (C (c (b, 0))⁻¹) * R := by
    have h1 : polynomialInProof_37 0 (MvPolynomial.C (c (b, 0))⁻¹ * FieldOfModuli.finsuppEqAdd a b c) =
        C (C (c (b, 0))⁻¹) * (C X ^ a + ∑ p ∈ FieldOfModuli.finitePlaceEqFinrank a b,
          C (C (c p)) * X ^ p.1 * C X ^ p.2) := by
      simp [polynomialInProof_37, FieldOfModuli.finsuppEqAdd, Polynomial.algebraMap_apply]
    have hIntegrableGtMul : C (C (c (b, 0))⁻¹) * C (C (c (b, 0))) = (1 : (Polynomial k)[X]) := by
      rw [← C_mul, ← C_mul, inv_mul_cancel₀ hc, C_1, C_1]
    rw [h1, ← Finset.add_sum_erase _ _ hmem, hR]
    linear_combination (X : (Polynomial k)[X]) ^ b * hIntegrableGtMul
  have hDegreeLeMul : R.degree < (b : WithBot ℕ) := by
    rw [← mem_degreeLT, hR]
    refine add_mem ?_ (Submodule.sum_mem _ fun p hp => ?_)
    · rw [mem_degreeLT, ← C_pow]
      exact (degree_C_le).trans_lt (by exact_mod_cast hb)
    · rw [mem_degreeLT, mul_right_comm, ← C_pow, ← C_mul]
      have hNeInProof := Finset.ne_of_mem_erase hp
      have hp' := Finset.mem_of_mem_erase hp
      simp only [FieldOfModuli.finitePlaceEqFinrank, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp'
      have hi : p.1 < b := by
        obtain ⟨⟨hi, _⟩, hle⟩ := hp'
        by_contra hgeImpl
        have hpb : p.1 = b := by omega
        have hj : p.2 = 0 := by
          rw [hpb] at hle
          by_contra hj
          have : b ≤ b * p.2 := Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hj)
          nlinarith
        exact hNeInProof (Prod.ext hpb hj)
      exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast hi)
  have subfieldInvFun : (C (C (c (b, 0))⁻¹) * R).degree < (b : WithBot ℕ) := by
    rw [← mem_degreeLT, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (mem_degreeLT.mpr hDegreeLeMul)
  rw [hexpImpl]
  refine ⟨monic_X_pow_add subfieldInvFun, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

end Arithmetic.FunctionFieldCurves.FieldOfModuli.CoprimePoleTheory
