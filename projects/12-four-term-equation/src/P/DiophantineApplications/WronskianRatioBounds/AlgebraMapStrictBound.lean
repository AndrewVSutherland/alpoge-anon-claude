import P.DiophantineApplications.FourTermFunctionFields.ZeroLeDrop

noncomputable section
namespace Arithmetic.FourTermFunctionFields.DropZeroLeTheory
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven Equiv

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F} {v : Valuation F Γ}
  {b : Fin 4 → F} {κ t : F}

section
variable {σ : Type} [SetLike σ F] [SubringClass σ F] {O : σ} (hD : ∀ g ∈ O, D g ∈ O) (hl : lam D b ∈ O)
  (ho : oneMemPow D b ∈ O) (hκ : κ ∈ O) (h7 : (7 : F)⁻¹ ∈ O) (hw : wt b ∈ O)
include hD hl ho hκ h7 hw in
omit [CharZero F] in
theorem idealMemAdjoin : polynomialMvPolynomial_6 D b ∈ O ∧ matrixInProof_9 D b κ ∈ O := by
  have a1 := hD _ hl
  have a2 := hD _ ho
  simp only [polynomialMvPolynomial_6, matrixInProof_9, ZcImpl, erImpl, div_eq_mul_inv]
  exact ⟨by vr, by vr⟩
end

omit [CharZero F] in
theorem vEqAlgebraicIndependent {R : Subalgebra K F} [CharZero K] (hD : ∀ g ∈ R, D g ∈ R) (hb : ∀ i, b i ∈ R ∧ (b i)⁻¹ ∈ R)
    (hκ : κ ∈ R) : (oneMemPow D b + κ) ^ 7 ∈ R ∧ arithmeticActionIdentity_3 D b κ ∈ R ∧ polynomialMvPolynomial_6 D b ∈ R ∧ matrixInProof_9 D b κ ∈ R := by
  have r : ∀ i j, b i / b j ∈ R := fun i j => div_eq_mul_inv (b i) _ ▸ mul_mem (hb i).1 (hb j).2
  have o : ∀ i j, subringIdentity D (b i / b j) ∈ R := fun i j => by
    rw [subringIdentity, div_eq_mul_inv (D _), inv_div]; exact mul_mem (hD _ (r i j)) (r j i)
  have a : (oneMemPow D b + κ) ^ 7 ∈ R := pow_mem (add_mem (o 0 1) hκ) 7
  refine ⟨a, ?_, idealMemAdjoin hD (o 1 3) (o 0 1) hκ (by simpa only [map_inv₀, map_ofNat] using R.algebraMap_mem (7 : K)⁻¹) ?_⟩
  · rw [arithmeticActionIdentity_3, div_eq_mul_inv (_ * _), inv_div]
    exact mul_mem (mul_mem (mul_mem (r 0 3) (r 1 3)) (r 3 2)) a
  · rw [wt, div_eq_mul_inv (_ ^ 2), ← inv_pow, inv_div]
    exact mul_mem (r 0 1) (mul_mem (pow_mem (r 1 3) 2) (pow_mem (r 3 2) 3))

variable (hvImpl : PlaceImpl K v) (ht : primrecSucc (v t) = 1) (hE : ∀ g ∈ v.valuationSubring, D g ∈ v.valuationSubring)
  (hb : ∀ i, b i ≠ 0) (hκ : κ ∈ v.valuationSubring)

include hE in
omit [CharZero F] in
theorem subringIdentityMemValuationSubring {g : F} (h : v g = 1) : subringIdentity D g ∈ v.valuationSubring := by
  rw [subringIdentity, div_eq_mul_inv]; exact mul_mem (hE g h.le) (subsemiringDepEqMul h)

include hvImpl ht hE hb hκ
omit [CharZero F] in
theorem oneBound_108 (h2 : v (b 2 / b 3) = 1) (h : ∀ i, primrecSucc (v (b i / b 3)) = 0 ∨ 7 ≤ primrecSucc (v (b i / b 3))) :
    v (arithmeticActionIdentity_3 D b κ) ≤ 1 := by
  have n := fun i => div_ne_zero (hb i) (hb 3)
  have p := fun i => valuationEqOne_2 (E := D) hvImpl ht hE (n i) (Int.toNat_of_nonneg (by have := h i; omega)).symm
  have le : ∀ i, v (b i / b 3) ≤ 1 := fun i => (primrecSuccIff_2 hvImpl).2 (by have := h i; omega)
  have e : oneMemPow D b = subringIdentity D (b 0 / b 3) - subringIdentity D (b 1 / b 3) := by
    rw [oneMemPow, subringIdentityIdentity_16 (hb 0) (hb 1), subringIdentityIdentity_16 (hb 0) (hb 3), subringIdentityIdentity_16 (hb 1) (hb 3)]; ring
  have a : v (t * (oneMemPow D b + κ)) ≤ 1 := by
    rw [e, mul_add, mul_sub]
    exact (add_mem (sub_mem (p 0).2.2.2.1 (p 1).2.2.2.1) (mul_mem (p 0).1.le hκ) : _ ∈ v.valuationSubring)
  have factorialBound : ∀ i, 7 ≤ primrecSucc (v (b i / b 3)) → v (b i / b 3) * v (oneMemPow D b + κ) ^ 7 ≤ 1 := fun i z => by
    rw [(p i).2.1]
    refine (mul_le_mul' (pow_le_pow_of_le_one zero_le' (p i).1.le (show 7 ≤ _ by omega)) le_rfl).trans ?_
    rw [← mul_pow, ← map_mul]
    exact pow_le_one₀ zero_le' a
  rw [arithmeticActionIdentity_3, map_mul, map_div₀ v (_ * _), map_mul, map_pow, h2, div_one]
  rcases h 0 with z0 | z0
  · rw [mul_assoc]
    refine mul_le_one' (le 0) ((h 1).elim (fun z1Impl => mul_le_one' (le 1) (pow_le_one₀ zero_le' ?_)) (factorialBound 1))
    rw [e]
    exact (add_mem (sub_mem (subringIdentityMemValuationSubring hE (oneIdentity_34 hvImpl (n 0) z0)) (subringIdentityMemValuationSubring hE (oneIdentity_34 hvImpl (n 1) z1Impl))) hκ :
      _ ∈ v.valuationSubring)
  · rw [mul_right_comm]
    exact mul_le_one' (factorialBound 0 z0) (le 1)

theorem algebraMapStrictBound_2 (h1 : v (b 1 / b 3) = 1) (h2 : v (b 2 / b 3) = 1)
    (h : primrecSucc (v (b 0 / b 1)) = 0 ∨ 7 ≤ primrecSucc (v (b 0 / b 1))) : v (matrixInProof_9 D b κ) ≤ 1 ∧
    (v (matrixInProof_9 D b κ) = 1 → primrecSucc (v (b 0 / b 1)) = 0 ∨ primrecSucc (v (b 0 / b 1)) = 8) ∧
    (primrecSucc (v (b 0 / b 1)) = 8 → v (lam D b) = 1 → (∃ c : K, v (b 1 / b 3 - algebraMap K F c) < 1) →
      v (ZcImpl D b 1 - erImpl D b κ - xNeZeroIsHomogeneousXNotMem D b) < v (xNeZeroIsHomogeneousXNotMem D b)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, primrecSucc (v (b 0 / b 1)) = m := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  have g0Impl := div_ne_zero (hb 0) (hb 1)
  have l : lam D b ∈ v.valuationSubring := subringIdentityMemValuationSubring hE h1
  have l' := hE _ l
  have valuationSubringMembership : (7 : F)⁻¹ ∈ v.valuationSubring := by simpa using valuationSubringMembership_3 hvImpl 7
  obtain ⟨a1, a2, a3⟩ := lead hvImpl ht hE g0Impl hm (X := ZcImpl D b 1 - erImpl D b κ) l
    (show lam D b ^ 2 - D (lam D b) - 12 * 7⁻¹ * lam D b * κ ∈ _ by vr)
    (show -(6 * 7⁻¹ * lam D b * κ ^ 2) ∈ _ by vr) (by simp only [ZcImpl, erImpl, oneMemPow]; ring) (by omega)
  have e : v (matrixInProof_9 D b κ) = v (b 0 / b 1 * (ZcImpl D b 1 - erImpl D b κ) ^ 4) := by
    rw [matrixInProof_9, wt, map_mul, map_mul, map_div₀ v (_ ^ 2), map_pow, map_pow v _ 3, h1, h2, map_mul]; simp
  rw [e, hm]
  refine ⟨a1, fun z => (Classical.em (m = 0)).imp (by omega) fun y => by have := a2 y z; omega, ?_⟩
  rintro modelInProof_4 l1 ⟨c, hc⟩
  obtain rfl : m = 8 := by omega
  refine (a3 rfl (.inl ?_)).1
  have d1 : v (D (b 1 / b 3 - algebraMap K F c)) = 1 := by
    rw [lam, subringIdentity, map_div₀, h1, div_one] at l1
    rwa [map_sub, D.map_algebraMap, sub_zero]
  generalize b 1 / b 3 - algebraMap K F c = s at hc d1
  have s0 : s ≠ 0 := fun z => by simp [z] at d1
  have t0 : t ≠ 0 := fun z => by simp [z, primrecSuccEqZero] at ht
  have starIdentitySubEqAddNeg := (primrecSuccIff_2 hvImpl).1 hc.le
  have s1 : primrecSucc (v s) = 1 := by
    have p : v (t * subringIdentity D s) ≤ 1 := (valuationEqOne_2 (E := D) hvImpl ht hE s0 (Int.toNat_of_nonneg starIdentitySubEqAddNeg).symm).2.2.2.1
    rw [subringIdentity, map_mul, map_div₀, d1, mul_one_div, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 s0)),
      powBoundInProof_53 hvImpl t0 s0, ht] at p
    have : primrecSucc (v s) ≠ 0 := fun z => hc.ne (oneIdentity_34 hvImpl s0 z)
    omega
  have f1 : v (b 0 / b 1 / s ^ 8) = 1 :=
    valuationEqOne_15 (pow_ne_zero 8 s0) (by rw [map_pow]; exact (valuationEqOne_2 (E := D) hvImpl s1 hE g0Impl hm).2.1)
  have c1 : ∀ n : ℕ, n ≠ 0 → v (n : F) = 1 := fun n z =>
    oneIdentity_34 hvImpl (Nat.cast_ne_zero.2 z) (by simpa using hvImpl.2 (n : K))
  have htFinrankBound : v (8 * D s) = 1 := by rw [map_mul, d1, mul_one]; simpa using c1 8 (by norm_num)
  have hValuationSubring_5 : v 56 = 1 := by simpa using c1 56 (by norm_num)
  have topIdentity_2 : v (s * subringIdentity D (b 0 / b 1)) = 1 := by
    have : s * subringIdentity D (b 0 / b 1) = 8 * D s + s * subringIdentity D (b 0 / b 1 / s ^ 8) := by
      rw [subringIdentityIdentity_16 g0Impl (pow_ne_zero 8 s0), subringIdentity, subringIdentity, D.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; field_simp; ring
    rw [this, Valuation.map_add_eq_of_lt_left, htFinrankBound]
    rw [htFinrankBound, map_mul]
    exact (drop rfl (subringIdentityMemValuationSubring hE f1)).trans_lt hc
  rw [show b 0 / b 1 * (lam D b * subringIdentity D (b 0 / b 1) ^ 2 / 56) ^ 4 =
    b 0 / b 1 / s ^ 8 * (lam D b * (s * subringIdentity D (b 0 / b 1)) ^ 2 / 56) ^ 4 by field_simp, map_mul, map_pow,
    map_div₀ v (_ * _), map_mul, map_pow, f1, l1, topIdentity_2, hValuationSubring_5]
  simp

end Arithmetic.FourTermFunctionFields.DropZeroLeTheory
