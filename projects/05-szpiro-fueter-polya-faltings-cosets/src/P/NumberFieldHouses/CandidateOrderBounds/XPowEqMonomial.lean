module
public import P.NumberFieldHouses.CandidateOrderBounds.MaxCandidateOrder

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Arithmetic.modularFormCard

namespace NumberFieldMvPolynomialCondition_56
variable {F : Type} [Field F] [NumberField F]

theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ varLocalHeight x := Real.log_nonneg (le_max_left _ _)

theorem mulLeAdd_3 (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    push_cast
    exact house_mul_le _ _
  unfold varLocalHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem houseCanonicalEmbeddingEq (x : 𝓞 F) : varLocalHeight (-x) = varLocalHeight x := by
  unfold varLocalHeight house
  push_cast
  rw [map_neg, norm_neg]

theorem arithmeticEqLog (n : ℤ) : varLocalHeight (n : 𝓞 F) = intLogHeight n := by
  have h : ((n : 𝓞 F) : F) = (n : F) := map_intCast (algebraMap (𝓞 F) F) n
  unfold varLocalHeight intLogHeight
  rw [h, house_intCast, Int.cast_abs]

theorem endInProof_5 : varLocalHeight (1 : 𝓞 F) = 0 := by
  have h := arithmeticEqLog (F := F) 1
  push_cast at h
  rw [h]
  simp [intLogHeight]

theorem valueEqZero_33 : varLocalHeight (0 : 𝓞 F) = 0 := by
  have h := arithmeticEqLog (F := F) 0
  push_cast at h
  rw [h]
  simp [intLogHeight]

theorem powLeMul (x : 𝓞 F) (n : ℕ) : varLocalHeight (x ^ n) ≤ n * varLocalHeight x := by
  induction n with
  | zero => simp [endInProof_5]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [mulLeAdd_3 (x ^ n) x]

theorem valueNonneg_15 (n : ℤ) : 0 ≤ intLogHeight n := Real.log_nonneg (le_max_left _ _)

section SubfieldWittVectorCondition
variable {R : Type} [CommRing R] {r : ℕ}

abbrev xPowEqMonomial (r : ℕ) : Fin 2 → IhCases r := ![IhCases.polynomialMvPolynomial_4, IhCases.valuationEqSubring]

theorem injectiveInProof_80 : Function.Injective (xPowEqMonomial r) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem renameIdentity_19 (G : MvPolynomial (Fin 2) R) : mvPolynomialIteratedPreimage R r G = rename (xPowEqMonomial r) G := by
  unfold mvPolynomialIteratedPreimage
  rw [rename_eq_aeval]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem coeffIdentity_317 (G : MvPolynomial (Fin 2) R) (c : IhCases r →₀ ℕ) :
    (mvPolynomialIteratedPreimage R r G).coeff c = 0 ∨ ∃ u, (mvPolynomialIteratedPreimage R r G).coeff c = G.coeff u := by
  rw [renameIdentity_19]
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (xPowEqMonomial r) = c
  · obtain ⟨u, rfl⟩ := h
    exact Or.inr ⟨u, coeff_rename_mapDomain _ injectiveInProof_80 G u⟩
  · exact Or.inl (coeff_rename_eq_zero _ G c fun u hu => absurd ⟨u, hu⟩ h)

theorem coeffEqZero_69 (G : MvPolynomial (Fin 2) R) (c : IhCases r →₀ ℕ) (x : IhCases r)
    (hx : x ∉ Set.range (xPowEqMonomial r)) (hc : c x ≠ 0) : (mvPolynomialIteratedPreimage R r G).coeff c = 0 := by
  rw [renameIdentity_19]
  refine coeff_rename_eq_zero _ G c fun u hu => ?_
  subst hu
  exact absurd (Finsupp.mapDomain_of_notMem_range u x hx) hc

theorem rangeNotMem_3 : (IhCases.sMemEval : IhCases r) ∉ Set.range (xPowEqMonomial r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp at hi

theorem rangeNotMem_5 : (IhCases.sumMemSubmodule_2 : IhCases r) ∉ Set.range (xPowEqMonomial r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp at hi

theorem mvPolynomialEqMonomial_2 {ι : Type} (s : Finset ι) (f : ι → IhCases r) (e : ι → ℕ) :
    ∏ j ∈ s, (X (f j) ^ e j : MvPolynomial (IhCases r) R) = monomial (∑ j ∈ s, Finsupp.single (f j) (e j)) 1 := by
  rw [monomial_sum_one]
  simp only [X_pow_eq_monomial]

end SubfieldWittVectorCondition

theorem coeffLeO {r : ℕ} (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, varLocalHeight (G.coeff c) ≤ o) (c : IhCases r →₀ ℕ) : varLocalHeight ((mvPolynomialIteratedPreimage (𝓞 F) r G).coeff c) ≤ o := by
  rcases coeffIdentity_317 G c with h | ⟨u, h⟩
  · rw [h, valueEqZero_33]
    exact ho
  · rw [h]
    exact hG u

theorem renameLeAdd_2 {r : ℕ} (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, varLocalHeight (G.coeff c) ≤ o) (α : 𝓞 F) (m : IhCases r →₀ ℕ) (x : IhCases r)
    (hx : x ∉ Set.range (xPowEqMonomial r)) (hm : m x ≠ 0) (c : IhCases r →₀ ℕ) :
    varLocalHeight ((C α * mvPolynomialIteratedPreimage (𝓞 F) r G - monomial m 1).coeff c) ≤ varLocalHeight α + o := by
  rw [coeff_sub, coeff_C_mul, coeff_monomial]
  split_ifs with h
  · subst h
    rw [coeffEqZero_69 G m x hx hm, mul_zero, zero_sub, houseCanonicalEmbeddingEq, endInProof_5]
    linarith [valueNonneg_7 α]
  · rw [sub_zero]
    linarith [mulLeAdd_3 α ((mvPolynomialIteratedPreimage (𝓞 F) r G).coeff c), coeffLeO G ho hG c]

end NumberFieldMvPolynomialCondition_56

open NumberFieldMvPolynomialCondition_56 in
theorem valueNonnegMatrix_2 : NumberFieldMvPolynomialCondition_56 := by
  intro F _ _ r K' G s₀ n₀ M o hr ho hG hs hn hM i c
  have hs1 : intLogHeight s₀ ≤ o := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    nlinarith [valueNonneg_15 s₀]
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [hNeBoundedDegree, Matrix.cons_val_zero]
    rw [← C_pow, X_pow_eq_monomial, ← pow_one (X IhCases.sMemEval), X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    refine (renameLeAdd_2 G ho hG _ _ IhCases.sMemEval rangeNotMem_3 ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · have := powLeMul (s₀ : 𝓞 F) r
      rw [arithmeticEqLog] at this
      linarith
  · simp only [hNeBoundedDegree, Matrix.cons_val_one]
    rw [mvPolynomialInProof_227, mvPolynomialEqMonomial_2, ← pow_one (X IhCases.sumMemSubmodule_2), X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    refine (renameLeAdd_2 G ho hG _ _ IhCases.sumMemSubmodule_2 rangeNotMem_5 ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · rw [arithmeticEqLog]
      linarith
  · simp only [hNeBoundedDegree, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [← pow_one (X IhCases.zeta), ← pow_one (X IhCases.beta), X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      one_mul, coeff_sub, coeff_monomial, coeff_C]
    split_ifs with h1 h2 h2
    · subst h1
      have := congrArg (fun m : IhCases r →₀ ℕ => m IhCases.zeta) h2
      simp at this
    · rw [sub_zero, endInProof_5]
      linarith
    · rw [zero_sub, houseCanonicalEmbeddingEq, arithmeticEqLog]
      linarith
    · rw [sub_zero, valueEqZero_33]
      linarith
  · simp only [hNeBoundedDegree, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    rw [mvPolynomialInProof_93, mvPolynomialEqMonomial_2, ← pow_one (X IhCases.lead), X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      one_mul, coeff_sub, coeff_monomial, coeff_monomial]
    split_ifs <;> simp only [sub_self, sub_zero, zero_sub, houseCanonicalEmbeddingEq, endInProof_5, valueEqZero_33] <;> linarith
  · simp only [hNeBoundedDegree, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    have haddImpl (p q : MvPolynomial (IhCases r) (𝓞 F)) : (p + q).coeff c = p.coeff c + q.coeff c := by simp
    rw [← pow_one (X IhCases.inlInr_9), ← pow_one (X IhCases.polynomialMvPolynomial_4), ← pow_one (X IhCases.inlInr_12),
      ← pow_one (X IhCases.valuationEqSubring), X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
      monomial_mul_monomial, monomial_mul_monomial, one_mul, coeff_sub, haddImpl, coeff_monomial, coeff_monomial, coeff_C]
    split_ifs with h1 h2 h3 h4 h5 h6Impl h7
    · have := congrArg (fun m : IhCases r →₀ ℕ => m IhCases.inlInr_9) (h1.trans h2.symm)
      simp at this
    · have := congrArg (fun m : IhCases r →₀ ℕ => m IhCases.inlInr_9) (h1.trans h2.symm)
      simp at this
    · have := congrArg (fun m : IhCases r →₀ ℕ => m IhCases.inlInr_9) (h1.trans h4.symm)
      simp at this
    · rw [add_zero, sub_zero, endInProof_5]
      linarith
    · have := congrArg (fun m : IhCases r →₀ ℕ => m IhCases.inlInr_12) (h5.trans h6Impl.symm)
      simp at this
    · rw [zero_add, sub_zero, endInProof_5]
      linarith
    · rw [add_zero, zero_sub, houseCanonicalEmbeddingEq, arithmeticEqLog]
      linarith
    · rw [add_zero, sub_zero, valueEqZero_33]
      linarith

end Arithmetic.BinaryForms
