import P.NumberFieldHouses.CandidateOrderBounds.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.BinaryFormAbc.HfdefWittVector

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms
open ArithmeticProofFramework MvPolynomial NumberField Arithmetic.modularFormCard
open Arithmetic.BinaryForms.NumberFieldMvPolynomialCondition_56 (mulLeAdd_3 houseCanonicalEmbeddingEq endInProof_5 valueEqZero_33 powLeMul)
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

namespace NumberFieldMvPolynomialCondition_84

section Degree
variable {R : Type} [CommRing R]

abbrev xPowEqMonomial (r : ℕ) : Fin 2 → ArithmeticAllDegreesFormCarrier r := ![.inl 0, .inl 1]

theorem inrMvPolynomial (r : ℕ) (e : Fin (r ^ 2 + 1) → ℕ) :
    (∏ j, X (.inr j) ^ e j : MvPolynomial (ArithmeticAllDegreesFormCarrier r) R).IsHomogeneous (∑ j, e j) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem mvPolynomialBound_6 {σ : Type} (x y : σ) :
    (X x * X y : MvPolynomial σ R).totalDegree ≤ 2 :=
  ((isHomogeneous_X R x).mul (isHomogeneous_X R y)).totalDegree_le

theorem mvPolynomialLePow_7 {q r K : ℕ} (hr : 2 ≤ r) {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q)
    (s₀ n₀ M : R) (i : Fin 5) : (mvPolynomialInProof_33 r K G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K + 1 := by
  have hF : (rename (xPowEqMonomial r) G).totalDegree ≤ q :=
      (totalDegree_rename_le _ G).trans hG.totalDegree_le
  have hS := BinaryForms.PrimeCharPCondition_16.logBound_66 hr
  have hS' : ∑ j, (ex r j - 1) ≤ r ^ 4 :=
    (Finset.sum_le_sum fun j _ => Nat.sub_le (ex r j) 1).trans hS
  have hr4 : r + 1 ≤ r ^ 4 + 1 := by
    have : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
    omega
  have h2 : 2 ≤ r ^ 4 := le_trans hr (Nat.le_self_pow (by norm_num) r)
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [mvPolynomialInProof_33, Matrix.cons_val_zero]
    have hC : (C (s₀ ^ r) * rename (xPowEqMonomial r) G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
    have hB : (X (.inl 2) ^ r * X (.inl 3) : MvPolynomial (ArithmeticAllDegreesFormCarrier r) R).totalDegree ≤ r + 1 :=
      ((isHomogeneous_X_pow _ r).mul (isHomogeneous_X R _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (hC.trans (by omega)) (by omega))
  · simp only [mvPolynomialInProof_33, Matrix.cons_val_one]
    have hC : (C n₀ * rename (xPowEqMonomial r) G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
    have hP : ((∏ j, X (.inr j) ^ ex r j) * X (.inl 6) :
        MvPolynomial (ArithmeticAllDegreesFormCarrier r) R).totalDegree ≤
        ∑ j, ex r j + 1 :=
      ((inrMvPolynomial r _).mul (isHomogeneous_X R _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (hC.trans (by omega)) (by omega))
  · simp only [mvPolynomialInProof_33, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (mvPolynomialBound_6 _ _).trans (by omega)
    · exact (mvPolynomialBound_6 _ _).trans (by omega)
  · simp only [mvPolynomialInProof_33, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    have hL : (X (.inl 7) : MvPolynomial (ArithmeticAllDegreesFormCarrier r) R).totalDegree ≤ 1 :=
      (isHomogeneous_X R _).totalDegree_le
    have hP : (X (.inl 0) ^ K * ∏ j, X (.inr j) ^ (ex r j - 1) :
        MvPolynomial (ArithmeticAllDegreesFormCarrier r) R).totalDegree ≤
        K + ∑ j, (ex r j - 1) :=
      ((isHomogeneous_X_pow _ K).mul (inrMvPolynomial r _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  · simp only [mvPolynomialInProof_33, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (mvPolynomialBound_6 _ _).trans (by omega)
    · exact (mvPolynomialBound_6 _ _).trans (by omega)

end Degree

section MvPolynomialAlgebraicIndependent
variable {R : Type} [CommRing R] {r : ℕ}

theorem injectiveInProof_80 : Function.Injective (xPowEqMonomial r) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem renameIdentity_23 (G : MvPolynomial (Fin 2) R) (c : ArithmeticAllDegreesFormCarrier r →₀ ℕ) :
    (rename (xPowEqMonomial r) G).coeff c = 0 ∨ ∃ u, (rename (xPowEqMonomial r) G).coeff c =
        G.coeff u := by
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (xPowEqMonomial r) = c
  · obtain ⟨u, rfl⟩ := h
    exact Or.inr ⟨u, coeff_rename_mapDomain _ injectiveInProof_80 G u⟩
  · exact Or.inl (coeff_rename_eq_zero _ G c fun u hu => absurd ⟨u, hu⟩ h)

theorem renameEqZero (G : MvPolynomial (Fin 2) R) (c : ArithmeticAllDegreesFormCarrier r →₀ ℕ)
    (x : ArithmeticAllDegreesFormCarrier r)
    (hx : x ∉ Set.range (xPowEqMonomial r)) (hc : c x ≠ 0) :
        (rename (xPowEqMonomial r) G).coeff c = 0 := by
  refine coeff_rename_eq_zero _ G c fun u hu => ?_
  subst hu
  exact absurd (Finsupp.mapDomain_of_notMem_range u x hx) hc

theorem inlNotMemRange {k : Fin 10} (h0 : k ≠ 0) (h1 : k ≠ 1) :
    (.inl k : ArithmeticAllDegreesFormCarrier r) ∉ Set.range (xPowEqMonomial r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp_all

theorem mvPolynomialEqMonomial_8 {σ : Type} (x : σ) : (X x : MvPolynomial σ R) =
    monomial (Finsupp.single x 1) 1 := rfl

theorem mvPolynomialEqMonomial_10 {σ ι : Type} (s : Finset ι) (f : ι → σ) (e : ι → ℕ) :
    ∏ j ∈ s, (X (f j) ^ e j : MvPolynomial σ R) =
        monomial (∑ j ∈ s, Finsupp.single (f j) (e j)) 1 := by
  rw [monomial_sum_one]
  simp only [X_pow_eq_monomial]

end MvPolynomialAlgebraicIndependent

section Coeff
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem renameLeAdd_2 (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, varLocalHeight (G.coeff c) ≤ o) (α : 𝓞 F) (m : ArithmeticAllDegreesFormCarrier r →₀ ℕ) (x : ArithmeticAllDegreesFormCarrier r)
    (hx : x ∉ Set.range (xPowEqMonomial r)) (hm : m x ≠ 0) (c : ArithmeticAllDegreesFormCarrier r →₀ ℕ) :
    varLocalHeight ((C α * rename (xPowEqMonomial r) G - monomial m 1).coeff c) ≤ varLocalHeight α + o := by
  rw [coeff_sub, coeff_C_mul, coeff_monomial]
  split_ifs with h
  · subst h
    rw [renameEqZero G m x hx hm, mul_zero, zero_sub, houseCanonicalEmbeddingEq, endInProof_5]
    linarith [valueNonneg_7 α]
  · rw [sub_zero]
    refine (mulLeAdd_3 _ _).trans (add_le_add le_rfl ?_)
    rcases renameIdentity_23 G c with h | ⟨u, h⟩
    · rw [h, valueEqZero_33]
      exact ho
    · rw [h]
      exact hG u

theorem monomialNonpos (m₁ m₂ c : ArithmeticAllDegreesFormCarrier r →₀ ℕ) :
    varLocalHeight ((monomial m₁ 1 - monomial m₂ 1 : MvPolynomial (ArithmeticAllDegreesFormCarrier r) (𝓞 F)).coeff c) ≤ 0 := by
  rw [coeff_sub, coeff_monomial, coeff_monomial]
  split_ifs <;> simp [endInProof_5, valueEqZero_33, houseCanonicalEmbeddingEq]

theorem monomialBound {m₁ m₂ : ArithmeticAllDegreesFormCarrier r →₀ ℕ} (h₁₂ : m₁ ≠ m₂) (h₁ : m₁ ≠ 0)
    (h₂ : m₂ ≠ 0)
    (k : 𝓞 F) (c : ArithmeticAllDegreesFormCarrier r →₀ ℕ) :
    varLocalHeight ((monomial m₁ 1 + monomial m₂ 1 - C k : MvPolynomial (ArithmeticAllDegreesFormCarrier r) (𝓞 F)).coeff c) ≤
             varLocalHeight k := by
  have hk := valueNonneg_7 k
  have haddImpl (p p' : MvPolynomial (ArithmeticAllDegreesFormCarrier r) (𝓞 F)) : (p + p').coeff c =
      p.coeff c + p'.coeff c := by simp
  rw [coeff_sub, haddImpl, coeff_monomial, coeff_monomial, coeff_C]
  split_ifs <;> subst_vars <;> simp_all [endInProof_5, valueEqZero_33, houseCanonicalEmbeddingEq]

theorem mvPolynomialBound_23 {x y z w : ArithmeticAllDegreesFormCarrier r} (hz : x ≠ z) (hw : x ≠ w) (k : 𝓞 F)
    (c : ArithmeticAllDegreesFormCarrier r →₀ ℕ) :
    varLocalHeight ((X x * X y + X z * X w - C k : MvPolynomial (ArithmeticAllDegreesFormCarrier r) (𝓞 F)).coeff c) ≤ varLocalHeight k := by
  simp only [mvPolynomialEqMonomial_8, monomial_mul_monomial, one_mul]
  refine monomialBound (fun h => ?_) (fun h => ?_) (fun h => ?_) k c
  · have := congrArg (· x) h
    simp [Finsupp.single_apply, hz, hw] at this
  · have := congrArg (· x) h
    simp [Finsupp.single_apply] at this
  · have := congrArg (· z) h
    simp [Finsupp.single_apply] at this

end Coeff

end NumberFieldMvPolynomialCondition_84

open NumberFieldMvPolynomialCondition_84 in
theorem systemInProof_3 : NumberFieldMvPolynomialCondition_84 := by
  intro F _ _ q r K G s₀ n₀ M o hr hG ho hG' hs hn hM i
  refine ⟨mvPolynomialLePow_7 hr hG s₀ n₀ M i, fun c => ?_⟩
  have hs1 : varLocalHeight s₀ ≤ o := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [valueNonneg_7 s₀]
  have hsr : varLocalHeight (s₀ ^ r) ≤ o := (powLeMul s₀ r).trans hs
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [mvPolynomialInProof_33, Matrix.cons_val_zero]
    rw [← pow_one (X (Sum.inl 3 : ArithmeticAllDegreesFormCarrier r)), X_pow_eq_monomial, X_pow_eq_monomial,
        monomial_mul_monomial, one_mul]
    refine (renameLeAdd_2 G ho hG' _ _ (Sum.inl 3)
        (inlNotMemRange (by decide) (by decide)) ?_ c).trans ?_
    · simp
    · linarith
  · simp only [mvPolynomialInProof_33, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mvPolynomialEqMonomial_10, ← pow_one (X (Sum.inl 6 : ArithmeticAllDegreesFormCarrier r)), X_pow_eq_monomial,
      monomial_mul_monomial, one_mul]
    refine (renameLeAdd_2 G ho hG' _ _ (Sum.inl 6)
        (inlNotMemRange (by decide) (by decide)) ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · linarith
  · simp only [mvPolynomialInProof_33, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine (mvPolynomialBound_23 (by simp) (by simp) s₀ c).trans ?_
    linarith
  · simp only [mvPolynomialInProof_33, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    rw [mvPolynomialEqMonomial_10, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
        mvPolynomialEqMonomial_8]
    exact (monomialNonpos _ _ c).trans (by linarith)
  · simp only [mvPolynomialInProof_33, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    refine (mvPolynomialBound_23 (by simp) (by simp) M c).trans ?_
    linarith

end Arithmetic.AllDegreesForm.BinaryForms
