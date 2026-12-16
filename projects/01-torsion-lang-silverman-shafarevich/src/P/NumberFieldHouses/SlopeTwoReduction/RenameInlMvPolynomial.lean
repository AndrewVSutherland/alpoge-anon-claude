import P.NumberFieldHouses.SlopeTwoReduction.NumberFieldLogCondition2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework MvPolynomial NumberField modularFormCard

namespace CharZeroCondition

variable {F : Type} [Field F] [NumberField F]

theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ varLocalHeight x :=
  Real.log_nonneg (le_max_left _ _)

theorem valueEqZero_33 : varLocalHeight (0 : 𝓞 F) = 0 := by
  simp [varLocalHeight, house]

theorem valueEqZero_589 : varLocalHeight (-1 : 𝓞 F) = 0 := by
  have h : house (-1 : F) = 1 := by
    simpa using house_intCast (K := F) (-1)
  simp [varLocalHeight, h]

theorem renameEqZero_3 {R σ τ : Type} [CommSemiring R] {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ R) (a : τ →₀ ℕ) :
    (∃ b, (rename f P).coeff a = P.coeff b) ∨ (rename f P).coeff a = 0 := by
  by_cases h : ∃ b : σ →₀ ℕ, Finsupp.mapDomain f b = a
  · obtain ⟨b, rfl⟩ := h
    exact Or.inl ⟨b, coeff_rename_mapDomain f hf P b⟩
  · refine Or.inr (coeff_rename_eq_zero f P a fun b hb => (h ⟨b, hb⟩).elim)

theorem renameInl_3 {ι : Type} {k Q Q' : ℕ} {J : ℝ} (hk : 1 ≤ k) (hQ : Q' ≤ Q) (hJImpl : 0 < J)
    {s : ℕ} (P : MvPolynomial ι (𝓞 F)) (hP : TotalDegreeCoeffCondition k Q J P) :
    TotalDegreeCoeffCondition (arithmeticAllDegreesForm_12 k) Q' (2 * J) (rename (Sum.inl : ι → ArithmeticAllDegreesFormCarrier_2 ι s) P) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_rename_le _ _).trans (hP.1.trans ?_)
    unfold arithmeticAllDegreesForm_12
    nlinarith
  · have key : ∀ x : 𝓞 F, (Q : ℝ) * varLocalHeight x ≤ J → (Q' : ℝ) * varLocalHeight x ≤ 2 * J := fun x hx => by
      have : (Q' : ℝ) * varLocalHeight x ≤ Q * varLocalHeight x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (valueNonneg_7 x)
      linarith
    rcases renameEqZero_3 Sum.inl_injective P a with ⟨b, hb⟩ | hb
    · rw [hb]; exact key _ (hP.2 b)
    · rw [hb, valueEqZero_33]; linarith

theorem mvPolynomialIdentity_298 {σ : Type} (c : 𝓞 F) {x y w : σ} (hy : x ≠ y) (hw : x ≠ w) (a : σ →₀ ℕ) :
    (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = c ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = -1 ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = 0 := by
  classical
  have ecInProof_2 : (X y * X w : MvPolynomial σ (𝓞 F)) = monomial (Finsupp.single y 1 + Finsupp.single w 1) 1 := by
    simp [X, monomial_mul_monomial]
  rw [coeff_sub, coeff_C_mul, ecInProof_2, coeff_X, coeff_monomial]
  by_cases h1 : Finsupp.single x 1 = a
  · have h2 : ¬ Finsupp.single y 1 + Finsupp.single w 1 = a := by
      subst h1
      intro h
      have := congrArg (fun g : σ →₀ ℕ => g x) h
      simp [hy, hw] at this
    simp [h1, h2]
  · by_cases h2 : Finsupp.single y 1 + Finsupp.single w 1 = a <;> simp [h1, h2]

end CharZeroCondition

open CharZeroCondition in
theorem renameInlMvPolynomial : NumberFieldMvPolynomialCondition_57 := by
  intro F _ _ ι κ s k Q Q' J z ρ u U V m hk hQ hJImpl hρ hm i
  rcases i with i | j
  · refine ⟨renameInl_3 hk hQ hJImpl (ρ i) (hρ i).1, ?_⟩
    simp only [mvPolynomialInProof_129, Sum.elim_inl, eval_rename]
    exact (hρ i).2
  · refine ⟨⟨?_, fun a => ?_⟩, ?_⟩
    · simp only [mvPolynomialInProof_129, Sum.elim_inr]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        unfold arithmeticAllDegreesForm_12; nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X, totalDegree_X]
        unfold arithmeticAllDegreesForm_12; nlinarith
    · simp only [mvPolynomialInProof_129, Sum.elim_inr]
      rcases mvPolynomialIdentity_298 (m j) (x := (Sum.inl (u j) : ArithmeticAllDegreesFormCarrier_2 ι s))
          (y := Sum.inr (Sum.inl j)) (w := Sum.inr (Sum.inr j)) Sum.inl_ne_inr Sum.inl_ne_inr a
        with h | h | h
      · rw [h]; exact (hm j).2
      · rw [h, valueEqZero_589]; linarith
      · rw [h, valueEqZero_33]; linarith
    · simp [mvPolynomialInProof_129, elimInProof_25, (hm j).1]

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
