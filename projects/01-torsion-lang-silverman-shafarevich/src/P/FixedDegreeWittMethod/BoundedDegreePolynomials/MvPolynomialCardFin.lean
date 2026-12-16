import P.FixedDegreeWittMethod.BoundedDegreePolynomials.CardConditionEvalCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory

namespace CardConditionBoundedDegreeCondition_7

lemma mono (hB : MvPolynomialBoundedDegreeCondition) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  (hB σ σ g g' P P).1 h hP

lemma boundedDegreeMvPolynomial_54 (hB : MvPolynomialBoundedDegreeCondition) {σ : Type} (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (hB σ σ 0 0 0 0).2.2.1 i

lemma boundedDegree_71 (hB : MvPolynomialBoundedDegreeCondition) {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : Bounded g P) (hQ : Bounded g' Q) : Bounded (g + g') (P * Q) :=
  (hB σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

lemma boundedDegreePderiv (hB : MvPolynomialBoundedDegreeCondition) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded g P) (i : σ) : Bounded (2 * g) (pderiv i P) :=
  (hB σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

lemma boundedDegreeRename_9 (hB : MvPolynomialBoundedDegreeCondition) {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded g P) (f : σ → τ) : Bounded g (rename f P) :=
  (hB σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

lemma boundedDegreeMembership_8 (hB : MvPolynomialBoundedDegreeCondition) {σ τ : Type} {g : ℕ} (s : Finset τ)
    (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded g (f i)) :
    Bounded (g + s.card) (∑ i ∈ s, f i) :=
  ((hB σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

lemma addLePow_19 (g : ℕ) : 3 * g + 2 ≤ (g + 2) ^ 20 := by
  have h : (g + 2) ^ 2 ≤ (g + 2) ^ 20 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

end CardConditionBoundedDegreeCondition_7

open CardConditionBoundedDegreeCondition_7 in
theorem hcardKey : CardConditionBoundedDegreeCondition_7 := by
  intro hB s r D W T θ e t g φ _ _ P 𝓛 hS i
  obtain ⟨-, ⟨-, -, hρ⟩, hcard⟩ := hS
  have key := addLePow_19 g
  rcases i with ⟨i, _ | a⟩
  · exact mono hB (by omega) (boundedDegreeRename_9 hB (hρ i) _)
  · simp only [polynomialFractionRing, Option.elim]
    refine mono hB ?_ (boundedDegreeMembership_8 hB (g := 2 * g + (1 + 1)) _ _ fun l _ =>
      boundedDegree_71 hB (boundedDegreeRename_9 hB (boundedDegreePderiv hB (hρ i) _) _)
        (boundedDegree_71 hB (boundedDegreeMvPolynomial_54 hB _) (boundedDegreeMvPolynomial_54 hB _)))
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
