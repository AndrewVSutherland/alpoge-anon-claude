import P.FixedDegreeWittMethod.BoundedDegreePolynomials.CardConditionEvalCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory

namespace CardConditionBoundedDegreeCondition_4

variable {σ : Type}

private lemma mono (hL : MvPolynomialBoundedDegreeCondition) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  (hL σ σ g g' P P).1 h hP

private lemma boundedDegreeMvPolynomial_50 (hL : MvPolynomialBoundedDegreeCondition) (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

private lemma boundedDegreeMvPolynomial_61 (hL : MvPolynomialBoundedDegreeCondition) (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g 0 0 0).2.1

private lemma boundedDegreeMvPolynomial_63 (hL : MvPolynomialBoundedDegreeCondition) (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private lemma boundedDegreeMvPolynomial_52 (hL : MvPolynomialBoundedDegreeCondition) (i : σ) (k : ℕ) :
    Bounded k ((X i : MvPolynomial σ ℤ) ^ k) := by
  simpa using (hL σ σ 1 0 (X i) 0).2.2.2.2.2.2.2.1 (boundedDegreeMvPolynomial_50 hL i) k

private lemma boundedDegreeMvPolynomial_56 (hL : MvPolynomialBoundedDegreeCondition) (i i' : σ) (k : ℕ) :
    Bounded (1 + k) ((X i : MvPolynomial σ ℤ) * X i' ^ k) :=
  (hL σ σ 1 k (X i) (X i' ^ k)).2.2.2.2.2.2.1 (boundedDegreeMvPolynomial_50 hL i) (boundedDegreeMvPolynomial_52 hL i' k)

end CardConditionBoundedDegreeCondition_4

open CardConditionBoundedDegreeCondition_4 in
theorem shapeNatAbs : CardConditionBoundedDegreeCondition_4 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 h
  obtain ⟨hN, -, hg⟩ := h
  have hW : ∀ f l, ((P.shape f).e l).natAbs ≤ g := fun f l =>
    ((hN.2.2.2.1 f).1 l).trans (by omega)
  have h4 : g + 2 ≤ (g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hX : ∀ i, Bounded ((g + 2) ^ 4) (X i : Poly 𝓛.γ s r φ) := fun i =>
    mono hL (by omega) (boundedDegreeMvPolynomial_50 hL i)
  have h0 : Bounded ((g + 2) ^ 4) (0 : Poly 𝓛.γ s r φ) := boundedDegreeMvPolynomial_61 hL _
  refine ⟨fun l => hX _, fun l k => hX _, fun a => hX _, fun a => ?_, fun j f q => ?_,
    fun j f i => ?_, fun f l => ?_, fun f l => ?_, fun f => ?_⟩
  · unfold size
    split_ifs
    · exact hX _
    · exact boundedDegreeMvPolynomial_63 hL _
  · unfold polyInProof_3
    split_ifs
    · exact hX _
    · exact h0
  · unfold polyInProof_2
    split_ifs
    · exact hX _
    · exact h0
  · unfold polyInProof_9 coordImpl valuationIdentity_2
    have := hW f l
    exact mono hL (by omega) (boundedDegreeMvPolynomial_56 hL _ _ _)
  · unfold polyInProof_11 valuationIdentity_2
    have := hW f l
    exact mono hL (by split_ifs <;> omega) (boundedDegreeMvPolynomial_52 hL _ _)
  · unfold polyInProof_8 coordImpl
    exact mono hL (by split_ifs <;> omega) (boundedDegreeMvPolynomial_52 hL _ _)

end Arithmetic.FixedDegree
