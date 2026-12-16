import P.FixedDegreeWittMethod.BoundedDegreePolynomials.CardConditionEvalCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm SumAssocPolyTheory

namespace CardConditionBoundedDegreeCondition_5

variable {σ : Type}

theorem boundedDegree (hL : MvPolynomialBoundedDegreeCondition) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  (hL σ σ g g' P 0).1 h hP

theorem boundedDegreeMvPolynomial (hL : MvPolynomialBoundedDegreeCondition) (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem boundedDegree_3 (hL : MvPolynomialBoundedDegreeCondition) {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P)
    (hQ : Bounded g' Q) : Bounded (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, hmul, -⟩ := hL σ σ g g' P Q
  exact hmul hP hQ

theorem boundedDegree_4 (hL : MvPolynomialBoundedDegreeCondition) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (k : ℕ) :
    Bounded (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, hpowImpl, -⟩ := hL σ σ g 0 P 0
  exact hpowImpl hP k

theorem boundedDegreeMembership_3 {τ : Type} (hL : MvPolynomialBoundedDegreeCondition) (t : Finset τ) (F : τ → MvPolynomial σ ℤ)
    {n : ℕ} (ht : t.card ≤ n) (hF : ∀ i ∈ t, Bounded 1 (F i)) : Bounded n (∏ i ∈ t, F i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hspImpl, -⟩ := hL σ τ 1 1 0 0
  have h := (hspImpl t F hF).2
  rw [mul_one] at h
  exact boundedDegree hL ht h

theorem logBound_6 {s r D T y g : ℕ} (h : s + r + D + T ≤ g) :
    D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ (g + 2) ^ 4 := by
  have hT : T - 2 * y - 1 ≤ T := by omega
  calc D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ D * (s + r) + T * (s + r) := by gcongr
    _ = (D + T) * (s + r) := by ring
    _ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)

end CardConditionBoundedDegreeCondition_5

open CardConditionBoundedDegreeCondition_5 in
theorem boundedDegreeCoord : CardConditionBoundedDegreeCondition_5 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f
  obtain ⟨-, -, hg⟩ := hS
  have hc : Bounded (s + r) (∏ l, coordImpl (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) l) :=
    boundedDegreeMembership_3 hL Finset.univ _ (by simp) fun l _ => boundedDegreeMvPolynomial hL _
  have hd : Bounded (s + r)
      (∏ i : Fin (s + r) with j.val ≤ i.val, polyInProof_3 (γ := 𝓛.γ) (s := s) (r := r) j f (i, i)) :=
    boundedDegreeMembership_3 hL _ _ ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)) fun i _ => by
      simp only [polyInProof_3, le_refl, ↓reduceIte]
      exact boundedDegreeMvPolynomial hL _
  unfold polyInProof_10
  exact boundedDegree hL (logBound_6 (s := s) (r := r) (D := D) (T := T) (y := P.y j) (by omega))
    (boundedDegree_3 hL (boundedDegree_4 hL hc D) (boundedDegree_4 hL hd _))

end Arithmetic.FixedDegree
