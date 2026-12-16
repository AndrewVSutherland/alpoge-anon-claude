import P.FixedDegreeWittMethod.BoundedDegreePolynomials.CardConditionEvalCondition
import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)

namespace CardConditionBoundedDegreeCondition_3

variable {s r : ℕ} {φ : Type} (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r)

private theorem boundedDegree {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (h : a ≤ b)
    (hp : Bounded a p) : Bounded b p :=
  (boundedDegree_2 σ σ a b p 0).1 h hp

private theorem boundedDegreeMvPolynomial {σ : Type} (v : σ) : Bounded 1 (X v : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 1 1 0 0).2.2.1 v

private theorem boundedDegreeMvPolynomial_2 {σ : Type} : Bounded 1 (1 : MvPolynomial σ ℤ) := by
  have h := (boundedDegree_2 σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)
  simpa using h

private theorem boundedDegreeMvPolynomial_3 {σ : Type} : Bounded 1 (0 : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 1 1 0 0).2.1

private theorem boundedDegreeFieldIdentity (j : ℕ) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    Bounded 1 (P.fieldIdentity (polyInProof_6 (γ := 𝓛.γ)) j l k) := by
  unfold ShapeKindData.fieldIdentity
  split_ifs
  · exact boundedDegreeMvPolynomial _
  · exact boundedDegreeMvPolynomial_2
  · exact boundedDegreeMvPolynomial_3

private theorem boundedDegreePoly (j : ℕ) :
    Bounded ((s + r) * (1 + (s + r))) (polyInProof_7 (γ := 𝓛.γ) P j) := by
  have h := (boundedDegree_2 (𝓛.γ ⊕ ArithmeticFixedDegreeCarrier s r φ) (Fin (s + r)) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ((P.fieldIdentity (polyInProof_6 (γ := 𝓛.γ)) j).submatrix finSumFinEquiv.symm id)
    (fun i k => boundedDegreeFieldIdentity P 𝓛 j _ _)
  simpa [polyInProof_7, Fintype.card_fin] using h

private theorem boundedDegree_73 {g : ℕ} (sumAssocInProof : 𝓛.CardNatAbsCondition g) :
    Bounded (r * (2 * g + r)) (matrixMvPolynomial_7 (φ := φ) 𝓛) := by
  have hρ : ∀ i, Bounded g (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)) := fun i =>
    (boundedDegree_2 (𝓛.γ ⊕ (Fin s ⊕ Fin r)) ((𝓛.γ ⊕ Fin s) ⊕ Fin r) g g (𝓛.ρ i) 0).2.2.2.2.2.2.2.2.2.1 (sumAssocInProof.2.2 i) _
  have hd : ∀ i (k : Fin r), Bounded (2 * g)
      (pderiv (.inr k) (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i))) := fun i k =>
    (boundedDegree_2 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) Unit g g _ 0).2.2.2.2.2.2.2.2.1 (hρ i) _
  have hdetImpl := (boundedDegree_2 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) (Fin r) (2 * g) 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i k => pderiv (.inr k) (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)))
    (fun i k => hd i k)
  rw [Fintype.card_fin] at hdetImpl
  exact (boundedDegree_2 ((𝓛.γ ⊕ Fin s) ⊕ Fin r) (𝓛.γ ⊕ ArithmeticFixedDegreeCarrier s r φ) _ 1 _ 0).2.2.2.2.2.2.2.2.2.1 hdetImpl _

private theorem boundedDegreePoly_4 [Fintype φ] {D W T θ e t g : ℕ} (hsetImpl : CardCondition_19 D W T θ e t g P 𝓛)
    (i : ArithmeticFixedDegreeCarrier_2 s r φ) : Bounded ((g + 2) ^ 4) (polyInProof_4 P 𝓛 i) := by
  have hsr : s + r ≤ g := by have := hsetImpl.2.2; omega
  have h4 : (g + 2) * (g + 2) ≤ (g + 2) ^ 4 := by
    rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  rcases i with l | a | u | j | ⟨j, f, k⟩ | u
  · exact boundedDegree h1 (boundedDegreeMvPolynomial _)
  · exact boundedDegree h1 (boundedDegreeMvPolynomial _)
  · exact boundedDegree h1 (boundedDegreeMvPolynomial _)
  · refine boundedDegree ?_ (boundedDegreePoly P 𝓛 j)
    exact le_trans (Nat.mul_le_mul (by omega) (by omega)) h4
  · show Bounded _ (polyInProof_3 j f (k, k))
    simp only [polyInProof_3, le_refl, ↓reduceIte]
    exact boundedDegree h1 (boundedDegreeMvPolynomial _)
  · refine boundedDegree ?_ (boundedDegree_73 𝓛 hsetImpl.2.1)
    have hr : r ≤ g := by omega
    have : r * (2 * g + r) ≤ (g + 2) * (3 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
    have : (g + 2) * (3 * g + 2) ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul le_rfl (by nlinarith)
    have : (g + 2) * ((g + 2) * (g + 2)) ≤ (g + 2) ^ 4 := by
      have : (g + 2) ^ 3 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      calc (g + 2) * ((g + 2) * (g + 2)) = (g + 2) ^ 3 := by ring
        _ ≤ _ := this
    omega

variable [Fintype φ] {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : ArithmeticFixedDegreeCarrier s r φ → R)

private theorem derivationIdentity_58 (g : ℕ) :
    derivationInProof_2 c x (polynomialMvPolynomial_5 P 𝓛 g) = ∏ i, derivationInProof_2 c x (polyInProof_4 P 𝓛 i) ^ kindInProof g := by
  simp [polynomialMvPolynomial_5, map_prod, map_pow]

private theorem derivationIdentity_16 (g : ℕ) (k : ArithmeticFixedDegreeCarrier_2 s r φ → ℕ) (a : Poly 𝓛.γ s r φ) :
    derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g k a) =
      derivationInProof_2 c x a * ∏ i, derivationInProof_2 c x (polyInProof_4 P 𝓛 i) ^ (kindInProof g - k i) := by
  simp [basicOpenEqPresheaf, map_mul, map_prod, map_pow]

private theorem totalDegreeEqDerivation (hFE : ArithmeticFixedDegreeCondition_3) {g : ℕ}
    (hValuationIdentity : ∀ k a, Bounded ((g + 2) ^ 4) a → Bounded ((g + 2) ^ 20) (basicOpenEqPresheaf P 𝓛 g k a))
    (E : R) (hE : derivationInProof_2 c x (polynomialMvPolynomial_5 P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ)
    (ha : Bounded ((g + 2) ^ 4) a) :
    ∃ A : MvPolynomial (𝓛.γ ⊕ ArithmeticFixedDegreeCarrier s r φ) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧
      derivationInProof_2 c x a = E * derivationInProof_2 c x A := by
  have hEImpl : E * ∏ i, derivationInProof_2 c x (polyInProof_4 P 𝓛 i) ^ kindInProof g = 1 := by
    rw [← derivationIdentity_58, mul_comm]; exact hE
  have h := hFE R (ArithmeticFixedDegreeCarrier_2 s r φ) (fun i => derivationInProof_2 c x (polyInProof_4 P 𝓛 i)) (kindInProof g) 0 E
    (derivationInProof_2 c x a) (fun _ => Nat.zero_le _) hEImpl
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  refine ⟨basicOpenEqPresheaf P 𝓛 g 0 a, (hValuationIdentity 0 a ha).1, ?_⟩
  rw [derivationIdentity_16]
  simp only [Pi.zero_apply, Nat.sub_zero]
  exact h.symm

private theorem derivationEqMvPolynomial_3 [DecidableEq φ] (hFE : ArithmeticFixedDegreeCondition_3) {g : ℕ}
    (hValuationIdentity : ∀ k a, Bounded ((g + 2) ^ 4) a → Bounded ((g + 2) ^ 20) (basicOpenEqPresheaf P 𝓛 g k a))
    (E : R) (hE : derivationInProof_2 c x (polynomialMvPolynomial_5 P 𝓛 g) * E = 1) (i : ArithmeticFixedDegreeCarrier_2 s r φ) :
    ∃ a', derivationInProof_2 c x (polyInProof_4 P 𝓛 i) * a' = 1 ∧
      ∃ A : MvPolynomial (𝓛.γ ⊕ ArithmeticFixedDegreeCarrier s r φ) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧
        a' = E * derivationInProof_2 c x A := by
  have hEImpl : E * ∏ i, derivationInProof_2 c x (polyInProof_4 P 𝓛 i) ^ kindInProof g = 1 := by
    rw [← derivationIdentity_58, mul_comm]; exact hE
  have hk : ∀ i', derivativeEqHahnSeries i 1 i' ≤ kindInProof g := by
    intro i'
    have : 1 ≤ (g + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    unfold derivativeEqHahnSeries kindInProof
    split_ifs <;> omega
  have h := hFE R (ArithmeticFixedDegreeCarrier_2 s r φ) (fun i => derivationInProof_2 c x (polyInProof_4 P 𝓛 i)) (kindInProof g)
    (derivativeEqHahnSeries i 1) E 1 hk hEImpl
  have hprodImpl : ∏ i', derivationInProof_2 c x (polyInProof_4 P 𝓛 i') ^ derivativeEqHahnSeries i 1 i' = derivationInProof_2 c x (polyInProof_4 P 𝓛 i) := by
    rw [Finset.prod_eq_single i]
    · simp [derivativeEqHahnSeries]
    · intro b _ hb; simp [derivativeEqHahnSeries, hb]
    · simp
  rw [hprodImpl] at h
  refine ⟨E * derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g (derivativeEqHahnSeries i 1) 1), ?_,
    basicOpenEqPresheaf P 𝓛 g (derivativeEqHahnSeries i 1) 1, (hValuationIdentity _ 1 (boundedDegree (Nat.one_le_pow _ _ (by omega)) boundedDegreeMvPolynomial_2)).1, rfl⟩
  rw [derivationIdentity_16, map_one]
  linear_combination h

end CardConditionBoundedDegreeCondition_3

open CardConditionBoundedDegreeCondition_3 in
theorem keyDerivation : CardConditionBoundedDegreeCondition_3 := by
  intro hFE hLinearIndependentGt hJImpl s r D W T θ e t g φ _ _ P 𝓛 hsetImpl hValuationIdentity R _ c x E hE q q' z
  have key : ∀ i, q' (derivationInProof_2 c x (polyInProof_4 P 𝓛 i)) := fun i =>
    ⟨totalDegreeEqDerivation P 𝓛 c x hFE hValuationIdentity E hE _ (boundedDegreePoly_4 P 𝓛 hsetImpl i),
      derivationEqMvPolynomial_3 P 𝓛 c x hFE hValuationIdentity E hE i⟩
  have honeImpl : q' 1 := by
    have h1 : Bounded ((g + 2) ^ 4) (1 : Poly 𝓛.γ s r φ) :=
      boundedDegree (Nat.one_le_pow _ _ (by omega)) boundedDegreeMvPolynomial_2
    obtain ⟨A, hA, hA'⟩ := totalDegreeEqDerivation P 𝓛 c x hFE hValuationIdentity E hE 1 h1
    rw [map_one] at hA'
    exact ⟨⟨A, hA, hA'⟩, 1, mul_one 1, A, hA, hA'⟩
  refine ⟨⟨fun l => key (.inl l), fun a => ⟨key (.inr (.inl a)), ?_⟩, fun j =>
    ⟨?_, fun f i => key (.inr (.inr (.inr (.inr (.inl (j, f, i))))))⟩⟩, ?_⟩
  · cases a
    · show q' (derivationInProof_2 c x (size false))
      simp only [size, Bool.false_eq_true, ↓reduceIte, map_one]
      exact honeImpl
    · exact key (.inr (.inr (.inl ())))
  · rw [← (hLinearIndependentGt s r φ 𝓛.γ R P c x z (fun _ _ => rfl)).2 j]
    exact key (.inr (.inr (.inr (.inl j))))
  · show q' (eval (fun l => derivationInProof_2 c x (coordImpl l)) _)
    rw [hJImpl s r φ R 𝓛 c x]
    exact key (.inr (.inr (.inr (.inr (.inr ())))))

end Arithmetic.FixedDegree
