import P.NumberFieldAbc.DenominatorBounds.IterateIterateSuccApply
import P.NumberFieldAbc.DenominatorBounds.MvPolynomial
import P.NumberFieldAbc.DenominatorBounds.BoundedDegree
import P.NumberFieldAbc.DenominatorBounds.SupportNatAbs

section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open MvPolynomial Arithmetic.V.DegreeOneTransfer Arithmetic.V.DegreeOneTransfer.SubstitutionMonTheory
open SizeCalculus.PolynomialMvPolynomialCondition_5 (boundedDegree_6 boundedDegree_3 boundedDegree)
open HeightBounds.MvPolynomialIsHomogeneousCondition_11 (boundedDegreeRename boundedDegree_5)

namespace FiniteOfDegreeEqTotalDegreeTheory

abbrev DegreeCarrier (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

instance {σ : Type} [Finite σ] (κ : ℕ) : Finite (DegreeCarrier σ κ) :=
    (Finsupp.finite_of_degree_eq κ).to_subtype

noncomputable instance {σ : Type} [Finite σ] (κ : ℕ) : Fintype (DegreeCarrier σ κ) :=
    Fintype.ofFinite _

theorem cardBound_61 (σ : Type) [Fintype σ] (κ : ℕ) :
    Fintype.card (DegreeCarrier σ κ) ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  have h := Fintype.card_le_of_injective
    (fun b : DegreeCarrier σ κ => fun s : σ =>
      (⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩ : Fin (κ + 1)))
    (fun b b' h => Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s)))
  simpa [Fintype.card_fun, Fintype.card_fin] using h

theorem boundedDegreeDegree {τ : Type} (s : τ →₀ ℕ) : Bounded s.degree (monomial s (1 : ℤ)) := by
  classical
  refine ⟨(totalDegree_monomial s one_ne_zero).trans_le (le_of_eq rfl), ?_⟩
  simpa [support_monomial] using Nat.one_le_two_pow

theorem boundedDegreeMvPolynomial {τ : Type} (i : τ) : Bounded 1 (X i : MvPolynomial τ ℤ) := by
  have h := boundedDegreeDegree (Finsupp.single i 1)
  rw [Finsupp.degree_single] at h
  exact h

theorem boundedDegree_21 {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded g P)
    (hQ : Bounded g Q) :
    Bounded (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact boundedDegree_6 hP (boundedDegree_5 hQ)

theorem boundedDegreeDen {γ α β σ μ : Type} (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) (a E g : ℕ) (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (hden : Bounded g den)
    (hnum : ∀ l, Bounded g (num l)) (ha : a ≤ g) (hE : E ≤ g) (hmonImpl : ∀ i, (mon i).degree ≤ g)
    (q : β ⊕ Bool ⊕ μ × μ) : Bounded (2 * g + 4) (mvPolynomialInProof_71 den num e u a E mon q) := by
  rcases q with l | b | ⟨b, i⟩
  · simp only [mvPolynomialInProof_71]
    exact boundedDegree (by omega) (boundedDegree_21 (boundedDegree_3 (boundedDegreeRename _ hden) (boundedDegreeMvPolynomial _))
      (boundedDegree (by omega) (boundedDegreeRename _ (hnum l))))
  · cases b
    · simp only [mvPolynomialInProof_71]
      exact boundedDegree (by omega) (boundedDegree_21 (boundedDegree (by omega : 1 ≤ 1 + g) (boundedDegreeMvPolynomial _))
        (boundedDegree_3 (boundedDegreeMvPolynomial _) (boundedDegreeRename _ hden)))
    · simp only [mvPolynomialInProof_71]
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      have hm := boundedDegreeDegree ((Finsupp.single
          (Sum.inr (Sum.inl (Sum.inl u)) : γ ⊕ ArithmeticCarrier_2 α β μ) a) +
        Finsupp.single (Sum.inr (Sum.inr (Sum.inl 1))) E)
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hm
      exact boundedDegree (by omega) (boundedDegree_21
          (boundedDegree (by omega : 1 ≤ 2 * g + 3) (boundedDegreeMvPolynomial _))
        (boundedDegree (by omega : a + E ≤ 2 * g + 3) hm))
  · simp only [mvPolynomialInProof_71]
    have h1 := boundedDegree_3 (boundedDegreeMvPolynomial (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) :
        γ ⊕ ArithmeticCarrier_2 α β μ))
      (boundedDegreeRename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (boundedDegreeDegree (mon i)))
    have h2 := boundedDegree_3 (boundedDegreeMvPolynomial (Sum.inr (Sum.inr (Sum.inl 3)) : γ ⊕ ArithmeticCarrier_2 α β μ))
      (boundedDegreeMvPolynomial (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ ArithmeticCarrier_2 α β μ))
    have h3 := boundedDegree_6 (boundedDegree (by have := hmonImpl i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (boundedDegree (by omega : 1 + 1 ≤ g + 1) h2)
    exact boundedDegree (by omega) (boundedDegree_21
        (boundedDegree (by omega : 1 ≤ g + 1 + 1) (boundedDegreeMvPolynomial _)) h3)

section CoeffCondition
variable {G : ℕ → ℕ} {b i j x y : ℕ}

end CoeffCondition

end FiniteOfDegreeEqTotalDegreeTheory

end Arithmetic.V.EffectiveForm.ModelProximityRelations
