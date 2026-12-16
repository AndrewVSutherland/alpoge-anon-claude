import P.ArithmeticHyperbolicity.ModelsAndBlowups.Dominates

noncomputable section

open MvPolynomial

namespace Arithmetic.Hyperbolic.DualSubfieldTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def polynomialMvPolynomial_90 (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →ₗ[k] K where
  toFun := subalgebraMetric ξ t
  map_add' S S' := by simp [subalgebraMetric, Polynomial.eval₂_add]
  map_smul' a S := by
    rw [← algebraMap_smul (MvPolynomial (Fin n) k) a S]
    simp [subalgebraMetric, Algebra.smul_def]

theorem subalgebraMetricIdentity_7 (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    polynomialMvPolynomial_90 ξ t S = subalgebraMetric ξ t S := rfl

variable [Algebra k ℂ]

omit [Field K] [Algebra k K] in
theorem addIdentity_1024 (S S' : Polynomial (MvPolynomial (Fin n) k)) :
    polynomialMvPolynomial_8 (S + S') = polynomialMvPolynomial_8 S + polynomialMvPolynomial_8 S' := by
  simp [polynomialMvPolynomial_8]

omit [Field K] [Algebra k K] in
theorem algebraMapIdentity_439 (a : k) (S : Polynomial (MvPolynomial (Fin n) k)) :
    polynomialMvPolynomial_8 (a • S) = algebraMap k ℂ a • polynomialMvPolynomial_8 S := by
  ext q α
  simp [polynomialMvPolynomial_8, Polynomial.coeff_map, coeff_map, Algebra.smul_def]

omit [Field K] [Algebra k K] in
theorem polynomialIdentity_41 (c : ℂ) (Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    Polynomial.C (MvPolynomial.C c) * Q = c • Q := by
  ext q α
  simp

theorem comapEqValuation {r : ℕ} (ξ : Fin n → K) (t : K) (A : Set (Polynomial (MvPolynomial (Fin n) k)))
    (hA : A.Finite) (hinj : ∀ Q ∈ Submodule.span k A, subalgebraMetric ξ t Q = 0 → Q = 0)
    (S : Fin r → Polynomial (MvPolynomial (Fin n) ℂ))
    (hS : LinearIndependent ℂ S) (hspanImpl : ∀ i, S i ∈ Submodule.span ℂ (polynomialMvPolynomial_8 '' A)) :
    ∃ s : Fin r → K, LinearIndependent k s ∧ ∀ a, ∃ F ∈ A, s a = subalgebraMetric ξ t F := by
  classical
  obtain ⟨T, sumCondition_5, hIdealEqTop_3, hLinearIndependentIdentity_3⟩ := exists_linearIndependent k A
  have : Fintype T := (hA.subset sumCondition_5).fintype
  have hcx : ∀ F ∈ Submodule.span k T,
      polynomialMvPolynomial_8 F ∈ Submodule.span ℂ
        (Set.range fun x : T => polynomialMvPolynomial_8 (x : Polynomial (MvPolynomial (Fin n) k))) := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
    | zero => simp [polynomialMvPolynomial_8]
    | add x y _ _ hx hy => rw [addIdentity_1024]; exact add_mem hx hy
    | smul a x _ hx => rw [algebraMapIdentity_439]; exact Submodule.smul_mem _ _ hx
  have hle : Submodule.span ℂ (Set.range S) ≤
      Submodule.span ℂ
        (Set.range fun x : T => polynomialMvPolynomial_8 (x : Polynomial (MvPolynomial (Fin n) k))) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.span_le.2 ?_ (hspanImpl i)
    rintro _ ⟨F, hF, rfl⟩
    exact hcx F (hIdealEqTop_3 ▸ Submodule.subset_span hF)
  have hr : r ≤ Fintype.card T := by
    have h1 := finrank_span_eq_card hS
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun x : T =>
        polynomialMvPolynomial_8 (x : Polynomial (MvPolynomial (Fin n) k)))) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have h2 := Submodule.finrank_mono hle
    have h3 := finrank_range_le_card (R := ℂ)
      fun x : T => polynomialMvPolynomial_8 (x : Polynomial (MvPolynomial (Fin n) k))
    simp only [Fintype.card_fin] at h1
    rw [Set.finrank] at h3
    omega
  have hli : LinearIndependent k
      (polynomialMvPolynomial_90 ξ t ∘ (Subtype.val : T → Polynomial (MvPolynomial (Fin n) k))) := by
    refine hLinearIndependentIdentity_3.map ?_
    rw [Submodule.disjoint_def]
    intro Q hQ hkerImpl
    rw [Subtype.range_coe, hIdealEqTop_3] at hQ
    exact hinj Q hQ hkerImpl
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin r) (β := T) (by simpa using hr)
  exact ⟨fun a => subalgebraMetric ξ t (e a : Polynomial (MvPolynomial (Fin n) k)), hli.comp e e.injective,
    fun a => ⟨e a, sumCondition_5 (e a).2, rfl⟩⟩

end Arithmetic.Hyperbolic.DualSubfieldTheory
