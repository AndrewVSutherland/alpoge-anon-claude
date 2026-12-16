module

public import P.EllipticGaloisImages.ModularPolynomials.ProdCoeSortProdEquivEq
public import P.EllipticGaloisImages.ModularPolynomials.ExistsIntegralClosureDiscriminant
public import P.EllipticGaloisImages.ModularPolynomials.NatDegreeEqPolynomial
public import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace UpperHalfPlaneMatrixGroupsTheory_2

theorem isIntegralEqEval (m k : ℕ) :
    ∃ P : ℂ[X], (∀ n, IsIntegral ℤ (P.coeff n)) ∧
      ∀ τ, (discriminantInProof_3 m τ).coeff k = P.eval (discriminantInProof_2 τ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨C ((1 : ℂ[X]).coeff k), fun n ↦ ?_, fun τ ↦ ?_⟩
    · rw [coeff_C, coeff_one]
      split_ifs <;> first | exact isIntegral_one | exact isIntegral_zero
    · simp [discriminantInProof_3, divisorsAntidiagonalBiUnion]
  have hprodImpl : ∀ τ, discriminantInProof_3 m τ =
      ((Finset.univ.val.map fun x : divisorsAntidiagonalBiUnion m ↦ discriminantInProof_2 (ofComplexInProof_2 x τ)).map
        fun t ↦ X - C t).prod := by
    intro τ
    rw [Multiset.map_map, discriminantInProof_3, ← Finset.prod_coe_sort]
    rfl
  have hcard : ∀ τ, Multiset.card (Finset.univ.val.map fun x : divisorsAntidiagonalBiUnion m ↦
      discriminantInProof_2 (ofComplexInProof_2 x τ)) = (divisorsAntidiagonalBiUnion m).card := by
    intro τ
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_coe]
  rcases lt_or_ge (divisorsAntidiagonalBiUnion m).card k with hk | hk
  · refine ⟨0, fun n ↦ by simpa using isIntegral_zero, fun τ ↦ ?_⟩
    rw [eval_zero, hprodImpl]
    apply coeff_eq_zero_of_natDegree_lt
    rwa [natDegree_multiset_prod_X_sub_C_eq_card, hcard]
  choose c hc using fun x : divisorsAntidiagonalBiUnion m ↦ existsIntegralClosureDiscriminant x.2
  have hF : ∀ γ : SL(2, ℤ), ∃ π : Equiv.Perm (divisorsAntidiagonalBiUnion m), ∀ (i : divisorsAntidiagonalBiUnion m) τ,
      discriminantInProof_2 (ofComplexInProof_2 i (γ • τ)) = discriminantInProof_2 (ofComplexInProof_2 (π i) τ) := by
    intro γ
    obtain ⟨e, he⟩ := ofComplexIdentity_2 m γ
    choose δ hδ using he
    exact ⟨e, fun i τ ↦ by rw [hδ i τ, discriminantIdentity]⟩
  obtain ⟨Q, -, -, hQ⟩ := natDegreeEqPolynomial_5 (⊤ : Ideal (integralClosure ℤ ℂ))
    (ι := divisorsAntidiagonalBiUnion m) (F := fun x τ ↦ discriminantInProof_2 (ofComplexInProof_2 x τ)) hm hF
    (fun _ _ ↦ Submodule.mem_top) hc ((divisorsAntidiagonalBiUnion m).card - k)
  refine ⟨C ((-1 : ℂ) ^ ((divisorsAntidiagonalBiUnion m).card - k)) * Q.map (algebraMap _ ℂ), fun n ↦ ?_,
    fun τ ↦ ?_⟩
  · rw [coeff_C_mul, coeff_map]
    exact (isIntegral_one.neg.pow _).mul (Q.coeff n).2
  · rw [hprodImpl, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact hk), hcard, eval_mul, eval_C,
      eval_map_algebraMap, ← hQ]

end UpperHalfPlaneMatrixGroupsTheory_2
