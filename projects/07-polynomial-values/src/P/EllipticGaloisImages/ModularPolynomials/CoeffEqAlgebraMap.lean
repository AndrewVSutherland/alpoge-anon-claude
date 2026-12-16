module

public import P.EllipticGaloisImages.ModularPolynomials.ProdCoeSortProdEquivEq
public import P.EllipticGaloisImages.ModularPolynomials.SumMemDiscriminant
public import P.EllipticGaloisImages.ModularPolynomials.NatDegreeEqPolynomial
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace UpperHalfPlaneMatrixGroupsTheory_2

private def subalgebraInProof_220 : Subalgebra ℚ (ℍ → ℂ) :=
  (Polynomial.aeval (R := ℚ) (discriminantInProof_2 : ℍ → ℂ)).range

private theorem subalgebraIffAlgebraMap_3 {f : ℍ → ℂ} :
    f ∈ subalgebraInProof_220 ↔ ∃ P : ℚ[X], ∀ τ, f τ = (P.map (algebraMap ℚ ℂ)).eval (discriminantInProof_2 τ) := by
  refine ⟨fun ⟨P, hP⟩ ↦ ⟨P, fun τ ↦ ?_⟩, fun ⟨P, hP⟩ ↦ ⟨P, funext fun τ ↦ ?_⟩⟩
  · rw [← hP, eval_map_algebraMap]
    exact (aeval_algHom_apply (Pi.evalAlgHom ℚ (fun _ : ℍ ↦ ℂ) τ) discriminantInProof_2 P).symm
  · rw [hP, eval_map_algebraMap]
    exact (aeval_algHom_apply (Pi.evalAlgHom ℚ (fun _ : ℍ ↦ ℂ) τ) discriminantInProof_2 P).symm

private def submonoidEnd_11 (m : ℕ) (x : divisorsAntidiagonalBiUnion m) : ℍ → ℂ := fun τ ↦ discriminantInProof_2 (ofComplexInProof_2 x τ)

private theorem mvPolynomialIdentity_471 (m : ℕ) (p : MvPolynomial (divisorsAntidiagonalBiUnion m) ℚ) (τ : ℍ) :
    MvPolynomial.aeval (submonoidEnd_11 m) p τ = MvPolynomial.aeval (fun x ↦ submonoidEnd_11 m x τ) p :=
  MvPolynomial.comp_aeval_apply (f := submonoidEnd_11 m) (Pi.evalAlgHom ℚ (fun _ : ℍ ↦ ℂ) τ) p

private theorem mvPolynomialMemSubalgebra_4 (m r : ℕ) :
    MvPolynomial.aeval (submonoidEnd_11 m) (MvPolynomial.psum (divisorsAntidiagonalBiUnion m) ℚ r) ∈ subalgebraInProof_220 := by
  have hfunImpl : MvPolynomial.aeval (submonoidEnd_11 m) (MvPolynomial.psum (divisorsAntidiagonalBiUnion m) ℚ r) =
      fun τ ↦ ∑ x ∈ divisorsAntidiagonalBiUnion m, discriminantInProof_2 (ofComplexInProof_2 x τ) ^ r := by
    funext τ
    rw [mvPolynomialIdentity_471, ← Finset.sum_coe_sort (divisorsAntidiagonalBiUnion m)]
    simp [MvPolynomial.psum, submonoidEnd_11]
  rw [hfunImpl]
  obtain ⟨c, hc⟩ := sumMemDiscriminant m r
  have hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
      ∑ x ∈ divisorsAntidiagonalBiUnion m, discriminantInProof_2 (ofComplexInProof_2 x (γ • τ)) ^ r =
        ∑ x ∈ divisorsAntidiagonalBiUnion m, discriminantInProof_2 (ofComplexInProof_2 x τ) ^ r := by
    intro γ τ
    obtain ⟨e, he⟩ := ofComplexIdentity_2 m γ
    rw [← Finset.sum_coe_sort (divisorsAntidiagonalBiUnion m), ← Finset.sum_coe_sort (divisorsAntidiagonalBiUnion m)]
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    obtain ⟨δ, hδ⟩ := he x
    rw [hδ, discriminantIdentity]
  obtain ⟨P, -, -, hP⟩ :=
    natDegreeEqPolynomial_2 (⊤ : Ideal ℤ) one_pos hinv (fun _ ↦ Submodule.mem_top) hc
  refine subalgebraIffAlgebraMap_3.mpr ⟨P.map (algebraMap ℤ ℚ), fun τ ↦ (hP τ).trans ?_⟩
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, eval_map_algebraMap]

private theorem mvPolynomialMemSubalgebra_2 (m k : ℕ) :
    MvPolynomial.aeval (submonoidEnd_11 m) (MvPolynomial.esymm (divisorsAntidiagonalBiUnion m) ℚ k) ∈ subalgebraInProof_220 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [subalgebraInProof_220.one_mem]
  have h := congrArg (MvPolynomial.aeval (submonoidEnd_11 m))
    (MvPolynomial.mul_esymm_eq_sum (divisorsAntidiagonalBiUnion m) ℚ k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at h
  have hmem : (k : ℍ → ℂ) *
      MvPolynomial.aeval (submonoidEnd_11 m) (MvPolynomial.esymm (divisorsAntidiagonalBiUnion m) ℚ k) ∈ subalgebraInProof_220 := by
    rw [h]
    refine mul_mem (pow_mem (neg_mem (one_mem _)) _) (sum_mem fun a ha ↦ ?_)
    exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (ih _ (Finset.mem_filter.mp ha).2))
      (mvPolynomialMemSubalgebra_4 m a.2)
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ] at hmem
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  simpa [smul_smul, inv_mul_cancel₀ hk'] using subalgebraInProof_220.smul_mem hmem (k : ℚ)⁻¹

theorem coeffEqAlgebraMap_2 (m k : ℕ) :
    ∃ P : ℚ[X], ∀ τ,
      (discriminantInProof_3 m τ).coeff k = (P.map (algebraMap ℚ ℂ)).eval (discriminantInProof_2 τ) := by
  refine subalgebraIffAlgebraMap_3 (f := fun τ ↦ (discriminantInProof_3 m τ).coeff k) |>.mp ?_
  rcases le_or_gt k (divisorsAntidiagonalBiUnion m).card with hk | hk
  · have h : (fun τ ↦ (discriminantInProof_3 m τ).coeff k) = (-1) ^ ((divisorsAntidiagonalBiUnion m).card - k) *
        MvPolynomial.aeval (submonoidEnd_11 m)
          (MvPolynomial.esymm (divisorsAntidiagonalBiUnion m) ℚ ((divisorsAntidiagonalBiUnion m).card - k)) := by
      funext τ
      have hprodImpl : discriminantInProof_3 m τ = ((Finset.univ.val.map fun x : divisorsAntidiagonalBiUnion m ↦
          discriminantInProof_2 (ofComplexInProof_2 x τ)).map fun t ↦ X - C t).prod := by
        rw [discriminantInProof_3, ← Finset.prod_coe_sort, Finset.prod_eq_multiset_prod, Multiset.map_map]
        rfl
      have hcard : Multiset.card (Finset.univ.val.map fun x : divisorsAntidiagonalBiUnion m ↦
          discriminantInProof_2 (ofComplexInProof_2 x τ)) = (divisorsAntidiagonalBiUnion m).card := by
        rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_coe]
      rw [hprodImpl, Multiset.prod_X_sub_C_coeff _ (hcard ▸ hk), hcard]
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
      rw [mvPolynomialIdentity_471, MvPolynomial.aeval_esymm_eq_multiset_esymm]
      rfl
    rw [h]
    exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (mvPolynomialMemSubalgebra_2 m _)
  · have h : (fun τ ↦ (discriminantInProof_3 m τ).coeff k) = 0 := funext fun τ ↦
      coeff_eq_zero_of_natDegree_lt (by rw [natDegreeEqCard]; exact hk)
    rw [h]
    exact zero_mem _

end UpperHalfPlaneMatrixGroupsTheory_2
