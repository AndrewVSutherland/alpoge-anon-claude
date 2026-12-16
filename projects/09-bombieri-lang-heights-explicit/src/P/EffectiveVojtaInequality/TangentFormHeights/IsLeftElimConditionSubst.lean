import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticOrderOneCentersIsolated

noncomputable section
namespace Arithmetic.TangentFormHeights.OrderOneCentersIsolated
open MvPolynomial

namespace IsLeftElimCondition

theorem pderivEqPolynomial {σ ι R : Type} [CommRing R] [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (φ : σ → MvPolynomial ι R) (p : MvPolynomial σ ℤ) (j : ι) :
    pderiv j (aeval φ p) = ∑ l, aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, Derivation.leibniz, h, smul_eq_mul, pderiv_X, Pi.single_apply]
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, apply_ite (aeval φ), ite_mul]

theorem mvPolynomialIdentity_23 {σ ι R : Type} [CommRing R] (φ : σ → MvPolynomial ι R) (a : ι → R) (p : MvPolynomial σ ℤ) :
    eval a (aeval φ p) = aeval (fun l => eval a (φ l)) p := by
  induction p using MvPolynomial.induction_on with
  | C b => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p m h => simp [h]

variable {κ τ F : Type} [DecidableEq τ] [Field F] {r : ℕ}

def subst (c : κ → F) (s : τ) (e : Fin r ≃ {t // t ≠ s}) : κ ⊕ τ → MvPolynomial (Fin r) F :=
  Sum.elim (fun k => C (c k)) fun t => if h : t = s then 1 else X (e.symm ⟨t, h⟩)

theorem aevalIdentity_591 (c : κ → F) (s : τ) (e : Fin r ≃ {t // t ≠ s}) (R : κ ⊕ τ → MvPolynomial (κ ⊕ τ) ℤ) (i : Fin r) :
    mvPolynomialInProof_345 c s e R i = aeval (subst c s e) (R (.inr (e i).1)) := rfl

theorem mvPolynomialIdentity_31 (c : κ → F) (z : τ → F) (s : τ) (e : Fin r ≃ {t // t ≠ s}) (hs : z s = 1) :
    (fun l => eval (fun i => z (e i).1) (subst c s e l)) = Sum.elim c z := by
  funext l
  rcases l with k | t
  · simp [subst]
  · by_cases h : t = s
    · subst h; simp [subst, hs]
    · simp [subst, h]

theorem pderivEqAeval_2 [DecidableEq κ] (c : κ → F) (s : τ) (e : Fin r ≃ {t // t ≠ s}) (j : Fin r) (l : κ ⊕ τ) :
    pderiv j (subst c s e l) = if l = .inr (e j).1 then 1 else 0 := by
  rcases l with k | t
  · simp [subst]
  · by_cases h : t = s
    · subst h
      have : t ≠ (e j).1 := fun h' => (e j).2 h'.symm
      simp [subst, this]
    · simp only [subst, Sum.elim_inr, h, dite_false, pderiv_X, Pi.single_apply, Sum.inr.injEq]
      congr 1
      simp [Equiv.eq_symm_apply, Subtype.ext_iff, eq_comm]

theorem evalEqAeval_47 [Fintype κ] [DecidableEq κ] [Fintype τ] (c : κ → F) (z : τ → F) (s : τ)
    (e : Fin r ≃ {t // t ≠ s}) (hs : z s = 1) (R : κ ⊕ τ → MvPolynomial (κ ⊕ τ) ℤ) (i j : Fin r) :
    eval (fun i => z (e i).1) (pderiv j (mvPolynomialInProof_345 c s e R i)) =
      aeval (Sum.elim c z) (pderiv (.inr (e j).1) (R (.inr (e i).1))) := by
  rw [aevalIdentity_591, pderivEqPolynomial, map_sum]
  simp only [mvPolynomialIdentity_23, mvPolynomialIdentity_31 c z s e hs, pderivEqAeval_2, apply_ite (eval _), map_zero, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

def boxZMod (D : Finset (κ ⊕ τ)) (s : τ) (e : Fin r ≃ {t // t ≠ s}) (hD : ∀ t, Sum.inr t ∈ D ↔ t ≠ s) :
    {k : κ // Sum.inl k ∈ D} ⊕ Fin r ≃ D where
  toFun := Sum.elim (fun k => ⟨.inl k.1, k.2⟩) fun j => ⟨.inr (e j).1, (hD _).2 (e j).2⟩
  invFun l := match l with
    | ⟨.inl k, h⟩ => .inl ⟨k, h⟩
    | ⟨.inr t, h⟩ => .inr (e.symm ⟨t, (hD t).1 h⟩)
  left_inv := by rintro (k | j) <;> simp
  right_inv := by rintro ⟨k | t, h⟩ <;> simp

end IsLeftElimCondition

open IsLeftElimCondition in
theorem aevalIdentityBoxZMod : IsLeftElimCondition := by
  intro κ τ F _ _ _ _ _ c z n S s r e hs hD
  refine ⟨fun i => ?_, ?_⟩
  · rw [aevalIdentity_591, mvPolynomialIdentity_23, mvPolynomialIdentity_31 c z s e hs]
    exact S.zero _ ((hD _).2 (e i).2)
  · set ψ := boxZMod S.D s e hD
    set J : Matrix S.D S.D F := Matrix.of fun i j => aeval (Sum.elim c z) (pderiv j.1 (S.R i.1)) with hJImpl
    have h12 : (J.submatrix ψ ψ).toBlocks₁₂ = 0 := by
      ext k j
      simp only [Matrix.toBlocks₁₂, Matrix.submatrix_apply, Matrix.of_apply, hJImpl, ψ, boxZMod, Equiv.coe_fn_mk,
        Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply]
      rw [pderiv_eq_zero_of_notMem_vars, map_zero]
      intro hm
      simpa using S.base _ k.2 rfl _ hm
    have memComplSingletonIff_2 : (J.submatrix ψ ψ).toBlocks₂₂ =
        Matrix.of fun i j => eval (fun i => z (e i).1) (pderiv j (mvPolynomialInProof_345 c s e S.R i)) := by
      ext i j
      simp only [Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply, hJImpl, ψ, boxZMod, Equiv.coe_fn_mk,
        Sum.elim_inr, evalEqAeval_47 c z s e hs]
    have hdetImpl := Matrix.det_fromBlocks_zero₁₂ (J.submatrix ψ ψ).toBlocks₁₁ (J.submatrix ψ ψ).toBlocks₂₁
      (J.submatrix ψ ψ).toBlocks₂₂
    rw [← h12, Matrix.fromBlocks_toBlocks, Matrix.det_submatrix_equiv_self, memComplSingletonIff_2] at hdetImpl
    intro h0
    exact S.jacobian (by rw [← hJImpl, hdetImpl, h0, mul_zero])

end Arithmetic.TangentFormHeights.OrderOneCentersIsolated
