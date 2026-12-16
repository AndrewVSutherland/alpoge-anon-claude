import P.AbcPolynomialMethod.ExplicitFieldCounting.BirationalData2

section

namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory
namespace AbsoluteValueDualNumberTheory
open Arithmetic.V.PadicNormVectorTheory.AbsoluteValueDualNumberTheory
namespace MvPolynomialAevalCondition_31
open MvPolynomial TrivSqZeroExt

theorem aevalEqInl {ι A : Type} [CommRing A] [Fintype ι] (y v : ι → A) (f : MvPolynomial ι ℤ) :
    aeval (AbsoluteValueDualNumberTheory.evalIdentity_3 y v) f = inl (aeval y f) + inr (filterInProof_3 y v f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C n =>
    ext <;> simp [filterInProof_3]
  | add f g hf hg =>
    rw [map_add, hf, hg]
    ext <;> simp [filterInProof_3, Finset.sum_add_distrib, mul_add]
  | mul_X f i hf =>
    have hs : filterInProof_3 y v (f * X i) = filterInProof_3 y v f * y i + v i * aeval y f := by
      have hx : ∀ x, v x * aeval y (pderiv x (f * X i)) =
          v x * aeval y (pderiv x f) * y i + if x = i then v i * aeval y f else 0 := by
        intro x
        rw [Derivation.leibniz, pderiv_X]
        by_cases h : x = i
        · subst h
          simp
          try ring
        · simp [Ne.symm h, h]
          try ring
      unfold filterInProof_3
      rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ← Finset.sum_mul]
      simp
    rw [map_mul, hf, aeval_X]
    ext <;> simp [hs, AbsoluteValueDualNumberTheory.evalIdentity_3] <;> ring

theorem prodEqErase_6 {ι R : Type} [CommRing R] [DecidableEq ι] (e : R)
    (he : e * e = 0) (p q : ι → R)
    (s : Finset ι) : ∏ a ∈ s, (p a + e * q a) = ∏ a ∈ s, p a + e * ∑ b ∈ s,
        q b * ∏ a ∈ s.erase b, p a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    rw [Finset.prod_insert hc, ih, Finset.sum_insert hc, Finset.prod_insert hc,
        Finset.erase_insert hc]
    have hs : ∀ b ∈ s, q b * ∏ a ∈ (insert c s).erase b, p a = p c *
        (q b * ∏ a ∈ s.erase b, p a) := by
      intro b hb
      rw [Finset.erase_insert_of_ne (by rintro rfl; exact hc hb), Finset.prod_insert (by simp [hc])]
      ring
    rw [Finset.sum_congr rfl hs, ← Finset.mul_sum]
    linear_combination (q c * ∑ b ∈ s, q b * ∏ a ∈ s.erase b, p a) * he

theorem matrixEqEvalIdentity {d : ℕ} {A : Type} [CommRing A] (z β : Fin d → A) :
    AbsoluteValueDualNumberTheory.matrixInProof_74 (AbsoluteValueDualNumberTheory.evalIdentity_3 z β) = AbsoluteValueDualNumberTheory.evalIdentity_3 (AbsoluteValueDualNumberTheory.matrixInProof_74 z) (AbsoluteValueDualNumberTheory.polynomialUniv z β) := by
  set e : Polynomial (DualNumber A) := Polynomial.C (inr 1) with measurableEquivPiFinSuccAbove
  have he : e * e = 0 := by rw [measurableEquivPiFinSuccAbove, ← map_mul, inr_mul_inr, map_zero]
  have h1 : (∏ a, (Polynomial.X - Polynomial.C (z a))).map (inlHom A A) =
      ∏ a, (Polynomial.X - Polynomial.C (inl (z a) : DualNumber A)) := by
    simp [Polynomial.map_prod]
  have h2 : (-∑ b, Polynomial.C (β b) * ∏ a ∈ Finset.univ.erase b,
      (Polynomial.X - Polynomial.C (z a))).map
      (inlHom A A) = ∑ b, -Polynomial.C (inl (β b) : DualNumber A) *
        ∏ a ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (inl (z a) : DualNumber A)) := by
    simp [Polynomial.map_prod, Polynomial.map_sum, Finset.sum_neg_distrib]
  have key : ∏ a, (Polynomial.X - Polynomial.C (AbsoluteValueDualNumberTheory.evalIdentity_3 z β a)) =
      (∏ a, (Polynomial.X - Polynomial.C (z a))).map (inlHom A A) + e *
        (-∑ b, Polynomial.C (β b) * ∏ a ∈ Finset.univ.erase b,
            (Polynomial.X - Polynomial.C (z a))).map
          (inlHom A A) := by
    rw [h1, h2, ← prodEqErase_6 e he]
    refine Finset.prod_congr rfl fun a _ => ?_
    have hd : AbsoluteValueDualNumberTheory.evalIdentity_3 z β a = inl (z a) + inl (β a) * inr 1 := by
      rw [inl_mul_inr, smul_eq_mul, mul_one]; rfl
    rw [hd, measurableEquivPiFinSuccAbove, map_add, map_mul]
    ring
  funext i
  show (∏ a, (Polynomial.X - Polynomial.C (AbsoluteValueDualNumberTheory.evalIdentity_3 z β a))).coeff i = inl (AbsoluteValueDualNumberTheory.matrixInProof_74 z i) + inr
      (AbsoluteValueDualNumberTheory.polynomialUniv z β i)
  rw [key, Polynomial.coeff_add, measurableEquivPiFinSuccAbove, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      Polynomial.coeff_map]
  ext <;> simp [AbsoluteValueDualNumberTheory.matrixInProof_74, AbsoluteValueDualNumberTheory.polynomialUniv]

end MvPolynomialAevalCondition_31

theorem subalgebraOpensDualNumber : AbsoluteValueDualNumberTheory.MvPolynomialAevalCondition_31 := fun _ _ =>
  ⟨fun _ _ y v f => MvPolynomialAevalCondition_31.aevalEqInl y v f, fun _ z β => MvPolynomialAevalCondition_31.matrixEqEvalIdentity z β⟩

end ExplicitBounds.CountingFieldsBounds.AbsoluteValueDualNumberTheory
