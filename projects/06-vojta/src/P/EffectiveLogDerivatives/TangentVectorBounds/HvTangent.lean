module
public import P.EffectiveLogDerivatives.TangentVectorBounds.ArithmeticVariantsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.Field.MatrixTranslateIsSymmPhaseCases
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm

namespace CoeEtaCoeSubtypeTheory

theorem pointEq {K F : Type} [Field K] [Field F] (z : PointImpl K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [PointImpl.val, h]

theorem mvPolynomialIdentity_7 {ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (y : ι → A)
    (p : MvPolynomial ι ℤ) : f (aeval y p) = aeval (f ∘ y) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem mvPolynomialIdentity_16 {K F ι : Type} [Field K] [Field F] (z : PointImpl K F) (x' : ι → K) (x : ι → F)
    (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (p : MvPolynomial ι ℤ) :
    aeval x' p ∈ z.A ∧ z.val (aeval x' p) = aeval x p := by
  set y : ι → z.A := fun l => ⟨x' l, (hx l).1⟩
  have hy : aeval x' p = ((aeval y p : z.A) : K) := by
    rw [← z.A.coe_subtype, mvPolynomialIdentity_7]
    rfl
  have hφ : z.φ ∘ y = x := by
    funext l
    rw [← (hx l).2, pointEq z (hx l).1]
    rfl
  refine ⟨hy ▸ (aeval y p).2, ?_⟩
  rw [pointEq z (hy ▸ (aeval y p).2)]
  simp only [hy, Subtype.coe_eta, mvPolynomialIdentity_7, hφ]

theorem arithmeticPointEq {K F : Type} [Field K] [Field F] (z : PointImpl K F) (c : Prop) [Decidable c] :
    z.val (if c then 1 else 0) = if c then 1 else 0 := by
  split_ifs
  · rw [pointEq z z.A.one_mem]
    exact z.φ.map_one
  · rw [pointEq z z.A.zero_mem]
    exact z.φ.map_zero

end CoeEtaCoeSubtypeTheory

open CoeEtaCoeSubtypeTheory in
theorem hvTangent : MvPolynomialPointCondition := by
  intro hU σ ν K F _ _ _ _ _ _ ρ z x' v' x v hv' hvImpl hx hA s l
  have hT : TangentImpl ρ x (fun s l => z.val (v' s l)) := by
    refine ⟨hvImpl.1, hvImpl.2.1, fun s t => ?_, fun s i => ?_⟩
    · simp only [hv'.2.2.1 s t, arithmeticPointEq]
    · have hm : ∀ l, v' s l * aeval x' (pderiv l (ρ i)) ∈ z.A := fun l =>
        z.A.mul_mem (hA s l) (mvPolynomialIdentity_16 z x' x hx _).1
      have hsum := hv'.2.2.2 s i
      have h0 : z.val (∑ l, v' s l * aeval x' (pderiv l (ρ i))) = 0 := by
        rw [hsum, pointEq z z.A.zero_mem]
        exact z.φ.map_zero
      rw [← h0, pointEq z (z.A.sum_mem fun l _ => hm l)]
      have hs : (⟨∑ l, v' s l * aeval x' (pderiv l (ρ i)), z.A.sum_mem fun l _ => hm l⟩ : z.A) =
          ∑ l, (⟨v' s l, hA s l⟩ : z.A) * ⟨_, (mvPolynomialIdentity_16 z x' x hx (pderiv l (ρ i))).1⟩ := by
        ext
        simp
      rw [hs, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, ← pointEq z (hA s l), ← pointEq z, (mvPolynomialIdentity_16 z x' x hx _).2]
  exact (congrFun (congrFun (hU σ ν F ρ x v _ hvImpl hT) s) l).symm

end Arithmetic.Variants.LogDerivativeLemmas.Field.MatrixTranslateIsSymmPhaseCases
