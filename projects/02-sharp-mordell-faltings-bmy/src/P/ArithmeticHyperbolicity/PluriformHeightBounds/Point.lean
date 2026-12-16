import P.ArithmeticHyperbolicity.PluriformHeightBounds.SubmoduleNumberFieldCondition
import P.ArithmeticHyperbolicity.PluriformHeightBounds.Arithmetic

noncomputable section

open MvPolynomial Arithmetic.V Arithmetic.V.SchemeSetting
open Arithmetic.BombieriLang.CiSupLeHasFiniteMulSupportTheory

namespace Arithmetic.GeneralTypeModels

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : Model L K} {F : Type} [Field F] [Algebra F L]

theorem subfieldMembership_13 (X : Model L K) (F : Type) [Field F] [Algebra F L] (i : Fin (X.M + 1)) :
    X.x i ∈ subfieldInProof_26 X F :=
  Subfield.subset_closure (Or.inr ⟨i, rfl⟩)

theorem algebraMapMemSubfield_2 (X : Model L K) (F : Type) [Field F] [Algebra F L] (c : F) :
    algebraMap L K (algebraMap F L c) ∈ subfieldInProof_26 X F :=
  Subfield.subset_closure (Or.inl ⟨c, rfl⟩)

theorem SubfieldMvPolynomialCondition_2.aevalEqC {s : PointImpl K F} {y : Fin (X.M + 1) → F} (hc : SubfieldMvPolynomialCondition_2 X s.A s.φ y)
    {G H : MvPolynomial (Fin (X.M + 1)) L} {e : ℕ} (hG : G.IsHomogeneous e) (hH : H.IsHomogeneous e)
    (polynomialEval_20 : aeval (algebraMap F L ∘ y) H ≠ 0) (hm : aeval X.x G / aeval X.x H ∈ subfieldInProof_26 X F) {c : F}
    (hcvImpl : algebraMap F L c = aeval (algebraMap F L ∘ y) G / aeval (algebraMap F L ∘ y) H) :
    aeval X.x G / aeval X.x H ∈ s.A ∧ s.val (aeval X.x G / aeval X.x H) = c := by
  obtain ⟨h, hvImpl⟩ := hc.2 G H e hG hH polynomialEval_20 hm
  exact ⟨h, by rw [pointEq s h]; exact (algebraMap F L).injective (hvImpl.trans hcvImpl.symm)⟩

theorem SubfieldMvPolynomialCondition_2.mvPolynomialIsHomogeneousXMem {s : PointImpl K F} {y : Fin (X.M + 1) → F} (hc : SubfieldMvPolynomialCondition_2 X s.A s.φ y)
    (i b : Fin (X.M + 1)) (hb : y b ≠ 0) : X.x i / X.x b ∈ s.A ∧ s.val (X.x i / X.x b) = y i / y b := by
  obtain ⟨h1, h2⟩ := hc.aevalEqC (G := MvPolynomial.X i) (H := MvPolynomial.X b) (isHomogeneous_X (R := L) i)
    (isHomogeneous_X (R := L) b) (by rw [aeval_X]; exact (map_ne_zero _).2 hb)
    (by rw [aeval_X, aeval_X]; exact div_mem (subfieldMembership_13 X F i) (subfieldMembership_13 X F b))
    (c := y i / y b) (by rw [aeval_X, aeval_X, map_div₀]; rfl)
  rw [aeval_X, aeval_X] at h1 h2
  exact ⟨h1, h2⟩

theorem SubfieldMvPolynomialCondition_2.aevalEqPow_3 {s : PointImpl K F} {y : Fin (X.M + 1) → F} (hc : SubfieldMvPolynomialCondition_2 X s.A s.φ y)
    {G : MvPolynomial (Fin (X.M + 1)) L} {d : ℕ} (hG : G.IsHomogeneous d) (b : Fin (X.M + 1)) (hb : y b ≠ 0)
    (hm : aeval X.x G ∈ subfieldInProof_26 X F) {a : F} (ha : algebraMap F L a = aeval (algebraMap F L ∘ y) G) :
    aeval X.x G / X.x b ^ d ∈ s.A ∧ s.val (aeval X.x G / X.x b ^ d) = a / y b ^ d := by
  obtain ⟨h1, h2⟩ := hc.aevalEqC (H := MvPolynomial.X b ^ d) hG (isHomogeneous_X_pow (R := L) b d)
    (by rw [map_pow, aeval_X]; exact pow_ne_zero _ ((map_ne_zero _).2 hb))
    (by rw [map_pow, aeval_X]; exact div_mem hm (pow_mem (subfieldMembership_13 X F b) d))
    (c := a / y b ^ d) (by rw [map_div₀, map_pow, ha, map_pow, aeval_X]; rfl)
  rw [map_pow, aeval_X] at h1 h2
  exact ⟨h1, h2⟩

theorem SubfieldMvPolynomialCondition_2.lamNeZero {s : PointImpl K F} {y : Fin (X.M + 1) → F} (hc : SubfieldMvPolynomialCondition_2 X s.A s.φ y)
    (hy : algebraMap F L ∘ y ≠ 0) (b : Fin (X.M + 1)) (hx : ∀ i, X.x i / X.x b ∈ s.A) : y b ≠ 0 := by
  obtain ⟨c, hc0⟩ := Function.ne_iff.1 hy
  have hyc : y c ≠ 0 := fun h => hc0 (by simp [h])
  obtain ⟨h1, h2⟩ := hc.mvPolynomialIsHomogeneousXMem b c hyc
  have hprodImpl : X.x b / X.x c * (X.x c / X.x b) = 1 := by
    have := X.x_ne b
    have := X.x_ne c
    field_simp
  have hvImpl : s.val (X.x b / X.x c) * s.val (X.x c / X.x b) = 1 := by
    rw [← algebraMapInProof_2 s h1 (hx c), hprodImpl, valuationEqOne s]
  intro hb
  rw [h2, hb, zero_div, zero_mul] at hvImpl
  exact zero_ne_one hvImpl

theorem aMemSubfield_2 [Algebra F K] [IsScalarTower F L K] {a : K}
    (h : a ∈ IntermediateField.adjoin F (Set.range X.x)) : a ∈ subfieldInProof_26 X F := by
  change a ∈ (IntermediateField.adjoin F (Set.range X.x)).toSubfield at h
  rw [IntermediateField.adjoin_toSubfield, IsScalarTower.algebraMap_eq F L K, RingHom.coe_comp] at h
  exact h

theorem SubfieldMvPolynomialCondition_2.algebraMapEqC {s : PointImpl K F} {y : Fin (X.M + 1) → F} (hc : SubfieldMvPolynomialCondition_2 X s.A s.φ y) (c : F) :
    algebraMap L K (algebraMap F L c) ∈ s.A ∧ s.val (algebraMap L K (algebraMap F L c)) = c := by
  obtain ⟨h1, h2⟩ := hc.aevalEqC (G := MvPolynomial.C (algebraMap F L c)) (H := 1) (e := 0)
    (by apply isHomogeneous_C) (by apply isHomogeneous_one) (by rw [map_one]; exact one_ne_zero)
    (by rw [aeval_C, map_one, div_one]; exact algebraMapMemSubfield_2 X F c)
    (c := c) (by rw [aeval_C, map_one, div_one]; rfl)
  rw [aeval_C, map_one, div_one] at h1 h2
  exact ⟨h1, h2⟩

def pointInProof_8 (F : Type) [Field F] : PointImpl F F := ⟨⊤, (⊤ : Subring F).subtype⟩

theorem pointEqA {F : Type} [Field F] (a : F) : (pointInProof_8 F).val a = a := by
  rw [pointEq (pointInProof_8 F) (Subring.mem_top a)]
  rfl

theorem pointInProof_7 (F : Type) [Field F] : BombieriLang.ArithmeticCondition_4 (pointInProof_8 F) := fun a => Or.inl (Subring.mem_top a)

end Arithmetic.GeneralTypeModels
