module
public import P.SerreUniformityBounds.JInvariantValuations.ArithmeticVariantsCondition2

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries IntermediateField
open scoped Classical

namespace ArithmeticVariantsCondition_58

variable {F : Type} [Field F] (W : WeierstrassCurve F)

noncomputable def imLmEqReLm : Corollaries.AlgebraMapCarrier W → Finset (AlgebraicClosure F)
  | WeierstrassCurve.Affine.Point.zero => ∅
  | WeierstrassCurve.Affine.Point.some x y _ => {x, y}

theorem iffWeierstrassCurveAffine (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : Corollaries.AlgebraMapCarrier W) : pointsAlgebraicClosure W σ T = T ↔ ∀ a ∈ imLmEqReLm W T, σ a = a := by
  cases T with
  | zero => simp [imLmEqReLm]; rfl
  | some x y h =>
    show WeierstrassCurve.Affine.Point.some (σ x) (σ y) _ = _ ↔ _
    simp only [imLmEqReLm, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    constructor
    · intro hxy
      injection hxy with h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨hx, hy⟩
      simp only [hx, hy]

theorem memInsertMemSingletonMem (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : Corollaries.AlgebraMapCarrier W) (a : AlgebraicClosure F) (ha : a ∈ imLmEqReLm W T) :
    σ a ∈ imLmEqReLm W (pointsAlgebraicClosure W σ T) := by
  cases T with
  | zero => simp [imLmEqReLm] at ha
  | some x y h =>
    show σ a ∈ ({σ x, σ y} : Finset _)
    simp only [imLmEqReLm, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl <;> simp

end ArithmeticVariantsCondition_58

open ArithmeticVariantsCondition_58 in
theorem hbasisAlgebraicClosure : ArithmeticVariantsCondition_58 := by
  intro hbasis F _ _ W p _ hΔ hp
  obtain ⟨e, ⟨-, he⟩, -⟩ := hbasis F W p hΔ hp
  set S : Finset (AlgebraicClosure F) := Finset.univ.biUnion (fun v => imLmEqReLm W (e v)) with hSdef
  have hS : ∀ a, a ∈ S ↔ ∃ T : Corollaries.AlgebraMapCarrier W, p • T = 0 ∧ a ∈ imLmEqReLm W T := by
    intro a
    simp only [hSdef, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hvImpl⟩
      refine ⟨e v, ?_, hvImpl⟩
      rw [← map_nsmul]
      convert e.map_zero
      ext i
      simp
    · rintro ⟨T, hT, ha⟩
      obtain ⟨v, rfl⟩ := he T hT
      exact ⟨v, ha⟩
  have hfin : FiniteDimensional F (adjoin F (S : Set (AlgebraicClosure F))) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨adjoin F (S : Set (AlgebraicClosure F)), hfin, ?_, fun σ => ?_⟩
  · refine isGalois_iff.2 ⟨inferInstance, normal_iff_forall_map_le'.2 fun σ => ?_⟩
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨T, hT, haTImpl⟩ := (hS a).1 ha
    refine subset_adjoin F _ (Finset.mem_coe.2 ((hS _).2 ⟨pointsAlgebraicClosure W σ T, ?_, memInsertMemSingletonMem W σ T a haTImpl⟩))
    rw [← map_nsmul, hT, map_zero]
  · rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hσ T hT
      rw [iffWeierstrassCurveAffine]
      exact fun a ha => hσ a (subset_adjoin F _ (Finset.mem_coe.2 ((hS a).2 ⟨T, hT, ha⟩)))
    · intro hσ x hx
      induction hx using adjoin_induction with
      | mem x hx =>
        obtain ⟨T, hT, ha⟩ := (hS x).1 hx
        exact (iffWeierstrassCurveAffine W σ T).1 (hσ T hT) x ha
      | algebraMap x => exact σ.commutes x
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | inv x _ hx => rw [map_inv₀, hx]
      | mul x y _ _ hx hy => rw [map_mul, hx, hy]

end Arithmetic.Variants.ModularFormHeights
