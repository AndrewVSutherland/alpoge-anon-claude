module
public import P.FaltingsHeightBounds.NeronModels.ArithmeticAbelianHeightsCondition
public import Mathlib.FieldTheory.PrimitiveElement

noncomputable section
namespace Arithmetic.AbelianHeights.Neron
open NumberField Module

namespace NumberFieldTopFormModelCondition

variable {K L : Type} [Field K] [Field L]

public theorem polynomialNeNum [Algebra K L] [NumberField K] [NumberField L] {L₁ : Type} [Field L₁]
    [NumberField L₁] (a : K →+* L₁) : ∃ (L₂ : Type) (_ : Field L₂) (_ : NumberField L₂) (i : L →+* L₂)
      (i₁ : L₁ →+* L₂), i.comp (algebraMap K L) = i₁.comp a := by
  letI : Algebra K (AlgebraicClosure L₁) := ((algebraMap L₁ (AlgebraicClosure L₁)).comp a).toAlgebra
  let σ : L →ₐ[K] AlgebraicClosure L₁ := IsAlgClosed.lift
  let addMonoidEndInProof_12 := σ.toRingHom.toRatAlgHom
  let algebraMapAlgebraicClosure_7 := (algebraMap L₁ (AlgebraicClosure L₁)).toRatAlgHom
  haveI : FiniteDimensional ℚ addMonoidEndInProof_12.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField addMonoidEndInProof_12).toLinearEquiv
  haveI : FiniteDimensional ℚ algebraMapAlgebraicClosure_7.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField algebraMapAlgebraicClosure_7).toLinearEquiv
  let F := addMonoidEndInProof_12.fieldRange ⊔ algebraMapAlgebraicClosure_7.fieldRange
  haveI : NumberField F := { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ F).injective }
  refine ⟨F, inferInstance, inferInstance,
    σ.toRingHom.codRestrict F.toSubfield fun x => (le_sup_left : addMonoidEndInProof_12.fieldRange ≤ F) ⟨x, rfl⟩,
    (algebraMap L₁ (AlgebraicClosure L₁)).codRestrict F.toSubfield
      fun x => (le_sup_right : algebraMapAlgebraicClosure_7.fieldRange ≤ F) ⟨x, rfl⟩, ?_⟩
  ext x
  exact σ.commutes x

theorem cardEqFinrank_15 [Algebra K L] [NumberField K] [NumberField L] [FiniteDimensional K L]
    (t : K →+* ℂ) :
    Nat.card {s : L →+* ℂ // s.comp (algebraMap K L) = t} = finrank K L := by
  letI : Algebra K ℂ := t.toAlgebra
  rw [← AlgHom.card K L ℂ, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun s => { s.1 with commutes' := fun x => congrArg (· x) s.2 }
      invFun := fun σ => ⟨σ.toRingHom, RingHom.ext σ.commutes⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

public theorem algebraMapEqFinrank_3 [Algebra K L] [NumberField K] [NumberField L] [IsScalarTower ℚ K L]
    [FiniteDimensional K L] (F : (K →+* ℂ) → ℝ) :
    (∑ s : L →+* ℂ, F (s.comp (algebraMap K L))) / finrank ℚ L = (∑ t, F t) / finrank ℚ K := by
  classical
  have hsum : ∑ s : L →+* ℂ, F (s.comp (algebraMap K L)) = finrank K L * ∑ t, F t := by
    rw [← Finset.sum_fiberwise Finset.univ (fun s : L →+* ℂ => s.comp (algebraMap K L)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => F t) fun s hs => by rw [(Finset.mem_filter.1 hs).2],
      Finset.sum_const, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, cardEqFinrank_15,
      nsmul_eq_mul]
  have hNeInProof : (finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [hsum, ← Module.finrank_mul_finrank ℚ K L, Nat.cast_mul, mul_comm (finrank ℚ K : ℝ),
    mul_div_mul_left _ _ hNeInProof]

end NumberFieldTopFormModelCondition

end Arithmetic.AbelianHeights.Neron
