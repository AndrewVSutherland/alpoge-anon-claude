module
public import P.FaltingsHeightBounds.GoodReduction.ValuationSubringKaehlerCondition
public import P.FaltingsHeightBounds.GoodReduction.IsCompositumAlgebraMap
public import P.FaltingsHeightBounds.GoodReduction.HformHchart

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.Neron.ArithmeticAbelianHeightsCondition_12

open NumberField
open scoped TensorProduct

public theorem finiteDimensionalOfRestrictScalars_2 : NumberFieldIsAlgebraicCondition_3 := by
  intro L K _ _ _ _ L₁ _ _ _ g x hK hx
  have : FiniteDimensional L L₁ := Module.Finite.of_restrictScalars_finite ℚ L L₁
  have hT : IsField (K ⊗[L] L₁) :=
    IsFieldOfForallProductMapRightTheory.isFieldTensorProduct fun y hy => hK y hy.isAlgebraic
  letI : Field (K ⊗[L] L₁) := hT.toField
  letI i₁ : Algebra L₁ (K ⊗[L] L₁) :=
    (Algebra.TensorProduct.includeRight : L₁ →ₐ[L] K ⊗[L] L₁).toRingHom.toAlgebra
  letI iK : Algebra K (K ⊗[L] L₁) :=
    (Algebra.TensorProduct.includeLeftRingHom : K →+* K ⊗[L] L₁).toAlgebra
  have hpq : (algebraMap L₁ (K ⊗[L] L₁)).comp (algebraMap L L₁) =
      (algebraMap K (K ⊗[L] L₁)).comp (algebraMap L K) := by
    ext l
    change (1 : K) ⊗ₜ[L] algebraMap L L₁ l = algebraMap L K l ⊗ₜ[L] (1 : L₁)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one (A := K), TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
  have hclImpl : Subfield.closure (Set.range (algebraMap L₁ (K ⊗[L] L₁)) ∪
      Set.range (algebraMap K (K ⊗[L] L₁))) = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    induction z using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul k l =>
      have h : k ⊗ₜ[L] l = algebraMap K (K ⊗[L] L₁) k * algebraMap L₁ (K ⊗[L] L₁) l := by
        change k ⊗ₜ[L] l = (k ⊗ₜ[L] (1 : L₁)) * ((1 : K) ⊗ₜ[L] l)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [h]
      exact mul_mem (Subfield.subset_closure (Or.inr ⟨k, rfl⟩)) (Subfield.subset_closure (Or.inl ⟨l, rfl⟩))
    | add a b ha hb => exact add_mem ha hb
  have hcomp := NumberFieldMvPolynomialCondition_4.NumberFieldMvPolynomialCondition_10.isCompositumAlgebraMap (algebraMap L₁ (K ⊗[L] L₁))
    (algebraMap K (K ⊗[L] L₁)) hK hpq hclImpl
  refine ⟨K ⊗[L] L₁, inferInstance, i₁, iK, hcomp, ?_⟩
  haveI : @IsScalarTower L K (K ⊗[L] L₁) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun l => by rw [Algebra.TensorProduct.algebraMap_apply]; rfl
  haveI : @IsScalarTower L L₁ (K ⊗[L] L₁) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun l => by
      rw [Algebra.TensorProduct.algebraMap_apply]; exact (RingHom.congr_fun hpq l).symm
  have htop := NumberFieldMvPolynomialCondition_4.NumberFieldMvPolynomialCondition_5.intermediateFieldEqTop_12 (algebraMap L L₁) hcomp
  have hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K (K ⊗[L] L₁))
      (IsScalarTower.toAlgHom L L₁ (K ⊗[L] L₁))) :=
    IsFieldOfForallProductMapRightTheory.injectiveInProof_31 hT (Algebra.TensorProduct.productMap _ _).toRingHom
  exact MatrixPrimesCondition.isTranscendenceBasisGtAlgebraMap x hx hinj htop

end Arithmetic.AbelianHeights.Neron.ArithmeticAbelianHeightsCondition_12
