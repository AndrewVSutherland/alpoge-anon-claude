import P.EffectiveAbelianVarieties.EtaleCoordinates.FoundationsLemmas2
import P.EffectiveAbelianVarieties.AnalyticCones.IffOverPullback
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.ExpLtMatrix
import P.EffectiveAbelianVarieties.AnalyticCones.XIdentityEqSpecMap

namespace AllData

open NumberField AlgebraicNumberSetting CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : snocLast}

theorem addMonoidHomInProof (A : OverSpecGrpGaloisData K) : CommuteSubmoduleCompletionData (AddMonoidHom.id (MatrixMvPolynomialMatrixZeroLocus A)) :=
  ⟨pullback.fst _ _, pullback.condition, fun _ _ h _ => h.symm⟩

theorem CommuteSubmoduleCompletionData.comp {A : OverSpecGrpGaloisData K} {B : OverSpecGrpGaloisData F} {C : OverSpecGrpGaloisData M} {ψ : MatrixMvPolynomialMatrixZeroLocus B →+ MatrixMvPolynomialMatrixZeroLocus C}
    {φ : MatrixMvPolynomialMatrixZeroLocus A →+ MatrixMvPolynomialMatrixZeroLocus B} (hψ : CommuteSubmoduleCompletionData ψ) (hφ : CommuteSubmoduleCompletionData φ) : CommuteSubmoduleCompletionData (ψ.comp φ) := by
  obtain ⟨f, hf, hφ⟩ := hφ
  obtain ⟨f', hf', hψ⟩ := hψ
  refine ⟨pullback.lift f (pullback.snd _ _) hf ≫ f', ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf', pullback.lift_snd_assoc]
  · rw [← Category.assoc]
    refine hψ (φ P) _ ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hφ P s h₁ h₂]
    · rw [Category.assoc, pullback.lift_snd, h₂]

theorem CommuteSubmoduleCompletionData.add {A : OverSpecGrpGaloisData K} {B : OverSpecGrpGaloisData F} {φ ψ : MatrixMvPolynomialMatrixZeroLocus A →+ MatrixMvPolynomialMatrixZeroLocus B} (hφ : CommuteSubmoduleCompletionData φ)
    (hψ : CommuteSubmoduleCompletionData ψ) : CommuteSubmoduleCompletionData (φ + ψ) := by
  rw [MvPolynomialAlgebraicNumbers.iffOverPullback] at hφ hψ ⊢
  obtain ⟨f, hf⟩ := hφ
  obtain ⟨f', hf'⟩ := hψ
  refine ⟨f * f', fun P s h₁ h₂ => ?_⟩
  rw [MonObj.comp_mul, ← hf P s h₁ h₂, ← hf' P s h₁ h₂]
  rfl

theorem CommuteSubmoduleCompletionData.existsCharZeroIsAlgClosed {A : OverSpecGrpGaloisData K} {B : OverSpecGrpGaloisData F} {φ : MatrixMvPolynomialMatrixZeroLocus A →+ MatrixMvPolynomialMatrixZeroLocus B} (hφ : CommuteSubmoduleCompletionData φ) :
    CommuteSubmoduleCompletionData (-φ) := by
  rw [MvPolynomialAlgebraicNumbers.iffOverPullback] at hφ ⊢
  obtain ⟨f, hf⟩ := hφ
  refine ⟨f⁻¹, fun P s h₁ h₂ => ?_⟩
  rw [GrpObj.comp_inv, ← hf P s h₁ h₂]
  rfl

end AllData
