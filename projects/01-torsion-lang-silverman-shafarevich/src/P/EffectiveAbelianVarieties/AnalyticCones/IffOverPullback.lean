import P.EffectiveAbelianVarieties.EtaleCoordinates.FoundationsLemmas2
import P.EffectiveAbelianVarieties.AnalyticCones.XIdentityEqSpecMap
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap2

namespace AllData.MvPolynomialAlgebraicNumbers

open AlgebraicNumberSetting CategoryTheory AlgebraicGeometry Limits MonObj

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

variable {i : K →+* F} {a : K →+* R} {b : F →+* R}
end

variable {K F : snocLast}

theorem iffOverPullback {A : OverSpecGrpGaloisData K} {B : OverSpecGrpGaloisData F} {φ : MatrixMvPolynomialMatrixZeroLocus A →+ MatrixMvPolynomialMatrixZeroLocus B} : CommuteSubmoduleCompletionData φ ↔
    ∃ f : Over.mk (pullback.snd A.X.hom (specMapImpl (algebraMap K AlgebraicNumbers)) ≫ specMapImpl (algebraMap F AlgebraicNumbers))
      ⟶ B.X, ∀ (P : MatrixMvPolynomialMatrixZeroLocus A) (s : spec (algebraMap F AlgebraicNumbers) ⟶ _),
      s.left ≫ pullback.fst _ _ = P.xIdentity_2 → s.left ≫ pullback.snd _ _ = 𝟙 _ → (φ P).hom = s ≫ f :=
  ⟨fun ⟨f, hf, h⟩ => ⟨Over.homMk f hf, fun P s h₁ h₂ => Over.OverMorphism.ext (h P s.left h₁ h₂)⟩,
    fun ⟨f, h⟩ => ⟨f.left, Over.w f, fun P s h₁ h₂ => congrArg CommaMorphism.left
      (h P (Over.homMk s ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h₂).trans (Category.id_comp _)))) h₁ h₂)⟩⟩

end AllData.MvPolynomialAlgebraicNumbers
