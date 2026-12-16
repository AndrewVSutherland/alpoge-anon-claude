import P.EffectiveAbelianVarieties.EtaleCoordinates.FoundationsLemmas
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap2
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.FinrankBound

namespace AllData

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain AlgebraicNumberSetting
section Points
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

end Points

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

end Points

variable {K F : snocLast}

def CommuteSubmoduleCompletionData {A : OverSpecGrpGaloisData K} {B : OverSpecGrpGaloisData F} (φ : MatrixMvPolynomialMatrixZeroLocus A →+ MatrixMvPolynomialMatrixZeroLocus B) : Prop :=
  ∃ f : pullback A.X.hom (specMapImpl (algebraMap K AlgebraicNumbers)) ⟶ B.X.left,
    f ≫ B.X.hom = pullback.snd _ _ ≫ specMapImpl (algebraMap F AlgebraicNumbers) ∧
    ∀ (P : MatrixMvPolynomialMatrixZeroLocus A) (s : Spec (.of AlgebraicNumbers) ⟶ pullback A.X.hom (specMapImpl (algebraMap K AlgebraicNumbers))),
      s ≫ pullback.fst _ _ = P.xIdentity_2 → s ≫ pullback.snd _ _ = 𝟙 _ → (φ P).xIdentity_2 = s ≫ f

structure AlgSmulPointsData {A B : OverSpecGrpGaloisData K} (φ : MatrixMvPolynomialMatrixZeroLocus A →+ MatrixMvPolynomialMatrixZeroLocus B) : Prop where
  alg : CommuteSubmoduleCompletionData φ
  smul : ∀ (g : DualCondition K) P, φ (g • P) = g • φ P

attribute [instance] RankMatrixCondition.prime

variable [NumberField K]
end AllData
