import P.FaltingsHeightBounds.SemiabelianReduction.AbcAndLogarithmicRadicalBound
import P.FaltingsHeightBounds.SemiabelianReduction.GroupScheme

noncomputable section
namespace Arithmetic.AbelianHeights.Semiabelian
open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron

abbrev spec (k R : Type) [CommRing k] [CommRing R] [Algebra k R] : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))

def specMapImpl {k R S : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (ψ : R →ₐ[k] S) :
    spec k S ⟶ spec k R := Over.homMk (Spec.map (CommRingCat.ofHom (ψ : R →+* S))) (by
  simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap])

def valuationBound_3 (k R : Type) [Field k] [Fintype k] [CommRing R] [Algebra k R] (m : ℕ) : spec k R ⟶ spec k R :=
  specMapImpl (FiniteField.frobeniusAlgHom k R ^ m)

def PointCondition {k : Type} [CommRing k] (G : GroupScheme k) (n : ℕ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω], {P : spec k Ω ⟶ G.X | P ^ n = 1}.Finite

def LocallyOfFiniteTypeQuasiCompact {S : Scheme.{0}} (X : Over S) : Prop := LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom

def FiniteTypeRangeCondition {k R : Type} [Field k] [CommRing R] [Algebra k R] (f : R →ₐ[k] ValuationSubringIdealCondition_2 k) : Prop :=
  Algebra.FiniteType k R ∧ existsArithmeticAbelianHeights k ∈ f.range ∧ ∀ y, f y ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)

def TangentImpl : Prop := ∀ (k K : Type) [CommRing k] [Field K] [Algebra k K] (G : GroupScheme k) (n : ℕ)
  (v : spec k (DualNumber K) ⟶ G.X), (n : K) ≠ 0 → specMapImpl (TrivSqZeroExt.fstHom k K K) ≫ v = 1 → v ^ n = 1 → v = 1

def SubmoduleCondition_12 : Prop := ∀ (k : Type) [Field k] (Z : Over (Spec (.of k))), LocallyOfFiniteTypeQuasiCompact Z →
  (∀ (Ω : Type) [Field Ω] [Algebra k Ω], Finite (spec k Ω ⟶ Z)) ∨ ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R)
    (j : spec k R ⟶ Z) (f : R →ₐ[k] ValuationSubringIdealCondition_2 k), IsOpenImmersion j.left ∧ FiniteTypeRangeCondition f

def PointConditionSpecCondition : Prop := ∀ (k : Type) [Field k] (G : GroupScheme k) (n : ℕ), LocallyOfFiniteTypeQuasiCompact G.X → PointCondition G n ∨
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (j : spec k R ⟶ G.X) (f : R →ₐ[k] ValuationSubringIdealCondition_2 k),
    IsImmersion j.left ∧ j ^ n = 1 ∧ FiniteTypeRangeCondition f

def IsCommMonObjPointConditionCondition : Prop := ∀ (k : Type) [Field k] (G : GroupScheme k) [IsCommMonObj G.X] (n : ℕ), LocallyOfFiniteTypeQuasiCompact G.X →
  (n : k) ≠ 0 → PointCondition G n

def Lift : Prop := ∀ (k O K : Type) [CommRing k] [CommRing O] [IsDomain O] [ValuationRing O] [Field K] [Algebra k O]
  [Algebra k K] [Algebra O K] [IsScalarTower k O K] [IsFractionRing O K] (X : Over (Spec (.of k))), IsProper X.hom →
    Bijective fun P : spec k O ⟶ X => specMapImpl (IsScalarTower.toAlgHom k O K) ≫ P

def EtaleCoordinates_2 : Prop := ∀ (k Ω : Type) [CommRing k] [Field Ω] [Algebra k Ω] (X : Over (Spec (.of k)))
  (P : spec k Ω ⟶ X), LocallyOfFiniteType X.hom → ∃ s : Set Ω, s.Finite ∧
    ∀ σ τ : Ω →ₐ[k] Ω, specMapImpl σ ≫ P = specMapImpl τ ≫ P ↔ ∀ x ∈ s, σ x = τ x

def AbelianVarietySpecCondition : Prop := ∀ (k : Type) [Field k] [Fintype k] (B : AbelianVariety k) (m : ℕ)
  (x : spec k B.functionField ⟶ B.toOver), 0 < m → x.left = B.toOver.left.fromSpecStalk (genericPoint _) →
    ∃ j : B.functionField →ₐ[k] B.functionField, valuationBound_3 k _ m ≫ x = (specMapImpl j ≫ x) * x

def LangImpl : Prop := ∀ (k Ω : Type) [Field k] [Fintype k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (B : AbelianVariety k)
  (m : ℕ) (P : spec k Ω ⟶ B.toOver), 0 < m → ∃ Q, valuationBound_3 k Ω m ≫ Q = P * Q

def NumberFieldFinrankCondition : Prop := ∀ (k Ω : Type) [Field k] [Fintype k] [Field Ω] [Algebra k Ω] (B : AbelianVariety k)
  (O : ValuationSubring Ω), (∀ c, algebraMap k Ω c ∈ O) → ∃ N : Subgroup (spec k Ω ⟶ B.toOver),
    (∀ (σ τ : Ω →ₐ[k] Ω) Q, ArithmeticActionToGrpCondition O σ τ → (specMapImpl σ ≫ Q) / (specMapImpl τ ≫ Q) ∈ N) ∧
    ∀ (m : ℕ) c, 0 < m → valuationBound_3 k Ω m ≫ c = c → (c ∈ N → c = 1) ∧ ∀ (R : Type) [CommRing R] [Algebra k R]
      (j : spec k R ⟶ B.toOver) (f : R →ₐ[k] Ω), IsImmersion j.left → (∀ y, f y ∈ O) → (specMapImpl f ≫ j) / c ∈ N →
        ∃ g : R →ₐ[k] Ω, specMapImpl g ≫ j = c ∧ ∀ y, IsAlgebraic k (g y) ∧ f y - g y ∈ O.nonunits

def PrimeCharPCondition_185 : Prop := ∀ (k : Type) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (B : AbelianVariety k), PointCondition (.mk B.toOver) p

def SchemeSpecCondition : Prop := ∀ (R S : Type) [CommRing R] [CommRing S] (e : R →+* S) (G : GroupScheme R) (Y : Scheme.{0})
  (y : Y ⟶ Spec (.of S)) (y' : Y ⟶ Spec (.of R)), y ≫ Spec.map (CommRingCat.ofHom e) = y' →
    ∃ φ : (Over.mk y ⟶ (baseChangeImpl e G).X) ≃* (Over.mk y' ⟶ G.X), ∀ P, (φ P).left = P.left ≫ pullback.fst _ _

def PointConditionCondition_9 : Prop := ∀ (k : Type) [Field k] (T : GroupScheme k) (n : ℕ), IsTorus T → n ≠ 0 → PointCondition T n

def IsCommMonObjIsOpenImmersionCondition : Prop := ∀ (k : Type) [Field k] (G₀ G : GroupScheme k) [IsCommMonObj G.X] (j : G₀ ⟶ G) (n : ℕ),
  LocallyOfFiniteTypeQuasiCompact G.X → IsOpenImmersion j.hom.hom.left → PointCondition G₀ n → PointCondition G n

def IsCommMonObjPointConditionCondition_2 : Prop := ∀ (k : Type) [Field k] [Finite k] (G : GroupScheme k) [IsCommMonObj G.X] (n : ℕ),
  LocallyOfFiniteTypeQuasiCompact G.X → HasSemiabelianComponent G → n ≠ 0 → PointCondition G n

def AbelianVarietySmoothModelCondition_4 : Prop := ∀ (k R : Type) [Field k] [CommRing R] [Algebra R k] (A : AbelianVariety k)
  (𝒩 : SmoothModel A R) (law : GrpObj (Over.mk 𝒩.hom)), Injective (algebraMap R k) → MeasureMassUnivIntegrableData 𝒩 law →
    IsCommMonObj (Over.mk 𝒩.hom) ∧
      ∀ n : ℕ, 𝒩.generic ≫ (𝟙 (Over.mk 𝒩.hom) ^ n).left = (𝟙 A.toOver ^ n).left ≫ 𝒩.generic

def SchemeLocallyOfFiniteTypeCondition : Prop := ∀ (X Y : Scheme.{0}) (f : X ⟶ Y), LocallyOfFiniteType f →
  (∀ (Ω : Type) [Field Ω] (Q : Spec (.of Ω) ⟶ Y), {P | P ≫ f = Q}.Finite) → LocallyQuasiFinite f

def SubmoduleConditionTangentCondition : Prop := SubmoduleCondition_12 → PointConditionSpecCondition
def TangentLiftCondition : Prop := EssFiniteTypeDualNumberCondition → TangentImpl → PointConditionSpecCondition → IsCommMonObjPointConditionCondition
def LiftLangCondition_5 : Prop := EssFiniteTypeDualNumberCondition → IsFractionRingEssFiniteTypeCondition → AbelianVarietySpecCondition
def LiftLangCondition_2 : Prop := NumberFieldIsAlgClosureCondition → Lift → AbelianVarietySpecCondition → LangImpl
def DepConditionLiouvilleCondition : Prop := Lift → NumberFieldFinrankCondition
def EtaleCoordinatesLangCondition : Prop :=
  PrimeCharPCondition_135 → ValuationSubringInjectiveCondition_2 → PointConditionSpecCondition → EtaleCoordinates_2 → LangImpl → NumberFieldFinrankCondition → PrimeCharPCondition_185
def ArithmeticAbelianHeightsCondition_138 : Prop := SchemeSpecCondition → PointConditionCondition_9
def ArithmeticAbelianHeightsCondition_157 : Prop := IsCommMonObjPointConditionCondition → PrimeCharPCondition_185 → PointConditionCondition_9 → IsCommMonObjIsOpenImmersionCondition → IsCommMonObjPointConditionCondition_2
def ArithmeticAbelianHeightsCondition_140 : Prop := SchemeSpecCondition → AbelianVarietySmoothModelCondition_4
def ArithmeticAbelianHeightsCondition_91 : Prop := SchemeSpecCondition → IsCommMonObjPointConditionCondition → IsCommMonObjPointConditionCondition_2 → AbelianVarietySmoothModelCondition_4 → SchemeLocallyOfFiniteTypeCondition → NumberFieldAbelianVarietyCondition_6
def ArithmeticAbelianHeightsCondition_151 : Prop := SchemeSpecCondition → AbelianVarietySmoothModelCondition

end Arithmetic.AbelianHeights.Semiabelian
