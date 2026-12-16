module
public import P.FaltingsHeightBounds.HeightConjectureDefs.TopFormModel
public import P.FaltingsHeightBounds.HeightConjectureDefs.AbelianVariety

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Height Module
open scoped nonZeroDivisors

section SubgroupCoreConditionCondition
variable (L : Type) {K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

def RegularOn (R : Set K) (ω : ⋀[K]^g Ω[K⁄L]) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K) (f : Fin n → Fin g → K), (∀ j, a j ∈ R ∧ ∀ i, f j i ∈ R) ∧
    ω = ∑ j, a j • exteriorPower.ιMulti K g fun i => KaehlerDifferential.D L K (f j i)

def IsSmoothPlace (O : Subalgebra (𝓞 L) K) : Prop :=
  (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ Algebra.EssFiniteType (𝓞 L) O ∧ Algebra.FormallySmooth (𝓞 L) O

def smoothMultipliers (R : Type) [CommRing R] [Algebra R L] (ω : ⋀[K]^g Ω[K⁄L]) : Set L :=
  {c | ∀ O, IsSmoothPlace L O → (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
    RegularOn L O (algebraMap L K c • ω)}
end SubgroupCoreConditionCondition

variable {L : Type} [Field L]

structure SmoothModel (A : AbelianVariety L) (R : Type) [CommRing R] [Algebra R L] where
  left : Scheme.{0}
  hom : left ⟶ Spec (.of R)
  smooth : Smooth hom
  separated : IsSeparated hom
  quasiCompact : QuasiCompact hom
  generic : A.toOver.left ⟶ left
  isPullback : IsPullback generic A.toOver.hom hom (Spec.map (CommRingCat.ofHom (algebraMap R L)))

namespace SmoothModel
variable {A : AbelianVariety L} {R : Type} [CommRing R] [Algebra R L] (𝒩 : SmoothModel A R)

def IsNeronInProof : Prop := ∀ (Y Y' : Scheme.{0}) (y : Y ⟶ Spec (.of R)) (y' : Y' ⟶ Spec (.of L)) (j : Y' ⟶ Y),
  Smooth y → IsPullback j y' y (Spec.map (CommRingCat.ofHom (algebraMap R L))) →
    ∀ φ : Y' ⟶ A.toOver.left, φ ≫ A.toOver.hom = y' → ∃! f : Y ⟶ 𝒩.left, f ≫ 𝒩.hom = y ∧ j ≫ f = φ ≫ 𝒩.generic

def localRing (z : 𝒩.left) : Set A.functionField :=
  {x | ∃ (U : 𝒩.left.Opens) (_ : z ∈ U) (_ : Nonempty (𝒩.generic ⁻¹ᵁ U)) (s : Γ(𝒩.left, U)),
    x = A.toOver.left.germToFunctionField (𝒩.generic ⁻¹ᵁ U) (𝒩.generic.app U s)}

def multipliersInProof {g : ℕ} (ω : ⋀[A.functionField]^g Ω[A.functionField⁄L]) : Set L :=
  {c | ∀ z, RegularOn L (𝒩.localRing z) (algebraMap L A.functionField c • ω)}
end SmoothModel

def NumberFieldSubmonoidCondition_2 (P : ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : AbelianVariety L),
    SmoothModel A R → Prop) : Prop :=
  ∀ (L R : Type) [Field L] [NumberField L] [CommRing R] [Algebra (𝓞 L) R] [Algebra R L] [IsScalarTower (𝓞 L) R L]
    (S : Submonoid (𝓞 L)) [IsLocalization S R] (A : AbelianVariety L) (𝒩 : SmoothModel A R), P L R A 𝒩

def IsNeronIsProperCondition : Prop := NumberFieldSubmonoidCondition_2 fun L R _ _ _ A 𝒩 => 𝒩.IsNeronInProof ∨ IsProper 𝒩.hom →
  ∀ g, finrank A.functionField Ω[A.functionField⁄L] = g → ∀ ω : ⋀[A.functionField]^g Ω[A.functionField⁄L],
    𝒩.multipliersInProof ω = smoothMultipliers L R ω

variable [NumberField L]

def DegreeBelowInProof {K L' : Type} [Field K] [Algebra L K] [Field L'] [NumberField L'] {g : ℕ} (m : TopFormModel L K g)
    (𝔞 : Set L') (H : ℝ) : Prop := ∃ I : FractionalIdeal (𝓞 L')⁰ L', I ≠ 0 ∧ (I : Set L') = 𝔞 ∧
  -(Real.log (FractionalIdeal.absNorm I) / finrank ℚ L' +
    (∑ s : L →+* ℂ, Real.log (m.eNNReal s).toReal / 2) / finrank ℚ L) ≤ H

def Eventually (L K : Type) [Field L] [Field K] [Algebra L K]
    (P : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], Prop) : Prop :=
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : L →+* L₁), ∀ (L' K' : Type) [Field L'] [NumberField L']
    [Field K'] [Algebra L' K'] [Algebra K K'] (b : L₁ →+* L'),
    IsCompositum (b.comp a) (algebraMap L K) (algebraMap L' K') (algebraMap K K') → P L' K'

def IntermediateFieldAlgebraicClosure_2 (C : ℕ → ℕ → ℕ → ℕ) (P : ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K),
    TopFormModel K A.functionField A.dim → ℝ → Prop) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K),
    A.MatrixDimCondition_2 → ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.AlgebraicClosureIsInertiaAtCondition w) →
    ∀ m : TopFormModel K A.functionField A.dim, m.Regular → P K A m (((A.dim : ℝ) / 2 + 1 / (n + 1 : ℝ)) *
      ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) +
        C A.dim n (finrank ℚ K))

def EventuallyFunctionFieldCondition (C : ℕ → ℕ → ℕ → ℕ) : Prop := IntermediateFieldAlgebraicClosure_2 C fun K _ _ A m H =>
  Eventually K A.functionField fun L' K' _ _ _ _ _ =>
    DegreeBelowInProof m (smoothMultipliers L' (𝓞 L') (m.algebraMapCoeff L' K')) H

def NumberFieldAbelianVarietyCondition_7 (C : ℕ → ℕ → ℕ → ℕ) : Prop := IntermediateFieldAlgebraicClosure_2 C fun K _ _ A m H =>
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁), ∀ (L' : Type) [Field L'] [NumberField L']
    (b : L₁ →+* L') (A' : AbelianVariety L') [Algebra A.functionField A'.functionField],
    IsCompositum (b.comp a) (algebraMap K _) (algebraMap L' _) (algebraMap A.functionField A'.functionField) →
      ∀ 𝒩 : SmoothModel A' (𝓞 L'), 𝒩.IsNeronInProof ∨ IsProper 𝒩.hom →
        DegreeBelowInProof m (𝒩.multipliersInProof (m.algebraMapCoeff L' A'.functionField)) H

end Arithmetic.AbelianHeights.Neron
