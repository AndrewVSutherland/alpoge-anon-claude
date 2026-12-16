module
public import P.FaltingsHeightBounds.NeronModels.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron.IsNeronSubalgebraCondition
open CategoryTheory AlgebraicGeometry NumberField

def AbelianVarietySmoothModelCondition_5 : Prop := ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : AbelianVariety L)
  (𝒩 : SmoothModel A R) (O : Type) [CommRing O] [IsLocalRing O] (ι : O →+* A.functionField)
  (h : Spec (.of O) ⟶ 𝒩.left), Spec.map (CommRingCat.ofHom ι) ≫ h =
    A.toOver.left.fromSpecStalk (genericPoint _) ≫ 𝒩.generic → ∃ z, 𝒩.localRing z ⊆ Set.range ι

def AbelianVarietyValuationSubring : Prop := ∀ (L : Type) [Field L] (A : AbelianVariety L) (O : ValuationSubring A.functionField),
  (∀ c : L, algebraMap L A.functionField c ∈ O) → ∃ h : Spec (.of O) ⟶ A.toOver.left,
    Spec.map (CommRingCat.ofHom O.subtype) ≫ h = A.toOver.left.fromSpecStalk (genericPoint _)

def NumberFieldSubmonoidCondition : Prop := ∀ (L R K : Type) [Field L] [NumberField L] [CommRing R] [Algebra (𝓞 L) R]
  [Algebra R L] [IsScalarTower (𝓞 L) R L] (S : Submonoid (𝓞 L)) [IsLocalization S R] [Field K] [Algebra L K]
  (O : Subalgebra (𝓞 L) K), IsSmoothPlace L O → (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
  (∃ c : L, algebraMap L K c ∉ O) → ∀ F : Finset K,
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (ι : B →+* K), Algebra.Smooth R B ∧ Function.Injective ι ∧
    (∀ r : R, ι (algebraMap R B r) = algebraMap L K (algebraMap R L r)) ∧ (∀ b, ι b ∈ O) ∧
    ∀ x ∈ F, ∃ c : L, c ≠ 0 ∧ ∃ b, algebraMap L K c * x = ι b

def NumberFieldSubmonoidCondition_3 : Prop := ∀ (L R : Type) [Field L] [NumberField L] [CommRing R] [Algebra (𝓞 L) R] [Algebra R L]
  [IsScalarTower (𝓞 L) R L] (S : Submonoid (𝓞 L)) [IsLocalization S R] (A : AbelianVariety L)
  (𝒩 : SmoothModel A R), 𝒩.IsNeronInProof → ∀ O : Subalgebra (𝓞 L) A.functionField, IsSmoothPlace L O →
    (∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O) → (∃ c : L, algebraMap L A.functionField c ∉ O) →
    ∃ h : Spec (.of O) ⟶ 𝒩.left,
      Spec.map (CommRingCat.ofHom O.val.toRingHom) ≫ h = A.toOver.left.fromSpecStalk (genericPoint _) ≫ 𝒩.generic

def ArithmeticAbelianHeightsCondition_279 : Prop := NumberFieldSubmonoidCondition → NumberFieldSubmonoidCondition_3

theorem isLocalRingInProof {L K : Type} [Field L] [Field K] [Algebra L K] {O : Subalgebra (𝓞 L) K}
    (hO : IsSmoothPlace L O) : IsLocalRing O :=
  inferInstanceAs (IsLocalRing ({ O.toSubring with mem_or_inv_mem' := hO.1 } : ValuationSubring K))

theorem neron (hc : AbelianVarietySmoothModelCondition_5) (hk : AbelianVarietyValuationSubring) (hvImpl : NumberFieldSubmonoidCondition_3) : Neron.IsNeronSubalgebraCondition := by
  intro L R _ _ _ _ _ _ S _ A 𝒩 hN O hO hR
  by_cases hL : ∀ c : L, algebraMap L A.functionField c ∈ O
  · let O' : ValuationSubring A.functionField := { O.toSubring with mem_or_inv_mem' := hO.1 }
    obtain ⟨h, hh⟩ := hk L A O' hL
    obtain ⟨z, hz⟩ := hc L R A 𝒩 O' O'.subtype (h ≫ 𝒩.generic) (by rw [← Category.assoc, hh])
    exact ⟨z, hz.trans (by rintro _ ⟨y, rfl⟩; exact y.2)⟩
  · push_neg at hL
    obtain ⟨h, hh⟩ := hvImpl L R S A 𝒩 hN O hO hR hL
    haveI := isLocalRingInProof hO
    obtain ⟨z, hz⟩ := hc L R A 𝒩 O O.val.toRingHom h hh
    exact ⟨z, hz.trans (by rintro _ ⟨y, rfl⟩; exact y.2)⟩

end Arithmetic.AbelianHeights.Neron.IsNeronSubalgebraCondition
