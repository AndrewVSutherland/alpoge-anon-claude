module
public import P.FaltingsHeightBounds.NeronModels.KeyPresheaf
public import P.FaltingsHeightBounds.NeronModels.HaveIIsFractionRing2
public import P.FaltingsHeightBounds.NeronModels.HaveIIsFractionRing
public import P.FaltingsHeightBounds.NeronModels.SmoothSmooth

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.Neron

namespace SubalgebraFunctionFieldCondition

open CategoryTheory AlgebraicGeometry Limits NumberField

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety L} (𝒩 : SmoothModel A R)

theorem smoothSmooth_2 [IsDomain R] (injectiveAlgebraMap_25 : Function.Injective (algebraMap R L)) (z : 𝒩.left) :
    specIdentityGenericPoint 𝒩 ⤳ z := by
  have : Smooth 𝒩.hom := 𝒩.smooth
  have hbot : (⊥ : PrimeSpectrum R) ⤳ 𝒩.hom z := (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
  obtain ⟨z', hExpIdentity_73, hz'⟩ := Flat.generalizingMap 𝒩.hom hbot
  let η : Spec (.of L) := (⊥ : PrimeSpectrum L)
  have hη : Spec.map (CommRingCat.ofHom (algebraMap R L)) η = 𝒩.hom z' := by
    rw [hz']
    apply PrimeSpectrum.ext
    exact Ideal.comap_bot_of_injective _ injectiveAlgebraMap_25
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback z' η hη.symm
  let e := 𝒩.isPullback.isoPullback
  have hy : 𝒩.generic (e.inv w) = z' := by
    rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst, hw]
  rw [← hy] at hExpIdentity_73
  exact ((genericPoint_specializes (e.inv w)).map 𝒩.generic.continuous).trans hExpIdentity_73

theorem localRingEqRange {z : 𝒩.left} (h : specIdentityGenericPoint 𝒩 ⤳ z) :
    𝒩.localRing z = Set.range (presheafStalk 𝒩 h).hom := by
  ext x
  constructor
  · rintro ⟨U, hz, hNeInProof, s, rfl⟩
    exact ⟨_, presheafStalkEqToOver 𝒩 h U hz s⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨U, hz, s, rfl⟩ := TopCat.Presheaf.germ_exist _ t
    exact ⟨U, hz, ⟨⟨genericPoint _, h.mem_open U.isOpen hz⟩⟩, s, presheafStalkEqToOver 𝒩 h U hz s⟩

theorem neron (hI : IsDomainIsFractionRingCondition_4) (hF : IsDomainIsFractionRingCondition) (hS : AbelianVarietySmoothModelCondition_3) (hC : AbelianVarietySmoothModelCondition_2) :
    SubalgebraFunctionFieldCondition := by
  intro L R _ _ _ _ _ _ S _ A 𝒩 z
  have : Nontrivial R := (algebraMap R L).domain_nontrivial
  have h0 : (0 : 𝓞 L) ∉ S := fun h =>
    not_isUnit_zero (M₀ := R) (by simpa using IsLocalization.map_units R (⟨0, h⟩ : S))
  have hS0 : S ≤ nonZeroDivisors (𝓞 L) := le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors R hS0
  have : IsFractionRing R L := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization S R L
  have h := smoothSmooth_2 𝒩 (IsFractionRing.injective R L) z
  let φ := (presheafStalk 𝒩 h).hom
  have hc (r : R) : φ ((commRingCatPresheaf 𝒩 z).hom r) = algebraMap L A.functionField (algebraMap R L r) :=
    hC L R A 𝒩 z h r
  have hOneBound_27 (c : 𝓞 L) :
      φ ((commRingCatPresheaf 𝒩 z).hom (algebraMap (𝓞 L) R c)) = algebraMap (𝓞 L) A.functionField c := by
    rw [hc, ← IsScalarTower.algebraMap_apply (𝓞 L) R L, ← IsScalarTower.algebraMap_apply (𝓞 L) L]
  let O : Subalgebra (𝓞 L) A.functionField :=
    { φ.range with algebraMap_mem' := fun c => ⟨_, hOneBound_27 c⟩ }
  have hmem (t : 𝒩.left.presheaf.stalk z) : φ t ∈ O := ⟨t, rfl⟩
  let g : 𝒩.left.presheaf.stalk z →+* O := φ.codRestrict O hmem
  have hg : Function.Bijective g :=
    ⟨fun a b hab => hI L R A 𝒩 z h (congrArg Subtype.val hab), fun ⟨_, t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩
  letI := stalkAlgebraImpl 𝒩 z
  letI : Algebra (𝓞 L) (𝒩.left.presheaf.stalk z) :=
    ((algebraMap R (𝒩.left.presheaf.stalk z)).comp (algebraMap (𝓞 L) R)).toAlgebra
  haveI : IsScalarTower (𝓞 L) R (𝒩.left.presheaf.stalk z) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hE, flatAlgebraMap⟩ := hS L R A 𝒩 z
  haveI : Algebra.EssFiniteType (𝓞 L) R := .of_isLocalization R S
  haveI : Algebra.FormallySmooth (𝓞 L) R := .of_isLocalization S
  haveI := Algebra.EssFiniteType.comp (𝓞 L) R (𝒩.left.presheaf.stalk z)
  haveI := Algebra.FormallySmooth.comp (𝓞 L) R (𝒩.left.presheaf.stalk z)
  let e : 𝒩.left.presheaf.stalk z ≃ₐ[𝓞 L] O :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective g hg) fun c => Subtype.ext (hOneBound_27 c)
  refine ⟨O, ⟨IsLocalRing.of_surjective' g hg.2, ?_, .of_surjective e.toAlgHom e.surjective, .of_equiv e⟩,
    ?_, fun r => ⟨_, hc r⟩⟩
  · refine (_root_.isLocalization_iff _ _).mpr ⟨?_, fun x => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
    · rintro ⟨y, hy⟩
      exact IsUnit.mk0 _ fun h0 => nonZeroDivisors.ne_zero hy (Subtype.ext h0)
    · obtain ⟨a, b, hb, hab⟩ := hF L R A 𝒩 z h x
      exact ⟨⟨g a, g b, mem_nonZeroDivisors_of_ne_zero fun h0 => hb (congrArg Subtype.val h0)⟩, hab⟩
    · rw [Subtype.ext hab]
  · rw [localRingEqRange 𝒩 h]
    rfl

end SubalgebraFunctionFieldCondition

public theorem neronSmoothSmooth : SubalgebraFunctionFieldCondition :=
  SubalgebraFunctionFieldCondition.neron SubalgebraFunctionFieldCondition.haveIIsFractionRing_2 SubalgebraFunctionFieldCondition.haveIIsFractionRing_3
    SubalgebraFunctionFieldCondition.smoothSmooth SubalgebraFunctionFieldCondition.keyPresheaf

end Arithmetic.AbelianHeights.Neron
