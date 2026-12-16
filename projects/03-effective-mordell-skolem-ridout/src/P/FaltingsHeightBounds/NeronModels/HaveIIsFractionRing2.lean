module
public import P.FaltingsHeightBounds.NeronModels.IsSchemeTheoreticallyDominantSpec

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.Neron.SubalgebraFunctionFieldCondition

open CategoryTheory AlgebraicGeometry Limits

public theorem haveIIsFractionRing_3 : IsDomainIsFractionRingCondition := by
  intro L R _ _ _ _ _ A 𝒩 z h x
  haveI := isAffineHomSpecIdentity 𝒩
  have injectiveAlgebraMap_25 := IsFractionRing.injective R L
  obtain ⟨_, ⟨U, hU, rfl⟩, hzUImpl, -⟩ :=
    𝒩.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  let V := 𝒩.generic ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage 𝒩.generic
  haveI : Nonempty V := ⟨⟨_, h.mem_open U.isOpen hzUImpl⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen A.toOver.left V hV
  have hiso := isIso_pushoutSection_of_isAffineOpen 𝒩.isPullback (US := ⊤)
    (UT := Spec.map (CommRingCat.ofHom (algebraMap R L)) ⁻¹ᵁ ⊤) (UX := U) (UY := V)
    le_rfl (by simp) (by simp [V]) (isAffineOpen_top _) (by simpa using isAffineOpen_top _) hU
  have hpo := (isIso_pushoutSection_iff ..).mp hiso
  let submoduleZMod_10 : CommRingCat.of R ⟶ Γ(𝒩.left, U) := (Scheme.ΓSpecIso (.of R)).inv ≫ 𝒩.hom.appLE ⊤ U (by simp)
  let fL : CommRingCat.of L ⟶ Γ(A.toOver.left, V) :=
    (Scheme.ΓSpecIso (.of L)).inv ≫ A.toOver.hom.appLE (Spec.map (CommRingCat.ofHom (algebraMap R L)) ⁻¹ᵁ ⊤) V
      (by simp)
  have hIsPushoutIdentity : IsPushout submoduleZMod_10 (CommRingCat.ofHom (algebraMap R L)) (𝒩.generic.app U) fL :=
    hpo.of_iso (Scheme.ΓSpecIso _) (Iso.refl _) (Scheme.ΓSpecIso _) (Iso.refl _) (by simp [submoduleZMod_10])
      (by
        rw [← Scheme.Hom.app_eq_appLE]
        exact Scheme.ΓSpecIso_naturality _)
      (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp, Scheme.Hom.app_eq_appLE])
      (by simp [fL])
  letI : Algebra R Γ(𝒩.left, U) := submoduleZMod_10.hom.toAlgebra
  letI : Algebra L Γ(A.toOver.left, V) := fL.hom.toAlgebra
  letI : Algebra Γ(𝒩.left, U) Γ(A.toOver.left, V) := (𝒩.generic.app U).hom.toAlgebra
  letI : Algebra R Γ(A.toOver.left, V) := (submoduleZMod_10 ≫ 𝒩.generic.app U).hom.toAlgebra
  haveI : IsScalarTower R Γ(𝒩.left, U) Γ(A.toOver.left, V) := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R L Γ(A.toOver.left, V) :=
    .of_algebraMap_eq fun r => congrArg (fun f => f.hom r) hIsPushoutIdentity.w
  have hIP : Algebra.IsPushout R Γ(𝒩.left, U) L Γ(A.toOver.left, V) :=
    CommRingCat.isPushout_iff_isPushout.mp hIsPushoutIdentity
  haveI := (Algebra.isLocalization_iff_isPushout (nonZeroDivisors R) L).mpr hIP
  let ι := algebraMap Γ(A.toOver.left, V) A.functionField
  let j := (𝒩.generic.app U).hom
  have hψ (s : Γ(𝒩.left, U)) : (presheafStalk 𝒩 h).hom (𝒩.left.presheaf.germ U z hzUImpl s) = ι (j s) :=
    presheafStalkEqToOver 𝒩 h U hzUImpl s
  have hunit (r : R) (hr : r ∈ nonZeroDivisors R) : ι (j (algebraMap R Γ(𝒩.left, U) r)) ≠ 0 := by
    have e1 : j (algebraMap R Γ(𝒩.left, U) r) = algebraMap L Γ(A.toOver.left, V) (algebraMap R L r) :=
      congrArg (fun f => f.hom r) hIsPushoutIdentity.w
    rw [e1]
    intro h0
    have hinj : Function.Injective (ι.comp (algebraMap L Γ(A.toOver.left, V))) := RingHom.injective _
    exact nonZeroDivisors.ne_zero hr
      ((injective_iff_map_eq_zero _).mp injectiveAlgebraMap_25 _ ((injective_iff_map_eq_zero _).mp hinj _ h0))
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors Γ(A.toOver.left, V)) x
  obtain ⟨⟨a0, measureInProof_2⟩, ha⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid Γ(𝒩.left, U) (nonZeroDivisors R)) a
  obtain ⟨⟨b0Impl, submoduleInProof_8⟩, hb⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid Γ(𝒩.left, U) (nonZeroDivisors R)) (b : Γ(A.toOver.left, V))
  obtain ⟨aevalMemSubmodule, hra, charZeroSubEqZero⟩ := Submonoid.mem_map.mp measureInProof_2.2
  obtain ⟨normLeC, depGt_2, hmb⟩ := Submonoid.mem_map.mp submoduleInProof_8.2
  have ha' : j a0 = a * j measureInProof_2 := ha.symm
  have hb' : j b0Impl = b * j submoduleInProof_8 := hb.symm
  have hb0Impl : ι (b : Γ(A.toOver.left, V)) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  refine ⟨𝒩.left.presheaf.germ U z hzUImpl (a0 * submoduleInProof_8), 𝒩.left.presheaf.germ U z hzUImpl (b0Impl * measureInProof_2), ?_, ?_⟩
  · rw [hψ, map_mul, hb', map_mul, map_mul, ← charZeroSubEqZero, ← hmb]
    exact mul_ne_zero (mul_ne_zero hb0Impl (hunit normLeC depGt_2)) (hunit aevalMemSubmodule hra)
  · rw [hψ, hψ]
    simp only [map_mul]
    rw [hb', ha']
    simp only [map_mul]
    rw [← hab]
    ring

end Arithmetic.AbelianHeights.Neron.SubalgebraFunctionFieldCondition
