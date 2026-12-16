import Mathlib

universe u v w x

variable {R : Type u} {S : Type v} {S' : Type w} {N : Type x}
variable [CommRing R] [CommRing S] [CommRing S'] [AddCommGroup N]
variable [Algebra R S] [Algebra R S'] [Algebra S S']
variable [IsScalarTower R S S']
variable [Module R N] [Module S N] [Module S' N]
variable [IsScalarTower R S N] [IsScalarTower S S' N] [IsScalarTower R S' N]

namespace Derivation

private theorem isUnit_smulEnd_of_mem_submonoid (M : Submonoid S) [IsLocalization M S'] (y : M) :
    IsUnit ((algebraMap S (Module.End S N)) (y : S)) := by
  obtain ⟨u, hu⟩ := IsLocalization.map_units (M := M) S' y
  have hcomm : ∀ (s : S) (c : S') (n : N), c • s • n = s • c • n := by
    intro s c n
    rw [← IsScalarTower.algebraMap_smul S' s n, ← IsScalarTower.algebraMap_smul S' s (c • n),
      smul_smul, smul_smul, mul_comm]
  have h1 : ∀ n : N, (y : S) • (((u⁻¹ : S'ˣ) : S') • n) = n := by
    intro n
    rw [← IsScalarTower.algebraMap_smul S' (y : S) (((u⁻¹ : S'ˣ) : S') • n), ← hu, smul_smul,
      u.mul_inv, one_smul]
  have h2 : ∀ n : N, ((u⁻¹ : S'ˣ) : S') • ((y : S) • n) = n := by
    intro n
    rw [← IsScalarTower.algebraMap_smul S' (y : S) n, ← hu, smul_smul, u.inv_mul, one_smul]
  exact ⟨⟨(algebraMap S (Module.End S N)) (y : S),
    { toFun := fun n => ((u⁻¹ : S'ˣ) : S') • n
      map_add' := fun a b => smul_add _ _ _
      map_smul' := fun s n => hcomm s ((u⁻¹ : S'ˣ) : S') n },
    LinearMap.ext fun n => h1 n, LinearMap.ext fun n => h2 n⟩, rfl⟩

private theorem exists_localizedDerivation (D : Derivation R S N) (M : Submonoid S)
    [IsLocalization M S'] :
    ∃ D' : Derivation R S' N, ∀ s : S, D' (algebraMap S S' s) = D s := by
  have hu : ∀ y : M, IsUnit ((algebraMap S (Module.End S N)) (y : S)) := fun y =>
    isUnit_smulEnd_of_mem_submonoid (S' := S') M y
  have : IsLocalizedModule M (KaehlerDifferential.map R R S S') := inferInstance
  refine ⟨(LinearMap.extendScalarsOfIsLocalization M S'
      (IsLocalizedModule.lift M (KaehlerDifferential.map R R S S')
        D.liftKaehlerDifferential hu)).compDer (KaehlerDifferential.D R S'), fun s => ?_⟩
  show IsLocalizedModule.lift M (KaehlerDifferential.map R R S S') D.liftKaehlerDifferential hu
      (KaehlerDifferential.D R S' (algebraMap S S' s)) = D s
  have key : IsLocalizedModule.lift M (KaehlerDifferential.map R R S S')
        D.liftKaehlerDifferential hu
        (KaehlerDifferential.map R R S S' (KaehlerDifferential.D R S s))
      = D.liftKaehlerDifferential (KaehlerDifferential.D R S s) :=
    LinearMap.congr_fun
      (IsLocalizedModule.lift_comp M (KaehlerDifferential.map R R S S')
        D.liftKaehlerDifferential hu) (KaehlerDifferential.D R S s)
  rw [← KaehlerDifferential.map_D R R S S' s, key]
  exact D.liftKaehlerDifferential_comp_D s

noncomputable def extendToLocalizationInProof (D : Derivation R S N) (M : Submonoid S)
    [IsLocalization M S'] : Derivation R S' N :=
  (exists_localizedDerivation (S' := S') D M).choose

@[simp]
theorem extendToLocalization_algebraMap (D : Derivation R S N) (M : Submonoid S)
    [IsLocalization M S'] (s : S) :
    (D.extendToLocalizationInProof (S' := S') M) (algebraMap S S' s) = D s :=
  (exists_localizedDerivation (S' := S') D M).choose_spec s

omit [Algebra R S] [IsScalarTower R S S'] [Module S N] [IsScalarTower R S N] [IsScalarTower S S' N]
  [IsScalarTower R S' N] in
theorem ext_on_localization (M : Submonoid S) [IsLocalization M S']
    {D₁ D₂ : Derivation R S' N}
    (h : ∀ s : S, D₁ (algebraMap S S' s) = D₂ (algebraMap S S' s)) : D₁ = D₂ := by
  refine Derivation.ext fun z => ?_
  obtain ⟨⟨a, m⟩, hz⟩ := IsLocalization.surj (M := M) z
  have h1 : D₁ (z * algebraMap S S' (m : S)) = D₂ (z * algebraMap S S' (m : S)) := by
    rw [hz]; exact h a
  rw [D₁.leibniz, D₂.leibniz, h (m : S)] at h1
  have h2 : (algebraMap S S' (m : S)) • D₁ z = (algebraMap S S' (m : S)) • D₂ z :=
    add_left_cancel h1
  obtain ⟨u, hu⟩ := IsLocalization.map_units (M := M) S' m
  have h3 : ((u⁻¹ : S'ˣ) : S') • ((algebraMap S S' (m : S)) • D₁ z)
      = ((u⁻¹ : S'ˣ) : S') • ((algebraMap S S' (m : S)) • D₂ z) := by rw [h2]
  rwa [smul_smul, smul_smul, ← hu, u.inv_mul, one_smul, one_smul] at h3

theorem eq_extendToLocalization (D : Derivation R S N) (M : Submonoid S) [IsLocalization M S']
    (D' : Derivation R S' N) (h : ∀ s : S, D' (algebraMap S S' s) = D s) :
    D' = D.extendToLocalizationInProof (S' := S') M :=
  ext_on_localization M fun s => by rw [h s, extendToLocalization_algebraMap]

private theorem exists_derivation_on_localized_ring (D : Derivation R S S) (M : Submonoid S)
    [IsLocalization M S'] :
    ∃ D' : Derivation R S' S', ∀ s : S,
      D' (algebraMap S S' s) = algebraMap S S' (D s) := by
  obtain ⟨D', hD'⟩ :=
    exists_localizedDerivation (S' := S') (N := S') ((Algebra.linearMap S S').compDer D) M
  exact ⟨D', fun s => hD' s⟩

noncomputable def localizeRingDerivation (D : Derivation R S S) (M : Submonoid S)
    [IsLocalization M S'] : Derivation R S' S' :=
  (exists_derivation_on_localized_ring (S' := S') D M).choose

@[simp]
theorem localizeRingDerivation_algebraMap (D : Derivation R S S) (M : Submonoid S)
    [IsLocalization M S'] (s : S) :
    (D.localizeRingDerivation (S' := S') M) (algebraMap S S' s) = algebraMap S S' (D s) :=
  (exists_derivation_on_localized_ring (S' := S') D M).choose_spec s

theorem exists_clear_derivation_denominators (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential R S)] (D : Derivation R S S') :
    ∃ (m : M) (D₀ : Derivation R S S), ∀ s : S,
      algebraMap S S' (m : S) * D s = algebraMap S S' (D₀ s) := by
  obtain ⟨ψ, m, hψ⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule
    M (Algebra.linearMap S S') D.liftKaehlerDifferential
  refine ⟨m, LinearMap.compDer ψ (KaehlerDifferential.D R S), fun s => ?_⟩
  have h1 : algebraMap S S' (ψ (KaehlerDifferential.D R S s))
      = (m : S) • D.liftKaehlerDifferential (KaehlerDifferential.D R S s) :=
    LinearMap.congr_fun hψ (KaehlerDifferential.D R S s)
  rw [Derivation.liftKaehlerDifferential_comp_D, Algebra.smul_def] at h1
  exact h1.symm

theorem exists_clear_localized_derivation_denominators (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential R S)] (D : Derivation R S' S') :
    ∃ (m : M) (D₀ : Derivation R S S), ∀ s : S,
      algebraMap S S' (m : S) * D (algebraMap S S' s) = algebraMap S S' (D₀ s) := by
  obtain ⟨m, D₀, h⟩ := exists_clear_derivation_denominators (S' := S') M (D.compAlgebraMap S)
  exact ⟨m, D₀, fun s => h s⟩

end Derivation
