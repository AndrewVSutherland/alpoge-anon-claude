module

public import P.ArtinLFunctions.GaloisRepresentations.NumberFieldIntermediateField
public import P.ArtinLFunctions.GaloisRepresentations.SubgroupGalIdentity
public import P.ArtinLFunctions.GaloisRepresentations.SubmoduleIdentity
public import P.ArtinLFunctions.GaloisRepresentations.AddIdentity
public import P.ArtinLFunctions.GaloisRepresentations.Representation
public import P.ArtinLFunctions.GaloisRepresentations.SubgroupGalIdentity2
public import P.ArtinLFunctions.ArtinLSeriesFactorization.ExpEqDedekindZeta2
public import P.ArtinLFunctions.GaloisRepresentations.KeyHeightOneSpectrum
public import P.ArtinLFunctions.GaloisRepresentations.HasProdGtIdeal
public import P.ArtinLFunctions.ArtinLSeriesFactorization.NormLeC
public import P.ArtinLFunctions.GaloisRepresentations.IsAlgebraicIdentity
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ArtinLSeries.RestrictMapQTheory

open NumberField

theorem characterEqZero_2 {G : Type} [Group G] [Fintype G] {H H' : Subgroup G} (h : H ≤ H') :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ : Representation ℂ G W),
      (∀ g, ρ.character g = subtypeToMonoidHom H (fun _ => 1) g - subtypeToMonoidHom H' (fun _ => 1) g) ∧
        Module.finrank ℂ ρ.invariants = 0 := by
  obtain ⟨W, i1Impl, i2Impl, i3Impl, ρ, hχ, h0⟩ := characterEqZero (representationInProof_2 (G := G)) (submoduleInProof_209 H')
    (submoduleInProof_209 H) (submoduleBound_54 h) (fun g => submoduleMembership_107 H' g) (fun g => submoduleMembership_107 H g)
    (fun y _ hy => fMemSubmodule_6 H' hy)
  refine ⟨W, i1Impl, i2Impl, i3Impl, ρ, fun g => ?_, h0⟩
  rw [hχ g, submoduleIdentity_131, submoduleIdentity_131]

theorem characterEqZero_3 {G : Type} [Group G] [Fintype G] (H₁ H₂ : Subgroup G) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ : Representation ℂ G W),
      (∀ g, ρ.character g = (subtypeToMonoidHom (H₁ ⊓ H₂) (fun _ => 1) g + subtypeToMonoidHom (H₁ ⊔ H₂) (fun _ => 1) g) -
        (subtypeToMonoidHom H₁ (fun _ => 1) g + subtypeToMonoidHom H₂ (fun _ => 1) g)) ∧
        Module.finrank ℂ ρ.invariants = 0 := by
  have hU : submoduleInProof_209 H₁ ⊔ submoduleInProof_209 H₂ ≤ submoduleInProof_209 (H₁ ⊓ H₂) :=
    sup_le (submoduleBound_54 inf_le_left) (submoduleBound_54 inf_le_right)
  have hm : ∀ g, ∀ x ∈ submoduleInProof_209 H₁ ⊔ submoduleInProof_209 H₂, representationInProof_2 g x ∈ submoduleInProof_209 H₁ ⊔ submoduleInProof_209 H₂ := by
    intro g x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup (submoduleMembership_107 H₁ g a ha) (submoduleMembership_107 H₂ g b hb)
  obtain ⟨W, i1Impl, i2Impl, i3Impl, ρ, hχ, h0⟩ := characterEqZero (representationInProof_2 (G := G))
    (submoduleInProof_209 H₁ ⊔ submoduleInProof_209 H₂) (submoduleInProof_209 (H₁ ⊓ H₂)) hU hm (fun g => submoduleMembership_107 _ g)
    (fun y _ hy => Submodule.mem_sup_left (fMemSubmodule_6 H₁ hy))
  refine ⟨W, i1Impl, i2Impl, i3Impl, ρ, fun g => ?_, h0⟩
  have hs := addIdentity_585 (representationInProof_2 g) (submoduleInProof_209 H₁) (submoduleInProof_209 H₂) (submoduleMembership_107 H₁ g)
    (submoduleMembership_107 H₂ g)
  rw [submoduleIdentity_156, submoduleIdentity_131, submoduleIdentity_131, submoduleIdentity_131] at hs
  rw [hχ g, submoduleIdentity_131]
  linear_combination (-1 : ℂ) * hs

section Log

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem subIdentity_204 (φ ψ : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    artinLSeries_6 (fun g => φ g - ψ g) s = artinLSeries_6 φ s - artinLSeries_6 ψ s := by
  have e : (fun g => φ g - ψ g) =
      fun g => ∑ b ∈ (Finset.univ : Finset Bool), (if b then (1 : ℂ) else -1) *
        (if b then φ else ψ) g := by
    funext g
    simp [Fintype.sum_bool, sub_eq_add_neg]
  rw [e, GalIsDedekindDomainTheory.sumIdentity_65 Finset.univ (fun b : Bool => if b then (1 : ℂ) else -1)
    (fun b => if b then φ else ψ) hs]
  simp [Fintype.sum_bool, sub_eq_add_neg]

theorem addIdentity_984 (φ ψ : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    artinLSeries_6 (fun g => φ g + ψ g) s = artinLSeries_6 φ s + artinLSeries_6 ψ s := by
  have e : (fun g => φ g + ψ g) =
      fun g => ∑ b ∈ (Finset.univ : Finset Bool), (1 : ℂ) * (if b then φ else ψ) g := by
    funext g
    simp [Fintype.sum_bool]
  rw [e, GalIsDedekindDomainTheory.sumIdentity_65 Finset.univ (fun _ : Bool => (1 : ℂ)) (fun b => if b then φ else ψ) hs]
  simp [Fintype.sum_bool]

end Log

theorem dedekindZetaEqExp_2 {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [IsGalois ℚ M] [Algebra K M] [IsGalois K M] {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      Complex.exp (artinLSeries_6 (K := ℚ) (L := M) (subtypeToMonoidHom (subgroupGal K M) (fun _ => 1)) s) := by
  rw [← GalIsDedekindDomainTheory.expEqDedekindZeta (L := M) hs]
  congr 1
  exact (GalIsDedekindDomainTheory.keyHeightOneSpectrum (M := M) (fun _ : Gal(M/K) => (1 : ℂ)) hs).symm

theorem dedekindZetaEqExp_3 {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M]
    [Algebra M₀ M] [IsGalois ℚ M] (K : IntermediateField ℚ M₀) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      Complex.exp (artinLSeries_6 (K := ℚ) (L := M) (subtypeToMonoidHom (subgroupGal_2 K M) (fun _ => 1)) s) := by
  haveI : IsGalois K M := IsGalois.tower_top_of_isGalois ℚ K M
  rw [dedekindZetaEqExp_2 (K := K) (M := M) hs, subgroupGalIdentity K]

theorem expIdentity_260 (h : RegularizedArtinHolomorphy) {M : Type} [Field M] [NumberField M]
    [IsGalois ℚ M] {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ Gal(M/ℚ) W) (h0 : Module.finrank ℂ ρ.invariants = 0) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ s : ℂ, 1 < s.re → Complex.exp (artinLSeries_6 (isCyclotomicExtensionGalEquivZMod ρ) s) = f s := by
  obtain ⟨hex, hP⟩ := h ℚ M W ρ
  choose P hPv using hex
  obtain ⟨f, hf, hprodImpl⟩ := hP P hPv
  refine ⟨f, hf, fun s hs => ?_⟩
  have h1 := hprodImpl s hs
  rw [h0, pow_zero, div_one] at h1
  exact (GalIsDedekindDomainTheory.hasProdGtIdeal ρ P hPv hs).unique h1

theorem haveIIsGalois (h : RegularizedArtinHolomorphy) : NumberFieldDifferentiableCondition_5 := by
  intro K L _ _ _ _ _
  obtain ⟨M, _, _, _, _, _, _, _⟩ := MulLeMulOfNonnegLeftCeilMonoTheory.isAlgebraicIdentity K L
  haveI : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  obtain ⟨W, _, _, _, ρ, hχ, h0⟩ := characterEqZero_2 (algebraMapAlgebraMapApplyLe (K := K) (L := L) (M := M))
  obtain ⟨f, hf, hfe⟩ := expIdentity_260 h ρ h0
  refine ⟨f, hf, fun s hs => ?_⟩
  rw [dedekindZetaEqExp_2 (K := L) (M := M) hs, dedekindZetaEqExp_2 (K := K) (M := M) hs, ← hfe s hs,
    ← Complex.exp_add]
  congr 1
  have hc : isCyclotomicExtensionGalEquivZMod ρ = fun g => subtypeToMonoidHom (subgroupGal L M) (fun _ => 1) g -
      subtypeToMonoidHom (subgroupGal K M) (fun _ => 1) g := funext fun g => hχ g
  rw [hc, subIdentity_204 _ _ hs]
  ring

theorem clearExpIdentity (h : RegularizedArtinHolomorphy) : NumberFieldIntermediateField_7 := by
  intro M₀ _ _ K₁ K₂
  obtain ⟨M, _, _, hInvariants, _, hOneMulVecIdentity, _, hInvariants_2⟩ := MulLeMulOfNonnegLeftCeilMonoTheory.isAlgebraicIdentity ℚ M₀
  clear hInvariants_2 hOneMulVecIdentity hInvariants
  obtain ⟨W, _, _, _, ρ, hχ, h0⟩ := characterEqZero_3 (subgroupGal_2 K₁ M) (subgroupGal_2 K₂ M)
  obtain ⟨f, hf, hfe⟩ := expIdentity_260 h ρ h0
  refine ⟨f, hf, fun s hs => ?_⟩
  rw [dedekindZetaEqExp_3 (M := M) (K₁ ⊔ K₂) hs, dedekindZetaEqExp_3 (M := M) (K₁ ⊓ K₂) hs,
    dedekindZetaEqExp_3 (M := M) K₁ hs, dedekindZetaEqExp_3 (M := M) K₂ hs, subgroupGalIdentity_3, subgroupGalIdentity_2,
    ← hfe s hs, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hc : isCyclotomicExtensionGalEquivZMod ρ = fun g =>
      (subtypeToMonoidHom (subgroupGal_2 K₁ M ⊓ subgroupGal_2 K₂ M) (fun _ => 1) g +
        subtypeToMonoidHom (subgroupGal_2 K₁ M ⊔ subgroupGal_2 K₂ M) (fun _ => 1) g) -
      (subtypeToMonoidHom (subgroupGal_2 K₁ M) (fun _ => 1) g + subtypeToMonoidHom (subgroupGal_2 K₂ M) (fun _ => 1) g) :=
    funext fun g => hχ g
  rw [hc, subIdentity_204 _ _ hs, addIdentity_984 _ _ hs, addIdentity_984 _ _ hs]
  ring

end ArtinLSeries.RestrictMapQTheory
