module

public import P.ArtinLFunctions.GaloisRepresentations.GalRestrictNormalHom

@[expose] public section

namespace ArtinLSeries.MulLeMulOfNonnegLeftCeilMonoTheory

open NumberField

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L] [IsGalois K M]
  {V : Type} [AddCommGroup V] [Module ℂ V]

namespace AsGroupHomAsGroupHomApplyTheory

variable (L M) in
noncomputable def mulIdentity_44 : subgroupGal K M →* Gal(L/K) :=
  (AlgEquiv.restrictNormalHom L).comp subgroupGalGal

theorem surjectiveInProof_55 : Function.Surjective (subgroupGalGal (K := K) (L := M)) := by
  intro σ
  refine ⟨⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun q => ?_), fun x => σ.commutes x⟩, ?_⟩
  · rw [eq_ratCast (algebraMap ℚ M) q]
    exact map_ratCast σ.toRingEquiv q
  · ext x
    rfl

theorem surjectiveMulIdentity : Function.Surjective (mulIdentity_44 (K := K) L M) := by
  intro g
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M g
  obtain ⟨h, rfl⟩ := surjectiveInProof_55 (K := K) (M := M) σ
  exact ⟨h, rfl⟩

theorem linearMapIdentity_58 (h1 : Module.finrank ℂ V = 1) (φ : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ V φ = LinearMap.det φ := by
  haveI : Module.Finite ℂ V := Module.finite_of_finrank_eq_succ h1
  let b := Module.finBasisOfFinrankEq ℂ V h1
  rw [LinearMap.trace_eq_matrix_trace ℂ b, ← LinearMap.det_toMatrix b, Matrix.trace_fin_one,
    Matrix.det_fin_one]

end AsGroupHomAsGroupHomApplyTheory

open AsGroupHomAsGroupHomApplyTheory

theorem characterEqFinrank (hI : SubgroupFiniteDimensionalCondition) [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ' : Representation ℂ Gal(M/ℚ) W),
      (∀ g, ρ'.character g = galInProof_5 M ρ g) ∧
        Module.finrank ℂ ρ'.invariants = Module.finrank ℂ ρ.invariants := by
  let τ : Representation ℂ (subgroupGal K M) V := MonoidHom.comp ρ (mulIdentity_44 L M)
  have hinv : τ.invariants = ρ.invariants := by
    ext v
    simp only [Representation.mem_invariants]
    constructor
    · intro h g
      obtain ⟨x, rfl⟩ := surjectiveMulIdentity (K := K) (L := L) (M := M) g
      exact h x
    · intro h x
      exact h (mulIdentity_44 L M x)
  obtain ⟨W, i1Impl, i2Impl, i3Impl, ρ', hch, hdim⟩ := hI Gal(M/ℚ) (subgroupGal K M) V τ
  refine ⟨W, i1Impl, i2Impl, i3Impl, ρ', fun g => ?_, ?_⟩
  · rw [hch]
    rfl
  · rw [hdim, hinv]

theorem galIdentity_6 [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    (h1 : Module.finrank ℂ V = 1) :
    ∃ ψ : subgroupGal K M →* ℂˣ, ∀ g, galInProof_5 M ρ g = artinLSeries_3 (subgroupGal K M) ψ g := by
  refine ⟨(Units.map (LinearMap.det : (V →ₗ[ℂ] V) →* ℂ)).comp
    ((Representation.asGroupHom ρ).comp (mulIdentity_44 L M)), fun g => ?_⟩
  refine congrArg (fun F => subtypeToMonoidHom (subgroupGal K M) F g) (funext fun h => ?_)
  simp only [galInProof_3, isCyclotomicExtensionGalEquivZMod, MonoidHom.comp_apply, Units.coe_map,
    Representation.asGroupHom_apply]
  exact linearMapIdentity_58 h1 _

end ArtinLSeries.MulLeMulOfNonnegLeftCeilMonoTheory
