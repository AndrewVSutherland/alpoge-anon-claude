module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.LamIffSubmodule
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.FinsetSumDerivationApply
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.ExistsIntermediateFieldFinite

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open CorollariesLogCotangentCondition_3 CorollariesLogCotangentCondition_10

theorem haveIIsAlgClosed_4 : CorollariesLogCotangentCondition_10 := by
  intro hCK hEqInProof_38 transcendentalZMod k _ _ r ι ρ hρ ω G hSp hClosureMembership hΛ E K _ _ _ _ _ _ _ o ξ h hξ F hF hd
  haveI : IsAlgClosed E := IsAlgClosure.isAlgClosed k
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨⟨m, e, he⟩, C, hN, hCmax⟩ := hCK k r ι ρ hρ ω hSp hClosureMembership E K o ξ h hξ
  have hN' : ∀ D : Derivation E K K, DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0 := hN
  have heImpl : ∀ t, (∃ D, DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ) D ∧ derivationInProof_13 ω o ξ D = t) ↔
      t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := he
  obtain ⟨p, lam, hlam⟩ := lamIffSubmodule_2 (K := K) e
  have hLamEqLtOfLeOfLt : ∀ t : Fin ω.g → K, (∀ i, ∑ a, lam i a • t a = 0) →
      ∃ D, DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ) D ∧ derivationInProof_13 ω o ξ D = t :=
    fun t ht => (heImpl t).2 ((hlam t).1 ht)
  by_cases hallImpl : ∀ D' : Derivation E C C, D' = 0
  · have hkill : ∀ D : Derivation E K K, DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ) D := fun D => (hN' D).2 fun f hf => by
      obtain ⟨c, hc⟩ := algebraMapIdentity_19 (C := C)
        (FiniteOfAlgebraicIndependentOreTheory.isAlgebraicInProof_4 (K := C) (x := ⟨f, hf⟩) fun D' => by rw [hallImpl D']; rfl)
      have hfc : f = algebraMap E K c := by
        rw [IsScalarTower.algebraMap_apply E C K, hc]
        rfl
      rw [hfc, D.map_algebraMap]
    refine ⟨m, e, fun t => ?_⟩
    rw [← heImpl t]
    exact ⟨fun ⟨D, _, hD⟩ => ⟨D, hkill D, hD⟩, fun ⟨D, _, hD⟩ => ⟨D, trivial, hD⟩⟩
  · push_neg at hallImpl
    obtain ⟨D', hD'⟩ := hallImpl
    have hmax : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
      intro f hf
      refine ⟨⟨f, hCmax f fun D hD => ?_⟩, rfl⟩
      obtain ⟨v, hvImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.existsHeightOneSpectrumAsIdeal (C := C) D fun c => (hN' D).1 hD _ c.2
      rw [← hvImpl]
      exact hf v
    have hLamEqZero : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value a o ξ v = 0 := by
      intro v i
      have hNMembership : DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ) (v.restrictScalars E) :=
        (hN' _).2 fun f hf => v.map_algebraMap ⟨f, hf⟩
      exact (hlam _).2 ((heImpl _).1 ⟨_, hNMembership, rfl⟩) i
    obtain ⟨n, o', y, hn, hy, hrel⟩ := hEqInProof_38 k r ι ρ hρ ω G hClosureMembership E C K o ξ h hξ hmax p lam hLamEqZero
    obtain ⟨F', hF', hd'⟩ := existsIntermediateFieldFinite_2 ξ hξ y F hF hd
    refine (transcendentalZMod k r ι ρ hρ ω hΛ E C o' y hy p lam ⟨D', hD'⟩
      (fun _ hw => valueEqZero_231 (w' := fun D i => ∑ a, lam i a • ω.value a o' y D) hN' hLamEqLtOfLeOfLt hn hrel hSp h hξ hw)
      (fun _ hs => valueEqZero_285 (w' := fun D i => ∑ a, lam i a • ω.value a o' y D) hN' hLamEqLtOfLeOfLt hn hrel hSp
        hClosureMembership h hξ hs) F' hF' hd').elim

end Corollaries.LogCotangent
