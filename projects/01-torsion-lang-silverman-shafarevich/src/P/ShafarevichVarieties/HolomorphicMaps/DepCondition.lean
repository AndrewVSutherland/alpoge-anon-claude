import P.ShafarevichVarieties.HolomorphicMaps.ValuationSubringMatrixConditionData
import P.ShafarevichVarieties.CompactComplexManifolds.CompletionIsOpen

set_option autoImplicit false

noncomputable section

open Filter Topology UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace

namespace ProjectiveVarieties.Hodge

theorem depCondition_5 : BinaryPolynomialSourceConditionSub → ContinuousOnDepCondition → DepCondition_11 → SubmonoidModelCondition → SubmonoidModelCondition_7 := by
  intro h v2 v3 cardFactorial_24 n V _ _ _ G Z₀ B _ _ _ O Z Φ μ 𝓢 hm t₀ ht₀ K₁ r b₁ completionInProof_8 v₀
  classical
  obtain ⟨K₀⟩ := (h.IdealMvPolynomialCondition_5 n V G Z₀).1
  obtain ⟨K, rfl⟩ : ∃ K : ∀ t, ModelInProof G (Z t), K t₀ = K₁ :=
    ⟨Function.update (fun t => (h.IdealMvPolynomialCondition_5 n V G (Z t)).1.some) t₀ K₁, Function.update_self ..⟩
  have hV := h.Vleft n Z₀ B O Z Φ μ 𝓢 hm
  have he : ∀ t, ∃ e : (K t).S →L[ℂ] K₀.S, ∀ ht : t ∈ O, TargetRepCondition K₀ (K t) (Φ ⟨t, ht⟩) e := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨e, he, -⟩ := h.BinaryPolynomialImpl n V G (Z t) (K t) Z₀ K₀ (Φ ⟨t, ht⟩) (hV ⟨t, ht⟩).1
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  have heImpl : ∀ t, ∃ e : K₀.S →L[ℂ] (K t).S, ∀ ht : t ∈ O, TargetRepCondition (K t) K₀ (Φ ⟨t, ht⟩).symm e := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨e, he, -⟩ := h.BinaryPolynomialImpl n V G Z₀ K₀ (Z t) (K t) (Φ ⟨t, ht⟩).symm
        ((h.colIdentityMemValuationSubring n Z₀ (Z t) (Φ ⟨t, ht⟩)).1 (hV ⟨t, ht⟩).1).1
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose e he using he
  choose e' heImpl using heImpl
  have hp : ∀ t : O, TargetRepCondition K₀ (K t) (Φ t) (e t) ∧ TargetRepCondition (K t) K₀ (Φ t).symm (e' t) := fun t => ⟨he t t.2, heImpl t t.2⟩
  have mulIdentity_5 : ∀ t, (K t).P.CompletionCondition_2 := fun t => ((h.IdealMvPolynomialCondition_5 n V G (Z t)).2 (K t)).1
  obtain ⟨hCompletion, b₀, packInProof⟩ := (h.IdealMvPolynomialCondition_5 n V G Z₀).2 K₀
  have iso : ∀ t ∈ O, (K t).P.NEqCompletionData K₀.P (e t) (e' t) := fun t ht =>
    (h.subIff n V G (Z t) (K t) Z₀ K₀ (Φ ⟨t, ht⟩) (hV ⟨t, ht⟩).1 (e t) (e' t) (he t ht) (heImpl t ht)).1
  have tr := fun t (ht : t ∈ O) (r : ℕ) (b : Fin r → Completion (K t).S) (fr : (K t).P.OrthonormalCondition b) =>
    h.MvPowerSeriesSliceCondition (K t).S (K t).P K₀.S K₀.P (e t) (e' t) r K₀.finrankLeMinpoly b b₀ (mulIdentity_5 t) hCompletion (iso t ht) fr packInProof
  have flipCondition := fun t (ht : t ∈ O) v => h.K1 n V G (Z t) (K t) (μ t v) ((hV ⟨t, ht⟩).2.1 v)
  obtain rfl : r = K₀.finrankLeMinpoly := (tr t₀ ht₀ r b₁ completionInProof_8).1
  have hb : ∀ t, ∃ b : Fin K₀.finrankLeMinpoly → Completion (K t).S, t ∈ O → (K t).P.OrthonormalCondition b := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨-, b, fr⟩ := (h.IdealMvPolynomialCondition_5 n V G (Z t)).2 (K t)
      have e1 := (tr t ht _ b fr).1
      generalize (K t).finrankLeMinpoly = k at b fr e1
      subst e1
      exact ⟨b, fun _ => fr⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose b' fr' using hb
  obtain ⟨b, rfl, fr⟩ : ∃ b : ∀ t, Fin K₀.finrankLeMinpoly → Completion (K t).S, b t₀ = b₁ ∧ ∀ t ∈ O, (K t).P.OrthonormalCondition (b t) := by
    refine ⟨Function.update b' t₀ b₁, Function.update_self .., fun t ht => ?_⟩
    by_cases q : t = t₀
    · subst q
      rw [Function.update_self]
      exact completionInProof_8
    · rw [Function.update_of_ne q]
      exact fr' t ht
  have hx : ∀ t, ∃ l : B →ₗ[ℂ] (K t).S →L[ℂ] (K t).S, t ∈ O → ∀ v, l v = (K t).flipCondition (μ t v) := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨l, hl⟩ := depCondition.fderivInProof_5 (fun v => (K t).flipCondition (μ t v)) fun a v w => by
        refine (h.repCondition n V G (Z t) (K t)).2.1 _ _ fun s x => ?_
        have h1 := (flipCondition t ht v).1 s x
        have h2 := (flipCondition t ht w).1 s x
        have h3 := depCondition.addIdentity_274 G a _ _ _ ((hV ⟨t, ht⟩).2.2 a v w x)
        dsimp only at h1 h2 h3 ⊢
        rw [h3, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, map_smul, Pi.add_apply,
          Pi.smul_apply, h1, h2, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose l hl using hx
  have hθ : ∀ t ∈ O, ∀ v, (matrixInProof_100 (b t) ∘ₗ l t) v = matrixInProof_100 (b t) ((K t).flipCondition (μ t v)) := fun t ht v => by
    rw [LinearMap.comp_apply, hl t ht v]
  have evalEqZero_3 : NormedAddCommGroupNormedSpaceInner O (fun t => (K t).P) (fun t v => (K t).flipCondition (μ t v)) (fun t v => (K t).flipCondition_2 (μ t v)) K₀.P e e' :=
    ⟨hm.isOpen, hCompletion, fun t _ => mulIdentity_5 t, iso,
      fun t ht => h.ModelSpecCondition n V G (Z t) (K t) Z₀ K₀ (Φ ⟨t, ht⟩) (hV ⟨t, ht⟩).1 (e t) (e' t) (he t ht) (heImpl t ht) (hm.cls ⟨t, ht⟩),
      v2 n V G Z₀ K₀ B O Z K Φ μ 𝓢 e e' hm hp, fun t ht v => (flipCondition t ht v).2.2.2.1, fun t ht v => (flipCondition t ht v).2.2.2.2.1,
      v3 n V G Z₀ K₀ B O Z K Φ μ 𝓢 e e' hm hp⟩
  have mapsToIdentity := h.matrixCondition_14 B K₀.S K₀.P O (fun t => (K t).S) (fun t => (K t).P) (fun t v => (K t).flipCondition (μ t v))
    (fun t v => (K t).flipCondition_2 (μ t v)) e e' K₀.finrankLeMinpoly b b₀ evalEqZero_3 fr packInProof (fun t => matrixInProof_100 (b t) ∘ₗ l t) hθ fun s hs =>
      ⟨‖LinearMap.toContinuousLinearMap (l s)‖, fun v => by
        have := (LinearMap.toContinuousLinearMap (l s)).le_opNorm v
        rwa [LinearMap.coe_toContinuousLinearMap', hl s hs v] at this⟩
  have w := mapsToIdentity.wt t₀ ht₀ v₀
  rw [hθ t₀ ht₀ v₀] at w
  exact w

end ProjectiveVarieties.Hodge
