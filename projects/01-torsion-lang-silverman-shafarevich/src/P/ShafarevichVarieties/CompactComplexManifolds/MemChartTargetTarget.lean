import P.ShafarevichVarieties.CompactComplexManifolds.Regular
set_option autoImplicit false

noncomputable section
open Filter Topology

namespace ProjectiveVarieties.Hodge
namespace subIff
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : NormedAddCommGroupNormedSpaceCond n V} {Z₀ Z : submonoidInProof_2 n}

theorem cIdentity_72 (Φ : Z₀.M ≃ₜ Z.M) (c : EtaleCoordinates n Z.M) : pNeNatDegree_2 Φ.symm (pNeNatDegree_2 Φ c) = c :=
  OpenPartialHomeomorph.ext _ _ (fun x => congrArg c (Φ.apply_symm_apply x)) (fun y => Φ.apply_symm_apply (c.symm y))
    (Set.ext fun x => ⟨fun h => Φ.apply_symm_apply x ▸ h.2.2, fun h => ⟨trivial, trivial, by
      show Φ (Φ.symm x) ∈ c.source
      rwa [Φ.apply_symm_apply]⟩⟩)

theorem numMemSpan (Φ : Z₀.M ≃ₜ Z.M) {c : EtaleCoordinates n Z.M} {x : Z₀.M} (h : Φ x ∈ c.source) : x ∈ (pNeNatDegree_2 Φ c).source := ⟨trivial, h⟩
theorem yMemTarget (Φ : Z₀.M ≃ₜ Z.M) {c : EtaleCoordinates n Z.M} {y : E n} (h : y ∈ c.target) : y ∈ (pNeNatDegree_2 Φ c).target := ⟨h, trivial⟩

theorem sIdentity_86 (C : MvPolynomialEvalCondition_2) (K : ModelInProof G Z) {s s' : K.S}
    (h : ∀ x, ∃ c, SourceChartAtCondition_2 c ∧ x ∈ c.source ∧ G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x)) : s = s' :=
  K.inj (funext fun x => by
    obtain ⟨c, hc, hx, e⟩ := h x
    rw [(((C.D2 n V G Z).1 (K.ι s) x).2 c hc hx).1, (((C.D2 n V G Z).1 (K.ι s') x).2 c hc hx).1, e])

theorem sIdentity_83 (C : MvPolynomialEvalCondition_2) (K₀ : ModelInProof G Z₀) {Φ : Z₀.M ≃ₜ Z.M} (hΦ : ChartAtSubmonoidCondition Φ) {s s' : K₀.S}
    (h : ∀ c, SourceChartAtCondition_2 c → ∀ y ∈ c.target, G.rep (K₀.ι s) (pNeNatDegree_2 Φ c) y = G.rep (K₀.ι s') (pNeNatDegree_2 Φ c) y) : s = s' :=
  sIdentity_86 C K₀ fun x => ⟨_, hΦ (Φ x), numMemSpan Φ (mem_chart_source _ _),
    h _ ((C.D1 n Z).1 _ (Z.differentiableAtGtTop (Φ x))).1 _ (mem_chart_target _ _)⟩

theorem left (C : MvPolynomialEvalCondition_2) {K₀ : ModelInProof G Z₀} {K : ModelInProof G Z} {Φ : Z₀.M ≃ₜ Z.M} (hΦ : ChartAtSubmonoidCondition Φ) {e : K.S →L[ℂ] K₀.S}
    {e' : K₀.S →L[ℂ] K.S} (he : TargetRepCondition K₀ K Φ e) (heImpl : TargetRepCondition K K₀ Φ.symm e') (u : K.S) : e' (e u) = u :=
  sIdentity_86 C K fun z => by
    have hc := ((C.D1 n Z).1 _ (Z.differentiableAtGtTop z)).1
    have h := heImpl _ (hΦ z) (e u) _ (yMemTarget Φ (mem_chart_target (E n) z))
    rw [cIdentity_72, he _ hc u _ (mem_chart_target (E n) z)] at h
    exact ⟨_, hc, mem_chart_source _ _, h⟩

theorem repIdentity_3 (C : MvPolynomialEvalCondition_2) {K : ModelInProof G Z} {X : K.S →L[ℂ] K.S} {a : Z.M → V →L[ℂ] V} (h : K.SubmoduleCondition_5 X a) {c : EtaleCoordinates n Z.M}
    (hc : SourceChartAtCondition_2 c) {y : E n} (hy : y ∈ c.target) (s : K.S) : G.rep (K.ι (X s)) c y = G.toPChartAt a c y (G.rep (K.ι s) c y) := by
  rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (h s)]
  exact (((C.MatrixIntermediateFieldCondition_2 n V G Z).2.1 c hc y hy).1 a).2.1 _

theorem asIdealEqP (C : MvPolynomialEvalCondition_2) (K : ModelInProof G Z) {c : EtaleCoordinates n Z.M} (hc : SourceChartAtCondition_2 c) {y : E n} (hy : y ∈ c.target) (s : K.S) :
    G.rep (K.ι (K.P.h s)) c y = G.h (G.rep (K.ι s) c y) := by
  have h : K.SubmoduleCondition_5 K.P.h fun _ => G.h := (C.repCondition n V G Z K).1 _
    ((C.MatrixIntermediateFieldCondition_2 n V G Z).2.2.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [repIdentity_3 C h hc hy, ((C.MatrixIntermediateFieldCondition_2 n V G Z).2.1 c hc y hy).2.2.1]

theorem aevalDistinct (C : MvPolynomialEvalCondition_2) (K : ModelInProof G Z) {c : EtaleCoordinates n Z.M} (hc : SourceChartAtCondition_2 c) {y : E n} (hy : y ∈ c.target) (s : K.S) :
    G.rep (K.ι (K.d s)) c y = G.contDiffAtInProof (G.rep (K.ι s) c) y := by
  rw [K.d_eq]
  exact (((C.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c hc y hy).2

omit [FiniteDimensional ℂ V] in
theorem fderivFderivEqEq {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.contDiffAtInProof f y = G.contDiffAtInProof f' y := by
  have e : fderiv ℝ f y = fderiv ℝ f' y := h.fderiv_eq
  simp only [NormedAddCommGroupNormedSpaceCond.contDiffAtInProof, NormedAddCommGroupNormedSpaceCond.contDiffAtInProof_3, NormedAddCommGroupNormedSpaceCond.linearEquivOfLinearMap, primrecGtEncode, isPullbackSpec, e]
end subIff

open subIff in
theorem heHxMap : MvPolynomialEvalCondition_2 → SourceCondition → SourceRepCondition := by
  intro C valuationLtOne_3 n V _ _ _ G Z K Z₀ K₀ Φ hΦ e e' he heImpl
  obtain ⟨latticeInProof_18, hb⟩ := (C.colIdentityMemValuationSubring n Z₀ Z Φ).1 hΦ
  have rtImpl : ∀ u, e (e' u) = u := left C latticeInProof_18 heImpl he
  refine ⟨⟨rfl, left C hΦ he heImpl, rtImpl, fun u => ?_, fun u => ?_, fun u v => ?_⟩, fun X a hX c c₀ hc hc₀ x hx hx' s => ?_⟩
  · refine sIdentity_83 C K₀ hΦ fun c hc y hy => (he c hc _ y hy).trans ((aevalDistinct C K hc hy u).trans
      (Eq.trans ?_ (aevalDistinct C K₀ (hb c hc) (yMemTarget Φ hy) (e u)).symm))
    exact fderivFderivEqEq (eventually_of_mem (c.open_target.mem_nhds hy) fun z hz => (he c hc u z hz).symm)
  · refine sIdentity_83 C K₀ hΦ fun c hc y hy => ?_
    rw [he c hc _ y hy, asIdealEqP C K hc hy, asIdealEqP C K₀ (hb c hc) (yMemTarget Φ hy), he c hc u y hy]
  · obtain ⟨e₁, h1, h2⟩ := valuationLtOne_3 n V G Z K Z₀ K₀ Φ hΦ
    have h3 : ∀ u, e u = e₁ u := fun u => sIdentity_83 C K₀ hΦ fun c hc y hy => (he c hc u y hy).trans (h1 c hc u y hy).symm
    rw [h3, h3, h2]
  · have hy := c.map_source hx'
    have h1 : G.rep (K₀.ι (e (X (e' s)))) c₀ (c₀ x) =
        G.Γ (algebraicIndependentEqZero c₀ (pNeNatDegree_2 Φ c) (c₀ x)) (G.rep (K₀.ι (e (X (e' s)))) (pNeNatDegree_2 Φ c) (c (Φ x))) :=
      (((C.D2 n V G Z₀).1 _ x).2 c₀ hc₀ hx).2 _ (hb c hc) (numMemSpan Φ hx')
    have h2 : G.rep (K₀.ι s) (pNeNatDegree_2 Φ c) (c (Φ x)) = G.Γ (algebraicIndependentEqZero (pNeNatDegree_2 Φ c) c₀ (c (Φ x))) (G.rep (K₀.ι s) c₀ (c₀ x)) :=
      (((C.D2 n V G Z₀).1 _ x).2 _ (hb c hc) (numMemSpan Φ hx')).2 c₀ hc₀ hx
    rw [he c hc _ _ hy, repIdentity_3 C hX hc hy, ← he c hc (e' s) _ hy, rtImpl, h2] at h1
    exact h1

end ProjectiveVarieties.Hodge
