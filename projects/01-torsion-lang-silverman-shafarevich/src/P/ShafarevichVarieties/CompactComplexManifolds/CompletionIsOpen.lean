import P.ShafarevichVarieties.CompactComplexManifolds.Regular

set_option autoImplicit false

noncomputable section

open Filter Topology UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace

namespace ProjectiveVarieties.Hodge

namespace depCondition

theorem mono {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {n r : ℕ} {O : Set B}
    {θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ} {H H' : B → Set (B → Fin r → ℂ)} (h : AddSubmonoidMatrixCommCommuteData n r O θ H)
    (hs : ∀ s ∈ O, H' s ⊆ H s) : AddSubmonoidMatrixCommCommuteData n r O θ H' := by
  refine ⟨h.isOpen, h.comm, h.nil, h.grImpl, fun s hO => ?_⟩
  obtain ⟨C, A, Y, h1, h2, h3, h4, h5, h6Impl⟩ := h.frame s hO
  exact ⟨C, A, Y, h1, h2, h3, h4, h5, fun Ω mvPowerSeriesPderiv => h6Impl Ω (hs s hO mvPowerSeriesPderiv)⟩

theorem addIdentity_274 {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : NormedAddCommGroupNormedSpaceCond n V) (a : ℂ)
    (X Y Z : E n →L[ℝ] E n) (h : normLeSingle Z = a • normLeSingle X + normLeSingle Y) : G.flipCondition Z = a • G.flipCondition X + G.flipCondition Y := by
  unfold NormedAddCommGroupNormedSpaceCond.flipCondition
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : totalDegreeEqElim j ∘L normLeSingle Z = a • (totalDegreeEqElim j ∘L normLeSingle X) + totalDegreeEqElim j ∘L normLeSingle Y := by
    rw [h]
    exact ContinuousLinearMap.ext fun y => rfl
  rw [this, map_add, map_smul, add_mul, smul_mul_assoc]

theorem subsetAdjoinAddMemMem {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] (P : NormedAddCommGroupInnerProductData S) : P.T ∈ P.vanishingIdealIff := by
  have h : ∀ y ∈ ({P.N, P.L, P.Λ} : Set (S →L[ℂ] S)), y ∈ P.vanishingIdealIff := fun y hy => Algebra.subset_adjoin hy
  exact P.vanishingIdealIff.add_mem (h _ (by simp)) (P.vanishingIdealIff.smul_mem (P.vanishingIdealIff.sub_mem (h _ (by simp)) (h _ (by simp))) _)

theorem fderivInProof_5 {B F : Type} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F] (f : B → F)
    (h : ∀ (a : ℂ) v w, f (a • v + w) = a • f v + f w) : ∃ l : B →ₗ[ℂ] F, ∀ v, l v = f v := by
  have h0 : f 0 = 0 := by
    have := h 1 0 0
    simpa using this
  refine ⟨⟨⟨f, fun v w => ?_⟩, fun a v => ?_⟩, fun _ => rfl⟩
  · simpa using h 1 v w
  · simpa [h0] using h a v 0

theorem differentiableAtGtCompletion {B S : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {r : ℕ} (b : Fin r → Completion S) (f : B → S) (t : B) (h : DifferentiableAt ℂ f t) :
    DifferentiableAt ℂ (fun t => co b (f t : Completion S)) t := by
  refine differentiableAt_pi.2 fun i => ?_
  exact ((innerSL ℂ (b i)).comp (Completion.toComplL : S →L[ℂ] Completion S)).differentiableAt.comp t h

theorem completionIdentity_4 {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {r : ℕ} (b : Fin r → Completion S) (c : ℂ)
    (s : S) : co b ((c • s : S) : Completion S) = c • co b (s : Completion S) := by
  funext i
  simp [co, Completion.coe_smul, inner_smul_right]

end depCondition

theorem vleftBinaryPolynomialMap : BinaryPolynomialSourceConditionSub → ContinuousOnDepCondition → DepCondition_11 → DifferentiableOnTopCondition → SubmonoidModelCondition := by
  intro h v2 v3 gLePow n V _ _ _ G Z₀ K₀ B _ _ _ O Z K Φ μ 𝓢 hm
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
  refine ⟨fun t ht => ⟨?_, (hV ⟨t, ht⟩).2.1⟩, fun r b fr => ?_⟩
  · obtain ⟨-, b, fr⟩ := (h.IdealMvPolynomialCondition_5 n V G (Z t)).2 (K t)
    exact (tr t ht _ b fr).1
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
  refine ⟨fun t => matrixInProof_100 (b t) ∘ₗ l t, hθ, ?_⟩
  rcases O.eq_empty_or_nonempty with hO | ⟨t₀, ht₀⟩
  · have no : ∀ t, t ∉ O := fun t => by simp [hO]
    exact ⟨hm.isOpen, fun t ht => absurd ht (no t), fun t ht => absurd ht (no t), fun t ht => absurd ht (no t),
      fun t ht => absurd ht (no t)⟩
  obtain rfl : r = K₀.finrankLeMinpoly := (tr t₀ ht₀ r (b t₀) (fr t₀ ht₀)).1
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
  refine depCondition.mono (h.LieVanishingIdealCondition B n K₀.finrankLeMinpoly O _ _ _ _ mapsToIdentity) ?_
  rintro s hs x ⟨Ω, mvPowerSeriesPderiv, rfl⟩
  have top := fun t (ht : t ∈ O) => h.hMap_34 n V G (Z t) (K t) (Ω t) (hm.top Ω mvPowerSeriesPderiv t ht)
  have hO : ∀ᶠ t in 𝓝 s, t ∈ O := hm.isOpen.mem_nhds hs
  refine ⟨hO.mono fun t ht => ?_, hO.mono fun t ht => ?_⟩
  · have h1 := ((h.SubmoduleSpanCondition_5 (K t).S (K t).P (mulIdentity_5 t) _ (b t) (fr t ht)).2.2.1 _ (depCondition.subsetAdjoinAddMemMem (K t).P)).2
      (((K t).top (Ω t) : (K t).S) : Completion (K t).S)
    have h2 : (K t).P.T.completion (((K t).top (Ω t) : (K t).S) : Completion (K t).S) =
        (((n : ℂ) • (K t).top (Ω t) : (K t).S) : Completion (K t).S) := by
      rw [← (top t ht).2.2.2.1]
      simp
    rw [h2, depCondition.completionIdentity_4] at h1
    exact h1.symm
  · have hO' : O ∈ 𝓝 t := hm.isOpen.mem_nhds ht
    have h1 := depCondition.differentiableAtGtCompletion b₀ _ t ((gLePow n V G Z₀ K₀ B O Z K Φ μ 𝓢 e e' hm hp Ω mvPowerSeriesPderiv).differentiableAt hO')
    refine h1.congr_of_eventuallyEq (Filter.eventually_of_mem hO' fun u hu => ?_)
    exact ((tr u hu _ (b u) (fr u hu)).2.2.2.2.1 _ (top u hu).2.1).symm

end ProjectiveVarieties.Hodge
