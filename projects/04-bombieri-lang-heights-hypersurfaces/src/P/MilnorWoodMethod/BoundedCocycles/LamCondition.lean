import P.MilnorWoodMethod.BoundedCocycles.BirationalData

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.Order
open Hyperbolic (Space)

private lemma continuousOnIdentity_2 {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [Nonempty Z] {n : ℕ}
    {Ω : Set X} {π : Z → X} (hπ : IsCoveringMapOn π Ω) (hsurj : ∀ x ∈ Ω, ∃ z, π z = x) {O : Set (Space n)}
    (hO : IsOpen O) (hc : Convex ℝ O) {σ : Space n → X} (hσ : ContinuousOn σ O) (hMem_42 : ∀ ξ ∈ O, σ ξ ∈ Ω) :
    ∃ τ : Space n → Z, ContinuousOn τ O ∧ ∀ ξ ∈ O, π (τ ξ) = σ ξ := by
  rcases O.eq_empty_or_nonempty with rfl | ⟨mvPolynomialInProof_1018, stepCondition_30⟩
  · exact ⟨fun _ => Classical.arbitrary Z, continuousOn_empty _, fun _ h => h.elim⟩
  have : ContractibleSpace O := hc.contractibleSpace ⟨mvPolynomialInProof_1018, stepCondition_30⟩
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  obtain ⟨z₀, hz₀⟩ := hsurj _ (hMem_42 mvPolynomialInProof_1018 stepCondition_30)
  let f : C(O, X) := ⟨O.domRestrict σ, hσ.domRestrict⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hπ.existsUnique_continuousMap_lifts f (a₀ := ⟨mvPolynomialInProof_1018, stepCondition_30⟩) hz₀ fun a => hMem_42 a a.2
  classical
  refine ⟨fun ξ => if h : ξ ∈ O then F ⟨ξ, h⟩ else z₀, ?_, fun ξ hξ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext a
    simp [a.2]
  · simp only [hξ, dite_true]
    exact congrFun hF ⟨ξ, hξ⟩

private lemma zIdentity_70 {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {n : ℕ}
    {U : SpaceMvPolynomialIsCoveringMapOnData X n} {π : Z → X} (hπ : IsCoveringMapOn π U.Ω) (hp : ContinuousOn U.p U.Ω)
    (hloc : ∀ O σ, U.IsOpenDifferentiableOnCondition O σ → ∀ ξ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x) {O : Set (Space n)}
    {τ : Space n → Z} (hτ : (U.pull π).IsOpenDifferentiableOnCondition O τ) {ξ : Space n} (hξ : ξ ∈ O) :
    ∀ᶠ z in 𝓝[π ⁻¹' U.Ω] (τ ξ), τ (U.p (π z)) = z := by
  obtain ⟨hO, hCardLeG, hτ⟩ := hτ
  have h₁ : π (τ ξ) ∈ U.Ω := (hτ ξ hξ).1
  have h₂ : U.p (π (τ ξ)) = ξ := (hτ ξ hξ).2
  have hσ : U.IsOpenDifferentiableOnCondition O (π ∘ τ) :=
    ⟨hO, hπ.continuousOn.comp hCardLeG fun ζ hζ => (hτ ζ hζ).1, fun ζ hζ => ⟨(hτ ζ hζ).1, (hτ ζ hζ).2⟩⟩
  obtain ⟨e, he, rfl⟩ := hπ.isLocalHomeomorphOn (τ ξ) h₁
  have hValuationBound_3 : Tendsto e (𝓝[e ⁻¹' U.Ω] (τ ξ)) (𝓝[U.Ω] (e (τ ξ))) :=
    (hπ.continuousAt h₁).continuousWithinAt.tendsto_nhdsWithin fun _ hz => hz
  have hptImpl : Tendsto U.p (𝓝[U.Ω] (e (τ ξ))) (𝓝 ξ) := by
    simpa [ContinuousWithinAt, h₂] using hp _ h₁
  have hValuationEqLeMaxRight : Tendsto (fun z => τ (U.p (e z))) (𝓝[e ⁻¹' U.Ω] (τ ξ)) (𝓝 (τ ξ)) :=
    ((hCardLeG.continuousAt (hO.mem_nhds hξ)).tendsto).comp (hptImpl.comp hValuationBound_3)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds he), hValuationEqLeMaxRight (e.open_source.mem_nhds he),
    hValuationBound_3.eventually (hloc O _ hσ ξ hξ), (hptImpl.comp hValuationBound_3) (hO.mem_nhds hξ)] with z hz hz' subringInProof_506 hzO
  exact e.injOn hz' hz subringInProof_506

theorem lamCondition_10 : LamCondition_2 := by
  intro bGt n X Z G _ _ _ _ U π hU hP
  obtain ⟨hpc, -, hsplit, hloc, -⟩ := bGt.fderivIdentity_2 n X U hU
  have hproj : ∀ O τ, (U.pull π).IsOpenDifferentiableOnCondition O τ → U.IsOpenDifferentiableOnCondition O (π ∘ τ) := fun O τ ⟨hO, hCardLeG, hτ⟩ =>
    ⟨hO, hP.covering.continuousOn.comp hCardLeG fun ζ hζ => (hτ ζ hζ).1, fun ζ hζ => ⟨(hτ ζ hζ).1, (hτ ζ hζ).2⟩⟩
  have htrans : ∀ O τ (g : G), (U.pull π).IsOpenDifferentiableOnCondition O τ → (U.pull π).IsOpenDifferentiableOnCondition O fun ξ => g • τ ξ :=
    fun O τ g ⟨hO, hCardLeG, hτ⟩ => ⟨hO, (hP.cont g).comp_continuousOn hCardLeG, fun ζ hζ => by
      show π (g • τ ζ) ∈ U.Ω ∧ U.p (π (g • τ ζ)) = ζ
      rw [hP.inv]
      exact hτ ζ hζ⟩
  have hinv : ∀ O τ, (U.pull π).IsOpenDifferentiableOnCondition O τ → ∀ ξ ∈ O, ∀ᶠ z in 𝓝[π ⁻¹' U.Ω] (τ ξ), τ (U.p (π z)) = z :=
    fun O τ hτ ξ hξ => zIdentity_70 hP.covering hpc hloc hτ hξ
  have hlift : ∀ O : Set (Space n), IsOpen O → Convex ℝ O → (∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) →
      ∃ τ : Fin U.asIdealEqP → Space n → Z, (∀ i, (U.pull π).IsOpenDifferentiableOnCondition O (τ i)) ∧
        ∀ ξ ∈ O, BijOn (fun i => π (τ i ξ)) univ (U.detLogIff ξ) := by
    intro O hO hc hΔ
    obtain ⟨σ, hσ, hbij⟩ := hsplit O hO hc hΔ
    rcases isEmpty_or_nonempty Z with hZImpl | hZImpl
    · have mvPowerSeriesPderiv : U.Ω = ∅ := eq_empty_of_forall_notMem fun x hx => (hP.surj x hx).elim fun z _ => hZImpl.elim z
      have hdegImpl : U.asIdealEqP = 0 := by simp [SpaceMvPolynomialIsCoveringMapOnData.asIdealEqP, SpaceMvPolynomialIsCoveringMapOnData.detLogIff, mvPowerSeriesPderiv]
      have : IsEmpty (Fin U.asIdealEqP) := by rw [hdegImpl]; infer_instance
      refine ⟨isEmptyElim, isEmptyElim, fun ξ _ => ?_⟩
      rw [SpaceMvPolynomialIsCoveringMapOnData.detLogIff, mvPowerSeriesPderiv, empty_inter, univ_eq_empty_iff.mpr inferInstance]
      exact bijOn_empty _
    have h := fun i => continuousOnIdentity_2 hP.covering hP.surj hO hc (hσ i).2.1 fun ξ hξ => ((hσ i).2.2 ξ hξ).1
    choose τ hCardLeG hKey using h
    refine ⟨τ, fun i => ⟨hO, hCardLeG i, fun ξ hξ => ?_⟩, fun ξ hξ => (hbij ξ hξ).congr fun i _ => (hKey i ξ hξ).symm⟩
    show π (τ i ξ) ∈ U.Ω ∧ U.p (π (τ i ξ)) = ξ
    rw [hKey i ξ hξ]
    exact (hσ i).2.2 ξ hξ
  refine ⟨hlift, fun O τ hτ => ⟨hproj O τ hτ, fun g => htrans O τ g hτ, hinv O τ hτ⟩, fun z hz => ?_, ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const) _ (hU.2.1 (π z) hz)
    obtain ⟨τ, hτ, hbij⟩ := hlift _ Metric.isOpen_ball (convex_ball _ r) fun ξ hξ => hball hξ
    obtain ⟨i, -, hi⟩ := (hbij _ (Metric.mem_ball_self hr)).surjOn ⟨hz, rfl⟩
    have hi' : π (τ i (U.p (π z))) = π z := hi
    obtain ⟨g, hg, -⟩ := hP.trans (τ i (U.p (π z))) z (by rw [hi']; exact hz) hi'.symm
    exact ⟨_, _, htrans _ _ g (hτ i), Metric.mem_ball_self hr, hg⟩
  · intro O τ O' τ' ξ hτ hτ' hξ hAevalIffEval heq
    obtain ⟨g, hg, -⟩ := hP.trans (τ ξ) (τ' ξ) (hτ.2.2 ξ hξ).1 heq
    have hLamBound_5 := htrans O τ g hτ
    have ht : Tendsto (fun ζ => g • τ ζ) (𝓝 ξ) (𝓝[π ⁻¹' U.Ω] (τ' ξ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hg ▸ (hLamBound_5.2.1.continuousAt (hLamBound_5.1.mem_nhds hξ)).tendsto, ?_⟩
      filter_upwards [hLamBound_5.1.mem_nhds hξ] with ζ hζ using (hLamBound_5.2.2 ζ hζ).1
    refine ⟨g, ?_⟩
    filter_upwards [ht.eventually (hinv O' τ' hτ' ξ hAevalIffEval), hLamBound_5.1.mem_nhds hξ] with ζ h₁ hζ
    have h₂ : U.p (π (g • τ ζ)) = ζ := (hLamBound_5.2.2 ζ hζ).2
    rwa [h₂] at h₁

end Arithmetic.MilnorWood.Order
