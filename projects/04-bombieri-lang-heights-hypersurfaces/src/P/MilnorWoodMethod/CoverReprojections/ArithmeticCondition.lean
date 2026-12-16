import P.MilnorWoodMethod.BranchedCoverFunctions.ProdEqMvPolynomial

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U V W Z : SpaceMvPolynomialIsCoveringMapOnData X n} {f g J : X → ℂ}

def ArithmeticCondition_576 (W : SpaceMvPolynomialIsCoveringMapOnData X n) : Prop :=
  ∀ x ∈ W.Ω, ∃ O σ, W.IsOpenDifferentiableOnCondition O σ ∧ W.p x ∈ O ∧ ∀ᶠ y in 𝓝[W.Ω] x, σ (W.p y) = y

theorem memBallSelf (sh : FderivMvPolynomialCondition) (hU : U.MvPolynomialEvalCondition) : ArithmeticCondition_576 U := by
  intro x hx
  obtain ⟨r, hr, σ, hσ, e⟩ := ballEqX sh hU hx
  have h := (sh n X U hU).2.2.2.1 _ σ hσ _ (mem_ball_self hr)
  exact ⟨_, σ, hσ, mem_ball_self hr, by rwa [e] at h⟩

theorem memBallSelfMemMap (sh : FderivMvPolynomialCondition) (hU : U.MvPolynomialEvalCondition) (hs : V.Ω ⊆ U.Ω) (ho : ∀ x ∈ V.Ω, V.Ω ∈ 𝓝[U.Ω] x) :
    ArithmeticCondition_576 (aevalEqRange U V) := by
  intro x hx
  obtain ⟨r, hr, σ, hσ, e⟩ := ballEqX sh hU (hs hx)
  have h := (sh n X U hU).2.2.2.1 _ σ hσ _ (mem_ball_self hr)
  have hm : σ ⁻¹' V.Ω ∈ 𝓝 (U.p x) := by
    rw [← mem_map, leAntisymmTendstoEq sh hU hσ (mem_ball_self hr), e]
    exact ho x hx
  rw [e] at h
  refine ⟨ball (U.p x) r ∩ interior (σ ⁻¹' V.Ω), σ, ⟨isOpen_ball.inter isOpen_interior,
    hσ.2.1.mono inter_subset_left, fun ξ hξ => ⟨mem_preimage.1 (interior_subset hξ.2), (hσ.2.2 ξ hξ.1).2⟩⟩,
    ⟨mem_ball_self hr, mem_interior_iff_mem_nhds.2 hm⟩, h.filter_mono (nhdsWithin_mono _ hs)⟩

theorem memNhdsTendsto (hW : ArithmeticCondition_576 W) (mvPowerSeriesPderiv : Z.Ω = W.Ω) (hp : ∀ j, Z.OpensDifferentiableAtToMulData fun x => W.p x j)
    (hf : W.OpensDifferentiableAtToMulData f) : Z.OpensDifferentiableAtToMulData f := by
  intro O τ hτ ξ hξ
  have hO := hτ.1.mem_nhds hξ
  obtain ⟨O', σ, hσ, hx, h⟩ := hW (τ ξ) (mvPowerSeriesPderiv ▸ (hτ.2.2 ξ hξ).1)
  have ht : Tendsto τ (𝓝 ξ) (𝓝[W.Ω] (τ ξ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hτ.2.1.continuousAt hO, mem_of_superset hO fun ζ hζ => mvPowerSeriesPderiv ▸ (hτ.2.2 ζ hζ).1⟩
  have hq : DifferentiableAt ℂ (fun ζ => W.p (τ ζ)) ξ :=
    differentiableAt_pi.2 fun j => (hp j O τ hτ).differentiableAt hO
  have hc := ((hf O' σ hσ).differentiableAt (hσ.1.mem_nhds hx)).comp ξ hq
  refine (hc.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [ht.eventually h] with ζ hζ
  simp only [Function.comp_apply, hζ]

theorem arithmeticInProof_109 (hs : V.Ω ⊆ U.Ω) (hf : U.OpensDifferentiableAtToMulData f) : (aevalEqRange U V).OpensDifferentiableAtToMulData f := fun O σ hσ =>
  hf O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨hs (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩

theorem pullInProof_3 {X' : Type} [TopologicalSpace X'] {π : X' → X} (hπ : ContinuousOn π (π ⁻¹' W.Ω)) (hf : W.OpensDifferentiableAtToMulData f) :
    (W.pull π).OpensDifferentiableAtToMulData (f ∘ π) := fun O σ hσ =>
  hf O (π ∘ σ) ⟨hσ.1, hπ.comp hσ.2.1 fun ξ hξ => (hσ.2.2 ξ hξ).1, hσ.2.2⟩

theorem interMemSelfMemNhdsWithinMem (sh : FderivMvPolynomialCondition) (hU : U.MvPolynomialEvalCondition) (hf : U.OpensDifferentiableAtToMulData f) {x : X} (hx : x ∈ U.Ω)
    (h : f x ≠ 0) : {y ∈ U.Ω | f y ≠ 0} ∈ 𝓝[U.Ω] x := by
  exact inter_mem self_mem_nhdsWithin
    ((((sh n X U hU).2.2.2.2.2.1 f hf) x hx).eventually (isOpen_ne.mem_nhds h))

theorem existsHcontContinuousOnIff (sh : FderivMvPolynomialCondition) (hU : U.IsConnectedCondition) (hf : U.OpensDifferentiableAtToMulData f) (hg : U.OpensDifferentiableAtToMulData g)
    (hf₀ : ∃ x ∈ U.Ω, f x ≠ 0) (hg₀ : ∃ x ∈ U.Ω, g x ≠ 0) : ∃ x ∈ U.Ω, f x ≠ 0 ∧ g x ≠ 0 := by
  obtain ⟨x, hx, h⟩ := hg₀
  have hc := ((sh n X U hU.1).2.2.2.2.2.2.1 hU.2.isPreconnected f hf hf₀).1 hx
  obtain ⟨S, hS, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (interMemSelfMemNhdsWithinMem sh hU.1 hg hx h)
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hc S hS
  exact ⟨y, hy'.1, hy'.2, (hsub ⟨hy, hy'.1⟩).2⟩

theorem valueNeZero_221 (sh : FderivMvPolynomialCondition) (hU : U.IsConnectedCondition) {ι : Type} [Finite ι] {F : ι → X → ℂ}
    (hF : ∀ i, U.OpensDifferentiableAtToMulData (F i)) (h₀ : ∀ i, ∃ x ∈ U.Ω, F i x ≠ 0) : ∃ x ∈ U.Ω, ∀ i, F i x ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ x ∈ U.Ω, ∏ i ∈ s, F i x ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact hU.2.nonempty.imp fun x hx => ⟨hx, by simp⟩
    | insert i s hi ih =>
      obtain ⟨x, hx, h⟩ := existsHcontContinuousOnIff sh hU (hF i) (prodGt_24 fun j _ => hF j) (h₀ i) ih
      exact ⟨x, hx, by rw [Finset.prod_insert hi]; exact mul_ne_zero h.1 h.2⟩
  obtain ⟨x, hx, h⟩ := key Finset.univ
  exact ⟨x, hx, fun i => Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)⟩

theorem sepSubsetSubset (h : U.CoeffCondition_4 V J) : V.Ω ⊆ U.Ω := by
  obtain ⟨g, -, e, -⟩ := h.2.2.1
  exact e ▸ sep_subset _ _

theorem arithmeticMem_3 (sh : FderivMvPolynomialCondition) (hU : U.MvPolynomialEvalCondition) (h : U.CoeffCondition_4 V J) {x : X} (hx : x ∈ V.Ω) :
    V.Ω ∈ 𝓝[U.Ω] x := by
  obtain ⟨g, hg, e, -⟩ := h.2.2.1
  rw [e] at hx ⊢
  exact interMemSelfMemNhdsWithinMem sh hU hg.1 hx.1 hx.2

theorem subsetMulInvEqIffEqMulGt (h : U.CoeffCondition_4 V J) (i : Fin n) : (aevalEqRange U V).OpensDifferentiableAtToMulData fun x => V.p x i := by
  have hs := sepSubsetSubset h
  obtain ⟨g, hg, e, hi⟩ := h.2.2.1
  obtain ⟨f, hf, hfg⟩ := hi i
  have hNeInProof : ∀ x ∈ V.Ω, g x ≠ 0 := fun x hx => (e.subset hx).2
  refine arithmeticOrder_3 (hfMulApply (arithmeticInProof_109 hs hf.1) (arithmeticGt_2 (arithmeticInProof_109 hs hg.1) hNeInProof)) fun x hx => ?_
  exact (mul_inv_eq_iff_eq_mul₀ (hNeInProof x hx)).2 (hfg x hx).symm

theorem closureInclusion_2 (sh : FderivMvPolynomialCondition) (hU : U.IsConnectedCondition) (h : U.CoeffCondition_4 V J) :
    U.Ω ⊆ closure V.Ω := by
  obtain ⟨x, hx⟩ := h.2.1
  obtain ⟨g, hg, e, -⟩ := h.2.2.1
  rw [e] at hx ⊢
  exact ((sh n X U hU.1).2.2.2.2.2.2.1 hU.2.isPreconnected g hg.1 ⟨x, hx⟩).1

theorem volumeEqZero_2 (sh : FderivMvPolynomialCondition) (hU : U.IsConnectedCondition) (h : U.CoeffCondition_4 V J) :
    volume (U.p '' (U.Ω \ V.Ω)) = 0 := by
  obtain ⟨x, hx⟩ := h.2.1
  obtain ⟨g, hg, e, -⟩ := h.2.2.1
  rw [e] at hx ⊢
  refine measure_mono_null (image_mono fun y hy => ?_)
    ((sh n X U hU.1).2.2.2.2.2.2.1 hU.2.isPreconnected g hg.1 ⟨x, hx⟩).2
  exact ⟨hy.1, by_contra fun hNeInProof => hy.2 ⟨hy.1, hNeInProof⟩⟩

end Arithmetic.MilnorWood.BranchedCoverAnalysis
