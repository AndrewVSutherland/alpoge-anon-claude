import P.MilnorWoodMethod.RotationNumberBounds.LevelBoundValuationIdentityOrderData

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.CoeffCondition
open Hyperbolic (Space detIdentity)
open _root_.Arithmetic.MilnorWood.Order

private theorem coveringMemUniv {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] {π : Z → X} {Ω : Set X} (h : MatrixSquareAlternatingBlockData G π univ) : MatrixSquareAlternatingBlockData G π Ω where
  covering := fun x _ => h.covering x (mem_univ x)
  cont := h.cont
  inv := h.inv
  surj := fun x _ => h.surj x (mem_univ x)
  trans := fun z z' _ hz' => h.trans z z' (mem_univ _) hz'

private theorem hBSubmodule {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {φ : X → ℝ}
    (h : U.IsCoveringMapOnCondition φ) : U.ContinuousOnClosedBallCondition φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private theorem mvPolynomialIdentity_269 {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (L : Space (n + 1) × Space (n + 1))
    (s : ℂ) : MvPolynomial.eval (mvPolynomialEqAeval s) (U.aevalNeIdeal L).Δ = MvPolynomial.eval (L.1 + s • L.2) U.Δ := by
  simp only [SpaceMvPolynomialIsCoveringMapOnData.aevalNeIdeal, MvPolynomial.aeval_eq_bind₁]
  rw [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
  congr 1
  show _ = MvPolynomial.eval₂Hom (RingHom.id ℂ) _
  congr 1
  funext i
  simp [mvPolynomialEqAeval, mul_comm]

private theorem xMemAdd_2 {X : Type} {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)}
    {L : Space (n + 1) × Space (n + 1)} {s : ℂ} {x : X} (hx : x ∈ (U.aevalNeIdeal L).detLogIff (mvPolynomialEqAeval s)) :
    x ∈ U.detLogIff (L.1 + s • L.2) := by
  obtain ⟨⟨icc_27, hxL⟩, hxs⟩ := hx
  have hs : U.p x (Fin.last n) = s := congrFun hxs 0
  refine ⟨icc_27, ?_⟩
  show U.p x = L.1 + s • L.2
  rw [← hs]
  exact hxL

private theorem pullInProof_14 {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
    (frame : TopologicalSpaceMulActionCondition_3) {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (π : Z → X) (L : Space (n + 1) × Space (n + 1))
    (hU : U.MvPolynomialEvalCondition) (hπ : MatrixSquareAlternatingBlockData G π U.Ω) {f : Z → ℂ} (hf : (U.pull π).OpensDifferentiableAtToMulData f) :
    ((U.aevalNeIdeal L).pull π).OpensDifferentiableAtToMulData f := by
  have hfr := frame (n + 1) X Z G U π hU hπ
  intro O' σ hσ ξ hξ
  obtain ⟨hO', cardInProof_127, hPowEqOne_2⟩ := hσ
  obtain ⟨⟨mvPowerSeriesPderiv, hLogBound_36⟩, hp⟩ := hPowEqOne_2 ξ hξ
  obtain ⟨O, τ, hτ, hO, hSubgroupIdentity⟩ := hfr.2.2.1 (σ ξ) mvPowerSeriesPderiv
  have hloc := (hfr.2.1 O τ hτ).2.2 _ hO
  rw [hSubgroupIdentity] at hloc
  have hValueNeZero_17 : U.p (π (σ ξ)) (Fin.last n) = ξ 0 := congrFun hp 0
  have hA : L.1 + ξ 0 • L.2 = U.p (π (σ ξ)) := by rw [← hValueNeZero_17]; exact hLogBound_36.symm
  have gam_3 : Differentiable ℂ fun ζ : Space 1 => L.1 + ζ 0 • L.2 := by fun_prop
  have ht : Tendsto σ (𝓝 ξ) (𝓝[π ⁻¹' U.Ω] (σ ξ)) :=
    tendsto_nhdsWithin_iff.2 ⟨cardInProof_127.continuousAt (hO'.mem_nhds hξ),
      Filter.mem_of_superset (hO'.mem_nhds hξ) fun ζ hζ => (hPowEqOne_2 ζ hζ).1.1⟩
  have heq : (f ∘ σ) =ᶠ[𝓝 ξ] (f ∘ τ) ∘ fun ζ : Space 1 => L.1 + ζ 0 • L.2 := by
    filter_upwards [ht.eventually hloc, hO'.mem_nhds hξ] with ζ h1 h2
    obtain ⟨⟨-, hFrame_86⟩, hFrame_85⟩ := hPowEqOne_2 ζ h2
    have hValueNonneg_2 : U.p (π (σ ζ)) (Fin.last n) = ζ 0 := congrFun hFrame_85 0
    have hAddIdentity_24 : L.1 + ζ 0 • L.2 = U.p (π (σ ζ)) := by rw [← hValueNonneg_2]; exact hFrame_86.symm
    simp only [Function.comp_apply, hAddIdentity_24]
    exact congrArg f h1.symm
  have hd : DifferentiableAt ℂ ((f ∘ τ) ∘ fun ζ : Space 1 => L.1 + ζ 0 • L.2) ξ :=
    ((hf O τ hτ).differentiableAt (hτ.1.mem_nhds (hA ▸ hO))).comp ξ (gam_3 ξ)
  exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

private theorem quotientMk {X : Type} [TopologicalSpace X] (A : TowerConstantsImpl X) (i : ℕ) (σ : ℂ → A.GenElimCondition i) (m : ℝ)
    (h : A.MonoFamIsClosedIInterData (A.proj i ∘ σ) (A.TowerConstantsCondition_2 m)) :
    ContinuousOnIccCondition (A.N i) (Quotient.mk'' : A.Z → A.GenElimCondition i) σ (MatrixAlgCondition A.c m) := by
  filter_upwards [h] with r hr γ hγ hStarRingEndIdentity_6 g hg
  obtain ⟨l, hl, b, hb⟩ := hr γ hγ (fun θ hθ => by
    show A.proj i (Quotient.mk'' (γ θ)) = A.proj i (σ (circleMap 0 r θ))
    rw [hStarRingEndIdentity_6 θ hθ]) (g : A.G) hg
  refine ⟨l, hl, b, fun t => ?_⟩
  show A.c t (((g ^ l : A.N i) : A.G) • b) = _
  rw [Subgroup.coe_pow]
  exact hb t

theorem bGtFrame_2 : FilterConditionCondition_19 := by
  intro bGt frame specIdentity levels iooNeHasDerivAt aevalEqAlgebraMap bijectiveKer n X _ U A ψ hU hψ matrixZMod_46 i k V L c hV hmaps hmodImpl hL hc evalIdentity_510
  have : Nonempty A.T := ⟨A.t₀⟩
  have hlev := levels X A i
  have hcont : Continuous (A.proj i) := hlev.2.2.1.continuous
  have hP : MatrixSquareAlternatingBlockData (A.N i) (Quotient.mk'' : A.Z → A.GenElimCondition i) univ := hlev.2.2.2.1
  have hπ : MatrixSquareAlternatingBlockData (A.N i) (Quotient.mk'' : A.Z → A.GenElimCondition i) V.Ω := coveringMemUniv hP
  have hProjIdentity : V.ContinuousOnClosedBallCondition (ψ ∘ A.proj i) :=
    ((iooNeHasDerivAt n X U hU).2 (k + 1) (A.GenElimCondition i) V (A.proj i) hV.1 hcont.continuousOn hmaps hmodImpl).2.2.2 ψ hψ
  obtain ⟨f, hf, z₀, hz₀, hfz₀⟩ := bijectiveKer X A i (k + 1) V L c hV hL hc evalIdentity_510
  obtain ⟨O, hOo, hOne, hO⟩ := specIdentity (k + 1) (A.GenElimCondition i) A.Z (A.N i) V Quotient.mk'' f hV hπ hf.1 ⟨z₀, hz₀, hfz₀⟩
  have hLogBound_36 := bGt.line k
  refine ((hLogBound_36.2.2.1 O hOo hOne).and_eventually (hLogBound_36.2.2.2.2.2 (A.GenElimCondition i) V hV.1)).mono ?_
  rintro l ⟨⟨s, hs⟩, hspImpl, -, -, hRelIndexDistinct, -, primeFactorsInProof_6, -, -⟩
  have hsum : PullExpCondition (V.aevalNeIdeal l) Quotient.mk'' f L := by
    refine ⟨pullInProof_14 frame V Quotient.mk'' l hV.1 hπ hf.1, ?_⟩
    obtain ⟨C, hC⟩ := hf.2
    exact ⟨C, fun x hx => hC x hx.1⟩
  have hProjIdentity_2 : ∀ σ, (V.aevalNeIdeal l).PowerSeriesCoeffCondition σ → U.PowerSeriesCoeffCondition (A.proj i ∘ σ) :=
    ((iooNeHasDerivAt n X U hU).2 1 (A.GenElimCondition i) (V.aevalNeIdeal l) (A.proj i) hspImpl hcont.continuousOn
      (fun x hx => hmaps hx.1) fun j => hRelIndexDistinct _ (hmodImpl j)).1
  refine aevalEqAlgebraMap (A.GenElimCondition i) A.Z (A.N i) A.T (V.aevalNeIdeal l) Quotient.mk'' A.c f (ψ ∘ A.proj i) L hspImpl
    (coveringMemUniv hP) A.isDiag (fun g s t => A.matrixCastMulEq g s t) (primeFactorsInProof_6 _ hProjIdentity) (primeFactorsInProof_6 L (hBSubmodule hL))
    hsum ⟨s, ?_, fun x hx => (hO _ hs).2 x (xMemAdd_2 hx)⟩
    fun σ a hσ ha => quotientMk A i σ (-a) (matrixZMod_46 (A.proj i ∘ σ) a (hProjIdentity_2 σ hσ) ha)
  show MvPolynomial.eval (mvPolynomialEqAeval s) (V.aevalNeIdeal l).Δ ≠ 0
  rw [mvPolynomialIdentity_269]
  exact (hO _ hs).1

end Arithmetic.MilnorWood.CoeffCondition
