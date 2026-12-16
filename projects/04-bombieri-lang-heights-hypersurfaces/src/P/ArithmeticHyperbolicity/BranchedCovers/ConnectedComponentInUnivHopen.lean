import P.ArithmeticHyperbolicity.BranchedCovers.Algebraic

open Set Topology Filter Metric

namespace Arithmetic.MilnorWood.CoversAndRothBounds
open Hyperbolic (Space)

private lemma arithmeticInProof_244 {X : Type} [TopologicalSpace X] {n : ℕ} {Ω Ω' : Set X} {p : X → Space n}
    {Δ : MvPolynomial (Fin n) ℂ} (h : Ω ⊆ Ω') {O : Set (Space n)} {σ : Space n → X}
    (hs : SpaceMvPolynomialIsCoveringMapOnData.IsOpenDifferentiableOnCondition ⟨Ω, p, Δ⟩ O σ) : SpaceMvPolynomialIsCoveringMapOnData.IsOpenDifferentiableOnCondition ⟨Ω', p, Δ⟩ O σ :=
  ⟨hs.1, hs.2.1, fun ζ hζ => ⟨h (hs.2.2 ζ hζ).1, (hs.2.2 ζ hζ).2⟩⟩

private lemma arithmeticCore_2 {X : Type} [TopologicalSpace X] {n : ℕ} {Ω Ω' : Set X} {p : X → Space n}
    {Δ : MvPolynomial (Fin n) ℂ} (h : Ω ⊆ Ω') {f : X → ℂ} (hf : SpaceMvPolynomialIsCoveringMapOnData.MvPolynomialEvalCondition_3 ⟨Ω', p, Δ⟩ f) :
    SpaceMvPolynomialIsCoveringMapOnData.MvPolynomialEvalCondition_3 ⟨Ω, p, Δ⟩ f := by
  obtain ⟨differentiableAtGtTop, a, C, hC⟩ := hf
  exact ⟨fun O σ hs => differentiableAtGtTop O σ (arithmeticInProof_244 h hs), a, C, fun x hx => hC x (h hx)⟩

private lemma isOpenConnectedComponent_2 (fderivIdentity_2 : FderivMvPolynomialCondition) {X : Type} [TopologicalSpace X] {n : ℕ}
    (p : X → Space n) (Δ : MvPolynomial (Fin n) ℂ) (hU : SpaceMvPolynomialIsCoveringMapOnData.MvPolynomialEvalCondition ⟨univ, p, Δ⟩) (x : X) :
    IsOpen (connectedComponent x) := by
  have hL := fderivIdentity_2 n X ⟨univ, p, Δ⟩ hU
  have hp : Continuous p := continuousOn_univ.mp hL.1
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rw [connectedComponent_eq hy]
  have hΔ : MvPolynomial.eval (p y) Δ ≠ 0 := hU.2.1 y (mem_univ y)
  have hopen : IsOpen {ζ : Space n | MvPolynomial.eval ζ Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval Δ) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (p y) hΔ
  obtain ⟨σ, hσ, hbij⟩ := hL.2.2.1 (ball (p y) r) isOpen_ball (convex_ball _ _) hball
  obtain ⟨i, -, hi⟩ := (hbij (p y) (mem_ball_self hr)).surjOn ⟨mem_univ y, rfl⟩
  have hconn : IsPreconnected (σ i '' ball (p y) r) :=
    (convex_ball _ r).isPreconnected.image _ (hσ i).2.1
  have hsub : σ i '' ball (p y) r ⊆ connectedComponent y :=
    hconn.subset_connectedComponent ⟨p y, mem_ball_self hr, hi⟩
  have valuationAlgebraMap_5 := hL.2.2.2.1 (ball (p y) r) (σ i) (hσ i) (p y) (mem_ball_self hr)
  simp only [hi, nhdsWithin_univ] at valuationAlgebraMap_5
  filter_upwards [valuationAlgebraMap_5, hp.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hr))]
    with z hz hzb
  exact hsub ⟨p z, hzb, hz⟩

theorem bGt_3 : SubalgebraConditionCondition_3 := by
  intro bGt charPOfInjectiveAlgebraMapAlgebra bGt_15 bGt_16 valueEqZero_689 computableGtPow_7 bGt_14 k K ι _ _ _ _ _ n ξ D u hM hξ hD
  obtain ⟨t, Δ, Z, hZImpl, hu⟩ := charPOfInjectiveAlgebraMapAlgebra k K ι n ξ u hM hξ
  obtain ⟨-, -, hΔ, hvalImpl, -⟩ := bGt_15 k K n ξ t Δ Z hZImpl
  obtain ⟨hPullIdentity, ⟨x⟩, hmodImpl⟩ := bGt_16 k K n ξ t Δ Z hZImpl
  have hderImpl := valueEqZero_689 k K n ξ t Δ Z hZImpl D hD
  have hbdImpl := computableGtPow_7 k K n ξ t Δ Z hZImpl
  have hdes := bGt_14 k K n ξ t Δ Z hZImpl
  have hL := bGt.fderivIdentity_2 n _ _ hPullIdentity
  have hclosed := isClosed_connectedComponent (x := x)
  have hopen := isOpenConnectedComponent_2 bGt.fderivIdentity_2 _ _ hPullIdentity x
  have hsub : connectedComponentIn univ x ⊆ univ := subset_univ _
  refine ⟨subalgebraInProof_43 ξ t Δ, subalgebraInProof_148 ξ t Δ (connectedComponentIn univ x), ⟨?_, hL.2.2.2.2.2.2.2 x (mem_univ x), ?_,
    rfl, fun s hs => arithmeticCore_2 hsub (hmodImpl s hs), fun s hs j => ⟨(hderImpl s hs j).1, fun O τ hτ =>
      (hderImpl s hs j).2 O τ (arithmeticInProof_244 hsub hτ)⟩, hbdImpl, hdes _ ?_⟩, fun i => ?_⟩
  · exact Subalgebra.fg_def.mpr ⟨_, ((finite_range ξ).insert _).insert _, rfl⟩
  · rw [connectedComponentIn_univ]
    exact ⟨hclosed, hopen⟩
  · rw [connectedComponentIn_univ]
    exact ⟨hclosed, hopen⟩
  · obtain ⟨S, hS⟩ := hu i
    have hinv : (MvPolynomial.aeval ξ Δ)⁻¹ ∈ subalgebraInProof_43 ξ t Δ :=
      Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert _ _))
    have hmem := mul_mem hinv (hvalImpl S).1
    rwa [hS, inv_mul_cancel_left₀ hΔ] at hmem

end Arithmetic.MilnorWood.CoversAndRothBounds
