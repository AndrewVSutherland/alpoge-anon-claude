import P.ShafarevichVarieties.HolomorphicMaps.SourceFinProdFinEquiv
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties.Hodge.IsNoetherianRingIsAlgebraicCondition
variable {n r : ℕ}

theorem fderivIdentity_3 {θ : Fin r → E n → E n} {z : E (r * n)} (h : ∀ i, ContDiffAt ℝ ∞ (θ i) (zMemRange z i)) (i i' : Fin r) (j k : Fin n) (a : ℂ) :
    fderiv ℝ (fun z => idealIdentity θ z (finProdFinEquiv (i, j))) z (Pi.single (finProdFinEquiv (i', k)) a) =
      if i = i' then fderiv ℝ (fun z => θ i z j) (zMemRange z i) (Pi.single k a) else 0 := by
  have e : (fun z => idealIdentity θ z (finProdFinEquiv (i, j))) = (fun z => θ i z j) ∘ lieInProof_7 ℝ i :=
    funext fun z => congrFun (equivSymmApplyApplyEq (fun i => θ i (zMemRange z i)) i) j
  have q : DifferentiableAt ℝ (fun z => θ i z j) (lieInProof_7 ℝ i z) := differentiableAt_pi.1 ((h i).differentiableAt (by simp)) j
  rw [e, (q.hasFDerivAt.comp z (lieInProof_7 ℝ i).hasFDerivAt).fderiv]
  show fderiv ℝ (fun z => θ i z j) (zMemRange z i) (zMemRange (Pi.single _ a) i) = _
  rw [singleIdentity_95]
  by_cases t : i = i' <;> simp [t]

@[reducible] def integralBound (r : ℕ) (X : submonoidInProof_2 n) : ChartedSpace (E (r * n)) (Fin r → X.M) where
  atlas := Set.range fun y : Fin r → X.M => mk (.refl _) fun i => chartAt (E n) (y i)
  chartAt y := mk (.refl _) fun i => chartAt (E n) (y i)
  mem_chart_source y := (submoduleInProof_284 _ _).zModIff.2 fun i => mem_chart_source _ (y i)
  chart_mem_atlas y := ⟨y, rfl⟩

theorem contDiffAtIdentity (X : submonoidInProof_2 n) {Y : Type} [TopologicalSpace Y] {π : Y ≃ₜ (Fin r → X.M)} [ChartedSpace (E (r * n)) Y]
    (submoduleRefl : ∀ y, submoduleInProof_14 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y)) (y : Y) :
    ∃ c θ, SourceChartAtCondition c ∧ y ∈ c.source ∧ ContDiffAtCondition (pullToP (fun y => valuationLePow fun i => X.g (π y i)) c) θ (c y) := by
  choose c θ hc hm hp using fun i => X.contDiffAtIdentity (π y i)
  have h := submoduleInProof_284 π c
  refine ⟨mk π c, idealIdentity θ, differentiableAtGtTop submoduleRefl h hc, h.zModIff.2 hm, (h.ev (h.zModIff.2 hm) hp).mono ?_⟩
  rintro _ ⟨x, hx, rfl, q⟩
  have e : pullToP (fun y => valuationLePow fun i => X.g (π y i)) (mk π c) (mk π c x) = valuationLePow fun i => pullToP X.g (c i) (c i (π x i)) := by
    unfold pullToP
    rw [(toPIdentity_2 submoduleRefl h hc hx).1, (mk π c).left_inv hx, pullIdentity_19]
    exact congrArg valuationLePow (funext fun i => by rw [(c i).left_inv (h.zModIff.1 hx i)])
  rw [e]
  simp only [← h.at hx] at q ⊢
  refine ⟨contDiffAtIdealIdentity fun i => (q i).1, fun a b => ?_⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨i', k⟩, rfl⟩ := finProdFinEquiv.surjective b
  simp only [isPullbackSpec, primrecGtEncode, fderivIdentity_3 fun i => (q i).1, finProdFinEquivIdentity]
  by_cases t : i = i'
  · subst t
    simp only [if_true]
    exact (q i).2 j k
  · simp [t, Ne.symm t]

theorem submoduleRefl (r : ℕ) (X : submonoidInProof_2 n) (y : Fin r → X.M) :
    submoduleInProof_14 (.refl _) (fun i => chartAt (E n) (Homeomorph.refl (Fin r → X.M) y i)) (@chartAt (E (r * n)) _ _ _ (integralBound r X) y) :=
  submoduleInProof_284 (.refl _) fun i => chartAt (E n) (y i)

def finrankEqSubmodule (r : ℕ) (X : submonoidInProof_2 n) : submonoidInProof_2 (r * n) :=
  letI := integralBound r X
  { M := Fin r → X.M
    ch := integralBound r X
    differentiableAtGtTop := fun y => differentiableAtGtTop (π := .refl _) (submoduleRefl r X) (submoduleRefl r X y) fun i => X.differentiableAtGtTop (y i)
    g := fun y => valuationLePow fun i => X.g (Homeomorph.refl (Fin r → X.M) y i)
    pos := fun _ => posDefInProof_21 fun _ => X.pos _
    contDiffAtIdentity := contDiffAtIdentity X (π := .refl _) (submoduleRefl r X) }
end ProjectiveVarieties.Hodge.IsNoetherianRingIsAlgebraicCondition

namespace ProjectiveVarieties.Hodge
theorem smoothHypersurfacesEffectiveFormMap : MvPolynomialEvalCondition_2 → SubmonoidEtaleCoordinatesCondition_4 := fun _ _ r X =>
  ⟨IsNoetherianRingIsAlgebraicCondition.finrankEqSubmodule r X, .refl (Fin r → X.M), fun y => ⟨(IsNoetherianRingIsAlgebraicCondition.submoduleRefl r X y).1, (IsNoetherianRingIsAlgebraicCondition.submoduleRefl r X y).2⟩, fun y w => IsNoetherianRingIsAlgebraicCondition.starIdentity_30 (fun i => X.g (y i)) w⟩
end ProjectiveVarieties.Hodge
