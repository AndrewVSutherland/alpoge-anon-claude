import P.ShafarevichVarieties.HolomorphicMaps.SourceFinProdFinEquiv
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties.Hodge
open IsNoetherianRingIsAlgebraicCondition in
theorem matrixCondition_24 : MvPolynomialEvalCondition_2 → SubmonoidEtaleCoordinatesCondition_5 := fun _ n r X Y π hp => by
  have submoduleRefl : ∀ y, submoduleInProof_14 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y) := hp.submoduleRefl
  refine ⟨fun c => ⟨⟨_, submoduleInProof_284 π c⟩, fun c' h hc => ⟨differentiableAtGtTop submoduleRefl h hc, fun y hy w => ?_⟩⟩,
    fun ν => ⟨fun y => detEqFromCols fun i => ν (π y i), fun c c' W y h hl => ?_, fun a ha y w => ?_⟩⟩
  · rw [(toPIdentity_2 submoduleRefl h hc hy).1, (toPIdentity_2 submoduleRefl h hc hy).2]
    exact ⟨rfl, rfl⟩
  · replace h : submoduleInProof_14 π c c' := h
    have hc := fun i => (hl i).1
    have hy := h.zModIff.2 fun i => (hl i).2.1
    refine ⟨differentiableAtGtTop submoduleRefl h hc, hy, (h.ev hy fun i => (hl i).2.2).mono ?_⟩
    rintro _ ⟨x, hx, rfl, q⟩
    have e : chartAtToP (fun y => detEqFromCols fun i => ν (π y i)) c' (c' x) = detEqFromCols fun i => chartAtToP ν (c i) (c i (π x i)) := by
      unfold chartAtToP
      rw [(toPIdentity_2 submoduleRefl h hc hx).1, (toPIdentity_2 submoduleRefl h hc hx).2, c'.left_inv hx, continuousLinearMapCompApplyGt, continuousLinearMapCompApplyGt]
      exact congrArg detEqFromCols (funext fun i => by rw [(c i).left_inv (h.zModIff.1 hx i)])
    rw [e]
    simp only [← h.at hx] at q ⊢
    refine ⟨contDiffAtIdealIdentity fun i => (q i).1, ?_⟩
    have f := (hasFDerivAtGtFderiv_2 (𝕜 := ℝ) fun i => (q i).1.differentiableAt (by simp)).fderiv
    refine Eq.trans ?_ (congrArg normLeSingle f).symm
    rw [continuousLinearMapGt, continuousLinearMapGt, funext fun i => (q i).2]
  · rw [hp.g, hp.g, continuousLinearMapGt, fromBlocksIdentity_4, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [equivSymmApplyApplyEq]; exact ha _ _
end ProjectiveVarieties.Hodge
