import P.TranscendenceValuations.ComputableDegreeBounds.PreIrreducible
import P.TranscendenceValuations.ComputableDegreeBounds.Val2

set_option autoImplicit false
namespace UniformPoints.ToRatAlgHomCompElimTheory
open MvPolynomial IntermediateField
theorem top : UniformPoints.HImageDisjointAckConditionCondition := fun ⟨D, continuousGtFderiv, existsMvPolynomialIdeal⟩ ⟨c, cc, core⟩ => by
  refine ⟨fun σ => c (4 * σ + D σ), cc.comp (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (.const 4) .id) continuousGtFderiv), fun k _ _ _ σ N l t ht F hF X cut dom => ?_⟩
  obtain ⟨α, a⟩ := aevalEqSpan F hF
  obtain ⟨K, L, _, _, _, _, j, ξ, κ, r, mulMemToSubmodule, m, lm, η, f, uniformPointsSucc, s, g⟩ := (existsMvPolynomialIdeal σ).2 k N l X α cut dom
  have nz : ∀ P, aeval ξ P ≠ 0 → ∃ x ∈ X, eval x P ≠ 0 := fun P o => by_contra fun u => o ((g P).2 fun x m => not_not.1 fun w => u ⟨x, m, w⟩)
  obtain o | o := (UniformBounds.GeneralPosition.points (F : Set k) X).eq_empty_or_nonempty
  · exact ⟨1, totalDegree_one.trans_le (Nat.zero_le _), nz 1 (by simp), fun x m => (o.le m).elim⟩
  obtain ⟨x, valuationBound, hx⟩ := iioIffEval o (b := N + 2) (by simp) (by omega)
  obtain ⟨e, he⟩ := algebraMapIdentity_15 κ x fun i j => Submodule.span_mono s (a _ ((valuationBound i).2 j))
  have epImpl : ∀ i, mvPolynomialEqAeval N κ (algebraMap (adjoin ℚ t) k ∘ e) i = x i := fun i => funext (he i)
  obtain ⟨n, ln, P, p, d, z⟩ := core (4 * σ + D σ) k K L j m _ N σ r κ ξ η f trivial (by omega) uniformPointsSucc (adjoin ℚ t) (algebraMap _ k) e
    (fun S => (pts (algebraMap (adjoin ℚ t) k) ht Subtype.prop S).map fun f => f.toRingHom.toRatAlgHom) fun i P p => by
      rw [epImpl]
      exact (g P).1 p _ (valuationBound i).1
  exact ⟨P, d.trans ln, nz P p, (hx n P d).1 (Set.forall_mem_image.2 fun i w => epImpl i ▸ z i w)⟩
end UniformPoints.ToRatAlgHomCompElimTheory
