import P.ShafarevichVarieties.ReductionOfIdeals.FramesData
import P.ShafarevichVarieties.ReductionOfIdeals.Int
import P.ShafarevichVarieties.ReductionOfIdeals.VandermondeSplittingField
set_option autoImplicit false

open Arithmetic ProjectiveVarieties.B MvPolynomial
namespace ProjectiveVarieties.D
open MemSpanPowAdjoinRootSetTheory
theorem evalIdentityTopMap : CramerGeneratesSolutionsGlobalData → BombieriLang.CharZeroPolynomialCondition → BombieriLang.MvPolynomialFractionRingCondition → CharZeroIntermediateFieldCondition_18 := by
  intro _ evalIdentity_4 finrankIdentity_2 K _ _ fg
  obtain ⟨q, t, θ, P, W, Q, h, j, tb, top, endInProof_4, hEvalDistinctEqPull, aevalIdentityAeval, mQ, matrixLog_2, h0, detIsHomogeneous, ja, ex⟩ := sumIdentity_13 K fg
  choose co hc using ex
  refine ⟨P.natDegree.factorial, q, t, tb, fun κ _ C => ?_⟩
  obtain ⟨e, he⟩ := logHeightBound SmoothHypersurfaces.smoothHypersurfaces_15 P.natDegree mQ C
  refine ((finrankIdentity_2 q (κ × Fin P.natDegree) h e h0).image fun c i => ∑ k, j (c (i, k)) * θ ^ k.1).subset fun σ hσ => ⟨fun z => co (σ z.1) z.2, fun a b t₀ differentiableOnIdentity n z => ?_, funext fun i => (hc (σ i)).symm⟩
  rw [map_mul, mul_ne_zero_iff] at n
  have s := totalDegreeEqAeval_2 detIsHomogeneous _ n.1
  refine he t₀ _ s (endInProof_4.natDegree_map _) ((Polynomial.map_dvd _ matrixLog_2).trans (dvd_of_eq ?_)) (fun k => eval _ (a (z.1, k)) / eval _ b) (fun M _ _ η l r => ?_) z.2
  · rw [Polynomial.map_map, Polynomial.map_map]
    exact congrArg (Q.map ·) (ringHom_ext (fun _ => by simp) fun _ => by simp)
  obtain ⟨π, pl, m, rfl, ht⟩ := evalIdentity_4 K M q t θ P _ η tb.1 top endInProof_4 hEvalDistinctEqPull aevalIdentityAeval r (s.aeval_derivative_ne_zero r)
  have ev : ∀ u : π.A, π.val u = π.φ u := fun u => dif_pos u.2
  have w := fun i => val (a := fun k => a (i, k)) (c := fun k => j (co (σ i) k)) ev pl ht m n.2 (fun k => by rw [← ja, ← ja, ← map_mul]; exact congrArg j (differentiableOnIdentity (i, k))) (hc (σ i))
  have := hσ M { π.A with algebraMap_mem' := totalDegreeEqAeval ev pl } π.val l ⟨π.φ, ev⟩ (fun _ g _ => pl g) (fun i => (ht i).1) (fun i => (w i).1) z.1
  simpa only [fun i => (w i).2, fun i => (ht i).2, Rat.cast_intCast] using this
end ProjectiveVarieties.D
