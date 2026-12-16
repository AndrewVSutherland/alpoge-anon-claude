import P.MilnorWoodMethod.CoverReprojections.ArithmeticCondition2

noncomputable section

open MeasureTheory Set Filter Topology Polynomial
open scoped LaurentSeries ENNReal

namespace Arithmetic.MilnorWood.FormsL2Norm
open Hyperbolic (Space)

open OrderLaurentSeriesTheory in
theorem hrDimKer : ValuationConditionFilterCondition := by
  intro L E A γ ψ a ψ' a' D D' ω hA hc hψ hψ' hr hr'
  obtain ⟨k, φ, b, U, x, hφ, hb, H⟩ := orderStrictBound E hA hc
  have hU := H.dimKer
  obtain ⟨σ, hσ⟩ : ∃ σ, ArithmeticCondition_596 U σ := by
    choose! r hr σ hσ using fun z hz => BranchedCoverAnalysis.ballEqX (x := z) L.fderivIdentity_2 hU.1 hz
    exact ⟨σ, fun z hz => ⟨_, (hσ z hz).1, Metric.mem_ball_self (hr z hz), (hσ z hz).2⟩⟩
  obtain ⟨P, hP, hptImpl⟩ := evalDistinct_16 hb hφ hψ hψ' hr hr'
  rw [H.derivIdentity L hσ hψ a hr.1, H.derivIdentity L hσ hψ' a' hr'.1]
  refine BranchedCoverAnalysis.lintegralCongrAeFilterUpwardsEq (((H.derivWeierstrassPIdentity _ (H.detIdentityZeroLeOne P) (H.exists_ne_zero P hP)).image _).measure_zero _)
    fun z hz => ?_
  obtain ⟨O, hO, hzO, subringInProof_506⟩ := hσ z hz.1
  have hpz : (fun _ => U.p z 0) = U.p z := funext fun i => by rw [Subsingleton.elim i 0]
  have hembImpl : DifferentiableAt ℂ (fun (s : ℂ) (_ : Fin 1) => s) (U.p z 0) :=
    differentiableAt_pi.2 fun _ => differentiableAt_id
  have hn : O ∈ 𝓝 fun _ => U.p z 0 := hO.1.mem_nhds (hpz ▸ hzO)
  have hd : ∀ y : A, DifferentiableAt ℂ (fun s => x (σ z fun _ => s) y) (U.p z 0) := fun y =>
    DifferentiableAt.comp (g := fun ξ => x (σ z ξ) y) (U.p z 0) (((H.detIdentityZeroLeOne y).1 O _ hO).differentiableAt hn) hembImpl
  have key := hptImpl (fun s => x (σ z fun _ => s)) (U.p z 0) _ _ ?_ (hd ψ).hasDerivAt (hd ψ').hasDerivAt ?_
  · rw [hpz, subringInProof_506] at key
    exact congrArg (‖·‖ₑ ^ 2) key
  · filter_upwards [hembImpl.continuousAt hn] with s hs
    exact (H.proj _ (hO.2.2 _ hs).1).trans (congrFun (hO.2.2 _ hs).2 0)
  · rw [hpz, subringInProof_506]
    exact fun h => hz.2 ⟨hz.1, h⟩

end Arithmetic.MilnorWood.FormsL2Norm
