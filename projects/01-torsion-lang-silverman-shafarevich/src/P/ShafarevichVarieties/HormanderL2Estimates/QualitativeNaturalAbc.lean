import P.ShafarevichVarieties.HormanderL2Estimates.QualitativeNaturalAbc8
import P.ShafarevichVarieties.HormanderL2Estimates.CircleMapCircleAverage
set_option autoImplicit false

open Metric Filter Topology Arithmetic.Hyperbolic

namespace ProjectiveVarieties

theorem qualitativeNaturalAbc_16 : ExplicitBoundsAndL2Inputs → CompletionCondition → SpaceContDiffAtCondition_3 → MvPolynomialEvalCondition_21 := fun z _ T p => by
  refine ⟨_, fun v w₀ r K B Δ tendstoGtAtTop hK hAevalGt hvImpl => LintegralMapOfRealLeEnormTheory.sMemEval tendstoGtAtTop hK hAevalGt hvImpl fun G EvalEvalCondition hG u hu => ?_⟩
  have c : ∀ y ∈ ball w₀ r, ContinuousAt (fun y => Real.log (G y)) y := fun y hy => (hG y hy).1.log (EvalEvalCondition y).ne'
  have wt : ExpCondition (ball w₀ r) fun y => Real.log (G y) :=
    ⟨ContinuousOn.upperSemicontinuousOn fun y hy => (c y hy).continuousWithinAt, fun y hy =>
      ⟨Real.log (G y) - 1, (c y hy).eventually (le_mem_nhds (sub_one_lt _))⟩⟩
  refine ((z.birationalInProof_8 p _ _ isOpen_ball wt).1 fun y hy ψ hψ valuationBound v => ?_).2 w₀ u
    fun ζ hζ => LintegralMapOfRealLeEnormTheory.powMemSpan w₀ (mem_closedBall_zero_iff.1 hζ) hu
  refine T p _ ψ y v 0 (hψ.contDiffAt.of_le (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))) valuationBound ?_
  simp only [Real.exp_log (EvalEvalCondition _)]
  exact (hG y hy).2 v

end ProjectiveVarieties
