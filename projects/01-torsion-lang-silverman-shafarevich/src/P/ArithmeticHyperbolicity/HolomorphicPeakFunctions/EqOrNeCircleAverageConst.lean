import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.ClosedBallEuclideanSpace
import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.SphereStrictBound
import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.FderivNonneg
import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.EvalBound

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open Arithmetic.Hyperbolic.UpperSemicontinuousOnCircleMapMemTheory Arithmetic.Hyperbolic.ContinuousToCircleSpanFourierTheory
  Arithmetic.Hyperbolic.CosTwoPiSinTwoPiTheory Arithmetic.Hyperbolic.UpperSemicontinuousOnIffPreimageTheory

namespace Arithmetic.Hyperbolic

theorem eqOrNeCircleAverageConst : ArithmeticHyperbolicCondition_33 := by
  intro hL n Ω w mvPowerSeriesPderiv hw
  refine ⟨fun ht => ⟨hw, fun y v hD => ?_⟩, fderivNonneg_4 mvPowerSeriesPderiv⟩
  rcases eq_or_ne v 0 with rfl | hvImpl
  · simp [Real.circleAverage_const]
  have hS : ∀ ζ ∈ sphere (0 : ℂ) 1, y + ζ • v ∈ Ω := fun ζ hζ =>
    hD ζ (sphere_subset_closedBall hζ)
  have hcont : Continuous fun ζ : ℂ => y + ζ • v := by fun_prop
  have hUpperSemicontinuousOnIdentity : UpperSemicontinuousOn (fun ζ : ℂ => w (y + ζ • v)) (sphere 0 1) :=
    hw.1.comp (g := fun ζ : ℂ => y + ζ • v) hcont.continuousOn hS
  have hb : ∃ b, ∀ ζ ∈ sphere (0 : ℂ) 1, b ≤ w (y + ζ • v) := by
    have key : ∀ ζ ∈ sphere (0 : ℂ) 1, ∃ b, ∀ᶠ ζ' in 𝓝 ζ, b ≤ w (y + ζ' • v) := by
      intro ζ hζ
      obtain ⟨b, hb⟩ := hw.2 _ (hS ζ hζ)
      exact ⟨b, hcont.continuousAt.eventually hb⟩
    choose! B hB using key
    obtain ⟨t, htS, hcov⟩ := (isCompact_sphere (0 : ℂ) 1).elim_nhds_subcover
      (fun ζ => {ζ' | B ζ ≤ w (y + ζ' • v)}) (fun ζ hζ => hB ζ hζ)
    refine ⟨-∑ ζ ∈ t, |B ζ|, fun ζ hζ => ?_⟩
    obtain ⟨isOfFinOrderInProof_8, hMemIUnion, isPrimitiveRoot_16⟩ := mem_iUnion₂.1 (hcov hζ)
    have hsum : |B isOfFinOrderInProof_8| ≤ ∑ ζ ∈ t, |B ζ| :=
      Finset.single_le_sum (f := fun ζ => |B ζ|) (fun _ _ => abs_nonneg _) hMemIUnion
    have hle : B isOfFinOrderInProof_8 ≤ w (y + ζ • v) := isPrimitiveRoot_16
    linarith [neg_abs_le (B isOfFinOrderInProof_8)]
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  obtain ⟨h, hh, hgh, realInProof_78⟩ := continuousLeCircleAverage hUpperSemicontinuousOnIdentity hb (δ := δ / 4) (by positivity)
  obtain ⟨P, hP⟩ := sphereStrictBound (h := fun ζ => h ζ + δ / 4) (hh.add continuous_const)
    (δ := δ / 4) (by positivity)
  have hle : w y ≤ (P.eval 0).re := evalBoundInProof_9 hL mvPowerSeriesPderiv hw ht hvImpl hD P fun ζ hζ => by
    have h1 := hP ζ hζ
    have h2 := hgh ζ hζ
    rw [abs_lt] at h1
    linarith [h1.1]
  have hPc : Continuous fun ζ => (P.eval ζ).re := Complex.continuous_re.comp P.continuous
  have hmono : Real.circleAverage (fun ζ => (P.eval ζ).re) 0 1 ≤
      Real.circleAverage (fun ζ => h ζ + δ / 2) 0 1 := by
    apply Real.circleAverage_mono hPc.continuousOn.circleIntegrable'
      (hh.add continuous_const).continuousOn.circleIntegrable'
    intro ζ hζ
    have h1 := hP ζ (by simpa using hζ)
    rw [abs_lt] at h1
    show (P.eval ζ).re ≤ h ζ + δ / 2
    linarith [h1.2]
  rw [circleAverageEqEval] at hmono
  have haddImpl : Real.circleAverage (fun ζ => h ζ + δ / 2) 0 1 = Real.circleAverage h 0 1 + δ / 2 := by
    rw [Real.circleAverage_fun_add hh.continuousOn.circleIntegrable'
      continuous_const.continuousOn.circleIntegrable', Real.circleAverage_const]
  linarith

end Arithmetic.Hyperbolic
