import P.LocalDegreesAtPrimes.LipschitzStepBounds.SublatticeSubCondition2
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.IsClosed
import P.Framework.SubmoduleSystems.L2Filtrations.MemLpGtMeasure
import P.Framework.GaussianModels.StepRankIntegrals.TendstoGtAtTop
import P.Framework.SubmoduleSystems.MeasuredSystems.DirectedPartialSups

open MeasureTheory
open scoped NNReal

noncomputable section

namespace Arithmetic.E.BoundCondition
open ArithmeticProofFramework

private theorem stepIdentity_35 {L : Type*} [CompleteRankLattice L] {y : L2Filtration L} {d t : ℝ} (pos : 0 < t)
    (law : y.rankMeasure = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = gaussianRealReal (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← L2Filtration.rankMeasure_Ici_eq_val_step, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici,
      gaussianRealReal]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]

open ArithmeticProofFramework.RealValuedLattice

theorem lawSqrt : cardOnePoint := by
  intro L _ y v _ law c
  have hsq : ((Real.sqrt (v : ℝ)) ^ 2).toNNReal = v := by
    rw [Real.sq_sqrt (NNReal.coe_nonneg v), Real.toNNReal_coe]
  have h := stepIdentity_35 (y := y) (d := Real.sqrt v) (t := 1) one_pos
    (by rw [hsq]; exact law) c
  rwa [mul_one, div_one] at h

theorem lawSqrt_2 : SubringSublatticeSubCondition := by
  intro hT hV L _ x w v e r b hvImpl hr law hd
  have hsvImpl : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hvImpl)
  have hvalImpl := hV L w v hvImpl law
  have e1 : Real.sqrt (2 * Real.pi * v) = Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul (NNReal.coe_nonneg v)]
  have completionIdentity : ∀ a : ℝ, rel (w.step (a - r)) (w.step a) ≤ r / Real.sqrt (2 * Real.pi * v) := by
    intro a
    have le : w.step a ≤ w.step (a - r) := w.anti (by linarith)
    rw [rel, inf_eq_right.2 le, hvalImpl, hvalImpl, e1]
    have h := hT (Real.sqrt v) (a - r) a hsvImpl
    rw [show a - r - a = -r by ring, abs_neg, abs_of_pos hr] at h
    exact (le_abs_self _).trans h
  have traceBound_2 : ∀ (p q : L2Filtration L) (a : ℝ), dist p q ≤ e → rel (p.step a) (q.step (a - r)) ≤
      (e / r) ^ 2 := by
    intro p q a h
    have c := L2Filtration.relLeDist p q a hr
    have h0 : 0 ≤ dist p q := dist_nonneg
    have h2 : dist p q ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ h0 h 2
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  have h1 : rel (x.step b) (w.step b) ≤ (e / r) ^ 2 + r / Real.sqrt (2 * Real.pi * v) :=
    (relBound_2 _ (w.step (b - r)) _).trans (add_le_add (traceBound_2 x w b hd) (completionIdentity b))
  have h2 : rel (w.step b) (x.step b) ≤ (e / r) ^ 2 + r / Real.sqrt (2 * Real.pi * v) := by
    have t := relBound_2 (w.step b) (w.step (b + r)) (x.step b)
    have c2 := traceBound_2 w x (b + r) (by rwa [dist_comm])
    have g2 := completionIdentity (b + r)
    rw [add_sub_cancel_right] at c2 g2
    linarith
  rw [relIdentity_2, mul_div_assoc]
  linarith

end Arithmetic.E.BoundCondition
