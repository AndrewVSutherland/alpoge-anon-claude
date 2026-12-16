import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.DifferentiableOnLtEqOn
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.ToAddMonoidHomDistinct
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.DifferentiableOnEqSphere
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.AnalyticOnNhdEqMatrix
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.ValuedLeMultiplicative
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.RangeEqMul

open Metric Set Complex Real
open scoped Matrix ComplexOrder

namespace Arithmetic.Hyperbolic

theorem sphereMatrix : AnalyticOnNhdSphereCondition := by
  intro k H hH hpos
  obtain ⟨r, R, hr, hR, G, hG, hGH⟩ :=
    StepProofs.AnalyticOnNhdSphereCondition.DifferentiableNegMkPiRingTheory.differentiableOnLtEqOn hH
  have hMatrixIdentity_2 : ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (G z)).PosDef := fun z hz => by
    rw [hGH hz]; exact hpos z hz
  obtain ⟨c, hc, R', hR', hDivLeSelfIdentity, q, hq0Impl, hq, hcon⟩ :=
    StepProofs.AnalyticOnNhdSphereCondition.ThickeningMemThickeningIffTheory.toAddMonoidHomDistinct hr hR hG.continuousOn hMatrixIdentity_2
  set ρ : ℝ := (1 + R') / 2 with hρ
  have hOneBound_59 : 1 < ρ := by rw [hρ]; linarith
  have hDifferentiableOnPi : ρ < R' := by rw [hρ]; linarith
  have hRStrictBound : ρ < R := lt_of_lt_of_le hDifferentiableOnPi hDivLeSelfIdentity
  have hContinuousOnIdentity_14 : ContinuousOn G (sphere 0 ρ) := hG.continuousOn.mono fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨by rw [hz]; linarith, by rw [hz]; exact hRStrictBound⟩
  have hSphere : ∀ z ∈ sphere (0 : ℂ) ρ, ∀ ξ : Fin k → ℂ,
      ∑ i, ‖ξ i - ∑ j, (c : ℂ) * G z i j * ξ j‖ ^ 2 ≤ q ^ 2 * ∑ i, ‖ξ i‖ ^ 2 := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact hcon z (by rw [hz]; linarith) (by rw [hz]; exact hDifferentiableOnPi)
  have hcol : ∀ j : Fin k, ∃ R₁ : ℝ, 1 < R₁ ∧ ∃ v : ℂ → Fin k → ℂ, DifferentiableOn ℂ v (ball 0 R₁) ∧
      ∀ m : ℕ, (∮ z in C(0, 1), (z ^ (m + 1))⁻¹ •
        (fun i => (c : ℂ) * ∑ l, G z i l * v z l - (Pi.single j (1 : ℂ) : Fin k → ℂ) i)) = 0 := by
    intro j
    choose a ha using fun N => StepProofs.AnalyticOnNhdSphereCondition.IntegralSubZpowOfNeIntervalTheory.rangeEqMul_4 (by linarith) hq0Impl hq hContinuousOnIdentity_14 hSphere (Pi.single j 1) N
    exact StepProofs.AnalyticOnNhdSphereCondition.CircleIntegralEqOfDifferentiableOnTheory_2.valuedLeMultiplicative hr hOneBound_59 hRStrictBound hG _ a (fun N => (ha N).1) (fun N => (ha N).2)
  choose unpairPair houseCoeff v hvImpl hvc using hcol
  obtain ⟨R₁, hR₁, hByIdentity_304⟩ : ∃ R₁ : ℝ, 1 < R₁ ∧ ∀ j, R₁ ≤ unpairPair j := by
    rcases isEmpty_or_nonempty (Fin k) with hk | hk
    · exact ⟨2, by norm_num, fun j => isEmptyElim j⟩
    · obtain ⟨j₀, -, hMulLeAdd⟩ := Finset.exists_min_image Finset.univ unpairPair Finset.univ_nonempty
      exact ⟨unpairPair j₀, houseCoeff j₀, fun j => hMulLeAdd j (Finset.mem_univ j)⟩
  set V : ℂ → Fin k → Fin k → ℂ := fun z i j => v j z i with hVdef
  have hDerivBound : DifferentiableOn ℂ V (ball 0 R₁) := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    exact differentiableOn_pi.1 ((hvImpl j).mono (ball_subset_ball (hByIdentity_304 j))) i
  set A : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < min R R₁} with hA
  have pointInProof_17 : A ⊆ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := fun z hz => ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩
  have hstrictImpl : A ⊆ ball 0 R₁ := fun z hz => by
    rw [mem_ball_zero_iff]; exact hz.2.trans_le (min_le_right _ _)
  set W : ℂ → Fin k → Fin k → ℂ := fun z i j =>
    (c : ℂ) * ∑ l, G z i l * V z l j - (1 : Matrix (Fin k) (Fin k) ℂ) i j with hWdef
  have hWEqPolynomial : DifferentiableOn ℂ W A := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    refine (DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun l _ => ?_) _).sub_const _
    exact (differentiableOn_pi.1 (differentiableOn_pi.1 (hG.mono pointInProof_17) i) l).mul
      (differentiableOn_pi.1 (differentiableOn_pi.1 (hDerivBound.mono hstrictImpl) l) j)
  have hsA : sphere (0 : ℂ) 1 ⊆ A := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨by rw [hz]; exact hr, by rw [hz]; exact lt_min hR hR₁⟩
  have hNeInProof : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 0 := fun z hz h => by
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz; norm_num at hz
  have hpowImpl : ∀ n : ℕ, ContinuousOn (fun z : ℂ => (z ^ (n + 1))⁻¹) (sphere 0 1) := fun n =>
    ((continuous_pow _).continuousOn).inv₀ fun z hz => pow_ne_zero _ (hNeInProof z hz)
  have coeffReverse : ∀ n : ℕ, CircleIntegrable (fun z => (z ^ (n + 1))⁻¹ • W z) 0 1 := fun n =>
    ((hpowImpl n).smul (hWEqPolynomial.continuousOn.mono hsA)).circleIntegrable zero_le_one
  have hWcImpl : ∀ n : ℕ, (∮ z in C(0, 1), (z ^ (n + 1))⁻¹ • W z) = 0 := by
    intro n
    ext i j
    have hMatrixIdentity_92 := congrFun (hvc j n) i
    have hL : ∀ (F : ℂ → Fin k → Fin k → ℂ), CircleIntegrable F 0 1 →
        (∮ z in C(0, 1), F z) i j = ∮ z in C(0, 1), F z i j := by
      intro F hF
      have := ((ContinuousLinearMap.proj j).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => Fin k → ℂ) i)).intervalIntegral_comp_comm
          hF.out
      simpa [circleIntegral] using this.symm
    have basisInProof_18 : ∀ (F : ℂ → Fin k → ℂ), CircleIntegrable F 0 1 →
        (∮ z in C(0, 1), F z) i = ∮ z in C(0, 1), F z i := by
      intro F hF
      have := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) i).intervalIntegral_comp_comm
          hF.out
      simpa [circleIntegral] using this.symm
    have hci : CircleIntegrable (fun z => (z ^ (n + 1))⁻¹ •
        (fun i => (c : ℂ) * ∑ l, G z i l * v j z l - (Pi.single j (1 : ℂ) : Fin k → ℂ) i)) 0 1 := by
      refine ((hpowImpl n).smul ?_).circleIntegrable zero_le_one
      have hValuationEqOne_4 : sphere (0 : ℂ) 1 ⊆ ball 0 (unpairPair j) := fun z hz => by
        rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff, hz]; exact houseCoeff j
      refine continuousOn_pi.2 fun i' => ?_
      refine (continuousOn_const.mul (continuousOn_finsetSum _ fun l _ => ?_)).sub continuousOn_const
      exact (continuousOn_pi.1 (continuousOn_pi.1 (hG.continuousOn.mono (hsA.trans pointInProof_17)) i') l).mul
        (continuousOn_pi.1 ((hvImpl j).continuousOn.mono hValuationEqOne_4) l)
    rw [hL _ (coeffReverse n), Pi.zero_apply, Pi.zero_apply]
    rw [basisInProof_18 _ hci, Pi.zero_apply] at hMatrixIdentity_92
    rw [← hMatrixIdentity_92]
    congr 1
    funext z
    simp only [hWdef, hVdef, Pi.smul_apply, smul_eq_mul, Matrix.one_apply, Pi.single_apply]
  obtain ⟨R₂, hR₂, Y, hY, hY0Impl, hWY⟩ :=
    StepProofs.AnalyticOnNhdSphereCondition.IntervalIntegralConjContinuousOnTheory.differentiableOnEqSphere (W := W) hr (lt_min hR hR₁) hWEqPolynomial hWcImpl
  refine StepProofs.AnalyticOnNhdSphereCondition.DiagonalConjTransposeZeroLtRealTheory.analyticOnNhdEqMatrix (lt_min hR₁ hR₂) hc hpos
    (hDerivBound.mono (ball_subset_ball (min_le_left _ _))) (hY.mono (ball_subset_ball (min_le_right _ _)))
    hY0Impl fun z hz => ?_
  ext i j
  have h2 := congrFun (congrFun (hWY z hz) i) j
  simp only [Matrix.of_apply] at h2
  rw [Matrix.add_apply, ← h2]
  simp [hWdef, Matrix.mul_apply, hGH hz, Finset.mul_sum, mul_comm, mul_left_comm]

end Arithmetic.Hyperbolic
