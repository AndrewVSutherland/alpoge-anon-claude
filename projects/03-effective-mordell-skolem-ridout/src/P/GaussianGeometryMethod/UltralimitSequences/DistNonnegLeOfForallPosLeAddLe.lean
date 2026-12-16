module

public import P.GaussianGeometryMethod.UltralimitSequences.RealZMODConditionLeMul
public import P.GaussianGeometryMethod.UltralimitSequences.EventuallyLeConstBound
import P.GaussianGeometryMethod.UltralimitSequences.ExistsEtaleChart
import P.GaussianGeometryMethod.UltralimitSequences.PowBound2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

namespace DistGtValuationSubringFilterDepth
variable {R : UltrafilterFilterAtTopUniformOnData} {a b c : ℕ → ℕ} (W : DistGtValuationSubringFilterDepth R a b c) {σ : Type} [Fintype σ]

theorem boundLeMvPolynomial {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.logHeightLeFinrank_2 (z α))
    {ε : ℝ} (hε : 0 < ε) : ∃ τ : W.toConeActMulActionDepthData.CharZeroInjectiveCondition, τ.bound ≤ ε ∧
      ∀ x, matrixInProof x (W.K Z (elimInProof_19 o t)) - ε * idealEqLog x ≤ τ.mvPolynomialInProof_4 x := by
  set M := idealEqLog (W.K Z (elimInProof_19 o t))
  have hM : 0 ≤ M := dist_nonneg
  obtain ⟨v, hvImpl, hv₁, hv₂⟩ := DepthAsymptoticsTheory.powPos_3 M (5 * (M + 2 * (ε / 4))) (half_pos hε)
  obtain ⟨τ, count, hValuationSubringBound, mvPolynomialInProof_4⟩ := DepthAsymptoticsTheory.tNeZMod W h o ht (e := ε / 4) (by positivity) hvImpl
  refine ⟨τ, ?_, fun x => le_trans ?_ (mvPolynomialInProof_4 x)⟩
  · calc τ.bound = 5 * (M + 2 * (ε / 4)) * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) := by
          rw [ConeActMulActionDepthData.CharZeroInjectiveCondition.bound, hValuationSubringBound]
          ring
      _ ≤ 5 * (M + 2 * (ε / 4)) * v ^ (1 / 4 : ℝ) := by
          gcongr 5 * _ * ?_
          exact DepthAsymptoticsTheory.powBoundInProof_174 τ.m.cast_nonneg hvImpl count
      _ ≤ ε := by linarith
  · gcongr
    linarith

theorem distNonnegLeOfForallPosLeAddLe {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.logHeightLeFinrank_2 (z α))
    (x : W.X) : matrixInProof x (W.K Z (elimInProof_19 o t)) ≤ W.D x := by
  have hx : 0 ≤ idealEqLog x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, bound, mvPolynomialInProof_4⟩ := W.boundLeMvPolynomial h o ht (ε := δ / (2 * idealEqLog x + 1)) (by positivity)
  have small : δ / (2 * idealEqLog x + 1) * (2 * idealEqLog x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.hMvPolynomialLeBound τ x, mvPolynomialInProof_4 x, mul_le_mul_of_nonneg_right bound hx]

end DistGtValuationSubringFilterDepth
end ArithmeticProofFramework.Ultralimits
