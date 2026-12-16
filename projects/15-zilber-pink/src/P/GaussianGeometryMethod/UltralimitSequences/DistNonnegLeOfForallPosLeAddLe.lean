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

theorem boundLeMvPolynomial {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) (o : σ → Fin R.n)
    {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.logHeightLeFinrank_2 (z α))
    {ε : ℝ} (hε : 0 < ε) : ∃ τ : W.toConeActMulActionDepthData.CharZeroInjectiveCondition, τ.bound ≤ ε ∧
      ∀ x, matrixInProof x (W.K Z (elimInProof_19 o t)) - ε * idealEqLog x ≤ τ.mvPolynomialInProof_4 x := by
  set N := idealEqLog (W.K Z (elimInProof_19 o t))
  have hN : 0 ≤ N := dist_nonneg
  obtain ⟨v, hvImpl, hNMembership, algebraMapInProof_153⟩ := DepthAsymptoticsTheory.powPos_3 N (5 * (N + ε / 2)) (half_pos hε)
  obtain ⟨τ, hm, hValuationSubringBound, hg⟩ := DepthAsymptoticsTheory.tNeZMod W h o ht (by positivity : 0 < ε / 4) hvImpl
  have algebraMapInProof_147 := DepthAsymptoticsTheory.powBoundInProof_174 (Nat.cast_nonneg τ.m) hvImpl hm
  refine ⟨τ, ?_, fun x => (hg x).trans' ?_⟩
  · rw [ConeActMulActionDepthData.CharZeroInjectiveCondition.bound, hValuationSubringBound]
    nlinarith [mul_le_mul_of_nonneg_right algebraMapInProof_147 (by positivity : 0 ≤ 5 * (N + ε / 2))]
  · nlinarith [mul_le_mul_of_nonneg_right hNMembership (dist_nonneg : 0 ≤ idealEqLog x)]

theorem distNonnegLeOfForallPosLeAddLe {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, 0 < t α ∧ t α ≤ R.logHeightLeFinrank_2 (z α))
    (x : W.X) : matrixInProof x (W.K Z (elimInProof_19 o t)) ≤ W.D x := by
  have hx : 0 ≤ idealEqLog x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, hb, hg⟩ := W.boundLeMvPolynomial h o ht (ε := δ / (2 * (idealEqLog x + 1))) (by positivity)
  have := W.hMvPolynomialLeBound τ x
  have : δ / (2 * (idealEqLog x + 1)) * idealEqLog x ≤ δ / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  nlinarith [hg x, mul_le_mul_of_nonneg_right hb hx]

end DistGtValuationSubringFilterDepth
end ArithmeticProofFramework.Ultralimits
