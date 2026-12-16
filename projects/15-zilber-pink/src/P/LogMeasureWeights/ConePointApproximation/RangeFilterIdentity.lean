module
public import P.LogMeasureWeights.ConePointApproximation.SpanRangeElim
public import P.LogMeasureWeights.ConePointApproximation.MeasurableGe

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem rangeFilterIdentity_3 (hW : IooCondition) (hA : MeasurableCondition n A) (hC : MeasurableCondition n C)
    (hAC : ∀ m, ∀ μ ∈ windowRange p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {δ' : ℝ} {κ : Type} {f : κ → ℝ → ℝ}
    {U : ι → Set ℝ} (hU : MeasurableSetPairwiseCondition p δ' f U) {b : ℕ → ℝ → ℝ≥0} (hb : MeasurableCondition n b) :
    cardEqT p n b C = cardEqT p n b (rangeFilter_4 n U A C) +
      ∑ q ∈ Finset.range n ×ˢ Finset.univ,
        (elimInProof_15 n U A C q.1 q.2 : ℝ) * cardEqT p n b (coneInProof_2 q.1 (gam (U q.2))) := by
  have hIooIdentity : MeasurableSet (windowRange p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  obtain ⟨hpos, hUI, -⟩ := elimEqZero (A := A) (C := C) (n := n) hU
  have hφ := measurableConditionRangeFilter hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  unfold cardEqT
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hH, boundedDegree_138⟩ := GeneralPositionImpl.measurableGe hIooIdentity hb j
  obtain ⟨hP, hPb⟩ := GeneralPositionImpl.measurableGe hIooIdentity hφ j
  have e := GeneralPositionImpl.measurePrimeIdentity_12 (p := p) (Finset.range n ×ˢ Finset.univ)
    (fun q => elimInProof_15 n U A C q.1 q.2) hH boundedDegree_138 hP hPb
    (g := fun q => ZeroFreeHalfPlane.aevalEqRange p (coneInProof_2 q.1 (gam (U q.2)) j))
    (fun q _ => (GeneralPositionImpl.measurableGe hIooIdentity (measurableConditionGam_2 (n := q.1) hW (hU.1 q.2) (hUI q.2) le_rfl) j).1)
    (fun q _ => (GeneralPositionImpl.measurableGe hIooIdentity (measurableConditionGam_2 (n := q.1) hW (hU.1 q.2) (hUI q.2) le_rfl) j).2)
  trans weightInner p (ZeroFreeHalfPlane.aevalEqRange p (b j)) (ZeroFreeHalfPlane.aevalEqRange p (rangeFilter_4 n U A C j) +
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, elimInProof_15 n U A C q.1 q.2 • ZeroFreeHalfPlane.aevalEqRange p (coneInProof_2 q.1 (gam (U q.2)) j))
  · congr 1
    funext μ
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ZeroFreeHalfPlane.aevalEqRange]
    by_cases hμ : μ ∈ windowRange p
    · simp only [Set.indicator_of_mem hμ]
      rw [← rangeFilterIdentity hU.2.1 hpos hU.2.2.1 hAC j μ]
      unfold rangeFilter_2 gam_6
      rw [Finset.sum_product, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [coneInProof_2]
      split_ifs <;> simp
    · simp [Set.indicator_of_notMem hμ]
  · rw [e]

end ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory
