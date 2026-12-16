module
public import P.GaloisPrimeEstimates.ResidueVariableParts.IcoIndicatorLog
public import P.GaloisPrimeEstimates.ExponentialGrids.MeasurableIcoIndicator

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace quantitativeInProof_30

theorem unfoldIcoIndicatorEq (g : TendstoFinsetSumCondition) (iA : ℕ) (Q : ℝ) (m : ℕ) (μ : ℝ) :
    icoIndicatorLog g iA Q m μ = 0 ∨ icoIndicatorLog g iA Q m μ = 1 := by
  unfold icoIndicatorLog TendstoFinsetSumCondition.icoIndicator
  split_ifs with hm
  · by_cases h : iA + 1 ≤ logInProof_33 g iA Q
    · have key := ZeroFreeHalfPlane.IndicatorUnionOfDisjointIocTheory.icoEqIoc g h μ
      have hc : ((∑ i ∈ Finset.Ico (iA + 1) (logInProof_33 g iA Q), (g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) =
          (Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
            (g.β * Real.exp ((logInProof_33 g iA Q : ℝ) * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
        rw [NNReal.coe_sum, ← key]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : μ ∈ g.tendstoGtElimDistinct i <;> simp [Set.indicator, hi]
      rcases Set.indicator_eq_zero_or_self (Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
          (g.β * Real.exp ((logInProof_33 g iA Q : ℝ) * g.η))) (fun _ => (1 : ℝ)) μ with h0 | h1
      · exact Or.inl (NNReal.coe_eq_zero.mp (hc.trans h0))
      · exact Or.inr (NNReal.coe_eq_one.mp (hc.trans h1))
    · left
      rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
  · exact Or.inl rfl

end quantitativeInProof_30

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
