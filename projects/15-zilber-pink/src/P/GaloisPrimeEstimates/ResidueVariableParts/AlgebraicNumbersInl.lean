module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.MeasurableConditionAlgebraic
public import P.GaloisPrimeEstimates.ResidueVariableParts.ValuationCondition
public import P.GaloisPrimeEstimates.ResidueVariableParts.IcoIndicatorLog
public import P.GaloisPrimeEstimates.ResidueVariableParts.RangeIndicator

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ExtendApplyExtendApplyTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem indicatorIndicatorOfMem_2 (g : TendstoFinsetSumCondition) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.LamCondition (g.icoIndicator i₀ i₁) := by
  classical
  have hind : ∀ {i : ℕ} {μ : ℝ}, μ ∈ g.tendstoGtElimDistinct i →
      ∀ i', (g.tendstoGtElimDistinct i').indicator (1 : ℝ → ℝ≥0) μ = if i' = i then 1 else 0 := by
    intro i μ hμ i'
    by_cases hi : i' = i
    · subst hi
      simp [Set.indicator_of_mem hμ]
    · simp only [hi, ↓reduceIte]
      exact Set.indicator_of_notMem
        (fun h' => Set.disjoint_left.mp (ZeroFreeHalfPlane.ToAlgEquivApplyToLinearEquivApplyTheory.disjointInProof_2 g hi) h' hμ) _
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold TendstoFinsetSumCondition.icoIndicator
    split_ifs
    · rw [Finset.sum_congr rfl (fun i' _ => hind hμ i'), Finset.sum_congr rfl (fun i' _ => hind hμ' i')]
    · rfl
  · unfold TendstoFinsetSumCondition.icoIndicator
    split_ifs
    · exact Finset.sum_eq_zero fun i hi =>
        Set.indicator_of_notMem (hμ i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 h)) _
    · rfl

theorem algebraicNumbersInl (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) (AlgebraicNumbersImpl : κ ⊕ Unit → ℕ) (hQ : ∀ γ, K.CardLogCondition (AlgebraicNumbersImpl γ)) :
    K.MeasurableConditionAlgebraic AlgebraicNumbersImpl (PairMemDomUpperData.extendPos (Sum.inl : κ → κ ⊕ Unit) σ fun α => icoIndicatorLog g (K.iA α) (quantitativeInProof_2 p)) := by
  classical
  have hP : (1 : ℝ) ≤ (quantitativeInProof p : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hQ1Impl : (1 : ℝ) ≤ quantitativeInProof_2 p := one_le_pow₀ hP
  have hzeroImpl : MeasurableCondition sc.n (0 : ℕ → ℝ → ℝ≥0) ∧ g.LamCondition (0 : ℕ → ℝ → ℝ≥0) ∧
      ∀ m μ, (0 : ℕ → ℝ → ℝ≥0) m μ ≤ 1 :=
    ⟨⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
      ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩
  refine ⟨fun i => ?_, hQ⟩
  rcases i with ⟨x, τ⟩
  simp only [PairMemDomUpperData.extendPos]
  split_ifs with h
  · rcases x with α | u
    · rw [Sum.inl_injective.extend_apply]
      obtain ⟨-, ⟨hm, hb, hd, hz⟩, hle, -⟩ := expStrictBound g (K.iA α) hQ1Impl
      exact ⟨⟨hm, hb, hd, fun m hm' => hz m (le_trans sc.nBound hm')⟩,
        indicatorIndicatorOfMem_2 g (K.hLogBound_12 α), hle⟩
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; cases ha)]
      exact hzeroImpl
  · exact hzeroImpl

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ExtendApplyExtendApplyTheory_2
