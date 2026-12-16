module

public import P.ResidueBoxFamilies.CoefficientNets.IcoRowLeIcoIndicator

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2.RowMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem measurableConditionRow {g : TendstoFinsetSumCondition} {i₀ kl hMap m k d n : ℕ} (hK : i₀ + hMap ≤ g.K) (hmn : m ≤ n)
    (factorialInProof_2 : k + (d + 1) = m) {row : ℕ} (mulLeAdd : row ≤ k) :
    ZeroFreeHalfPlane.MeasurableCondition n (rowInProof_4 m k (icoRow g i₀ kl hMap m d) row) ∧ ZeroFreeHalfPlane.MeasurableCondition n (oneGt_2 (icoRow g i₀ kl hMap m d) row) ∧
      g.LamCondition (rowInProof_4 m k (icoRow g i₀ kl hMap m d) row) ∧ g.LamCondition (oneGt_2 (icoRow g i₀ kl hMap m d) row) := by
  classical
  obtain ⟨⟨htm, -, hRow_2, htzImpl⟩, ⟨htc, hto⟩, htle⟩ := measurableConditionLeIcoRow (kl := kl) hK hmn d row
  obtain ⟨-, -, -, hbl, -⟩ := rowIdentity_8 (g := g) (i₀ := i₀) (kl := kl) (hMap := hMap) factorialInProof_2 mulLeAdd
  have hSubNeSubNeZero := (measurableConditionEqIcoRow (kl := kl) (k := m) (row := row) hK hmn).2.2
  have hle1 : ∀ j μ, icoRow g i₀ kl hMap m d row j μ ≤ 1 := fun j μ =>
    (htle j μ).trans (by rcases hSubNeSubNeZero j μ with h | h <;> simp [h])
  have hupImpl : ∀ j μ, icoRow g i₀ kl hMap m d row (j + 1) μ = 1 → icoRow g i₀ kl hMap m d row j μ = 1 := by
    intro j μ h
    have h' := hRow_2 j μ
    rw [h] at h'
    exact le_antisymm (hle1 j μ) h'
  refine ⟨⟨fun j => ?_, ⟨artinLSeries_30 m k, hbl⟩, fun j μ => ?_, fun j hj => ?_⟩,
    ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩,
    ⟨fun j i hi μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩,
    ⟨fun j i hi μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩⟩
  · exact Measurable.ite (p := fun μ => icoRow g i₀ kl hMap m d row j μ = 1)
      (htm j (measurableSet_singleton 1)) measurable_const (htm j)
  · by_cases h1 : icoRow g i₀ kl hMap m d row j μ = 1
    · calc rowInProof_4 m k (icoRow g i₀ kl hMap m d) row (j + 1) μ ≤ artinLSeries_30 m k := hbl _ _
        _ = rowInProof_4 m k (icoRow g i₀ kl hMap m d) row j μ := by simp [rowInProof_4, h1]
    · have h2 : icoRow g i₀ kl hMap m d row (j + 1) μ ≠ 1 := fun h => h1 (hupImpl j μ h)
      simpa [rowInProof_4, h1, h2] using hRow_2 j μ
  · funext μ
    simp [rowInProof_4, htzImpl j hj]
  · exact Measurable.ite (p := fun μ => icoRow g i₀ kl hMap m d row j μ = 1)
      (htm j (measurableSet_singleton 1)) measurable_const measurable_const
  · simp only [oneGt_2]
    split_ifs <;> simp
  · by_cases h2 : icoRow g i₀ kl hMap m d row (j + 1) μ = 1
    · simp [oneGt_2, h2, hupImpl j μ h2]
    · simp [oneGt_2, h2]
  · funext μ
    simp [oneGt_2, htzImpl j hj]
  · simp only [rowInProof_4]
    rw [htc j i hi μ hμ μ' hμ']
  · simp [rowInProof_4, hto j μ hμ]
  · simp only [oneGt_2]
    rw [htc j i hi μ hμ μ' hμ']
  · simp [oneGt_2, hto j μ hμ]

end ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2.RowMeasureTheoryTheory
