module
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixLabSubmoduleSomeData
public import P.ResidueConePoints.CoordinateUpdates.ConeRange
import P.ResidueConePoints.ProjectiveLinePoints.RangeEqRangeIoi

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.IsGaloisHouseTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def imageUniv_2 {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] (A₀ : Finset (σ₀ ⊕ σ₁)) (lab : L ≃ₐ[ℚ] L) :
    Finset (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) :=
  (A₀.image some) ×ˢ Finset.univ ∪ (Finset.univ.filter (· ≠ lab)).image fun τ'' => (none, τ'')

open Classical in
theorem coneRangeEqLab (hW : IooCondition) {p n : ℕ} [Fact p.Prime] {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁]
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (j : σ₁) (lab : L ≃ₐ[ℚ] L)
    (hb : ∀ α, MeasurableCondition n (b α)) (hs : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (heq : ∀ τ', τ' ≠ lab → b (none, τ') = b (some (.inr j), τ'))
    (hle : ∀ m μ, b (some (.inr j), lab) m μ ≤ b (none, lab) m μ) (A₀ : Finset (σ₀ ⊕ σ₁)) {t : ℝ} (ht : 0 ≤ t) :
    coneRange p n b (none, lab) (some (.inr j), lab) (imageUniv_2 A₀ lab) t.toNNReal = rangeIoiInr n b j lab A₀ t := by
  have hz : ∀ α m μ, μ ∉ Set.Ioo (1 : ℝ) p → b α m μ = 0 := fun α m μ hμ => by
    by_contra h
    exact hμ (hs α m μ h)
  have hENNRealGt : ∀ α, Cone.eNNRealLeMetric p n (b α) = rangeIoi_2 n (b α) := by
    intro α
    unfold Cone.eNNRealLeMetric rangeIoi_2
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ZeroFreeHalfPlane.unfoldIooEq hW (hs α m), ArithmeticProofFramework.PrimePowerModules.weightMass, ZeroFreeHalfPlane.measureEqIco]
    refine ZeroFreeHalfPlane.icoEqIoi fun μ hμ => ?_
    simp [hz α m μ hμ]
  have hMeasurePrimeGtLab : ∀ m, ArithmeticProofFramework.PrimePowerModules.weightInner p (ZeroFreeHalfPlane.aevalEqRange p fun μ => b (none, lab) m μ - b (some (.inr j), lab) m μ)
      (ZeroFreeHalfPlane.aevalEqRange p fun μ => min t.toNNReal μ.toNNReal) =
      ∫ μ in Set.Ioi (0 : ℝ), ((b (none, lab) m μ : ℝ) - b (some (.inr j), lab) m μ) * min t μ / μ := by
    intro m
    rw [ArithmeticProofFramework.PrimePowerModules.weightInner, ZeroFreeHalfPlane.measureEqIco, ZeroFreeHalfPlane.icoEqIoi]
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ hμ0 => ?_
      by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
      · simp only [ZeroFreeHalfPlane.aevalEqRange, hW.1 p, Set.indicator_of_mem hμ]
        rw [NNReal.coe_sub (hle m μ), NNReal.coe_min, Real.coe_toNNReal _ ht,
          Real.coe_toNNReal _ (Set.mem_Ioi.1 hμ0).le]
      · simp [hz _ m μ hμ, ZeroFreeHalfPlane.aevalEqRange, hW.1 p, Set.indicator_of_notMem hμ]
    · intro μ hμ
      simp [ZeroFreeHalfPlane.aevalEqRange, hW.1 p, Set.indicator_of_notMem hμ]
  have hA : ∑ α ∈ imageUniv_2 A₀ lab, Cone.eNNRealLeMetric p n (b α) =
      ∑ γ ∈ A₀, ∑ τ' : L ≃ₐ[ℚ] L, rangeIoi_2 n (b (some γ, τ')) +
        ∑ τ'' ∈ Finset.univ.filter (· ≠ lab), rangeIoi_2 n (b (some (.inr j), τ'')) := by
    unfold imageUniv_2
    rw [Finset.sum_union]
    · rw [Finset.sum_product, Finset.sum_image, Finset.sum_image]
      · congr 1
        · exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun τ _ => hENNRealGt _
        · refine Finset.sum_congr rfl fun τ hτ => ?_
          rw [hENNRealGt, heq τ (Finset.mem_filter.1 hτ).2]
      all_goals
        intro x _ y _ h
        simpa using h
    · rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [Finset.mem_product, Finset.mem_image] at h1 h2
      obtain ⟨⟨γ, -, hγ⟩, -⟩ := h1
      obtain ⟨τ'', -, h⟩ := h2
      subst h
      simp at hγ
  have hsplit : ∑ τ' : L ≃ₐ[ℚ] L, rangeIoi_2 n (b (some (.inr j), τ')) =
      rangeIoi_2 n (b (some (.inr j), lab)) +
        ∑ τ'' ∈ Finset.univ.filter (· ≠ lab), rangeIoi_2 n (b (some (.inr j), τ'')) := by
    rw [Fintype.sum_eq_add_sum_compl lab]
    congr 1
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  unfold coneRange rangeIoiInr
  rw [Real.coe_toNNReal _ ht, hA, hENNRealGt, hsplit]
  simp only [hMeasurePrimeGtLab]
  ring

end ZeroFreeHalfPlane.Field.QuantitativeImpl.IsGaloisHouseTheory
