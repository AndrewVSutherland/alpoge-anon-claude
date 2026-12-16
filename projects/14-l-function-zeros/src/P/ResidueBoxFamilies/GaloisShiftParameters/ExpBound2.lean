module

public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.OrderReduction.MatrixInProofShift

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane

theorem MatrixInProof.ofApplyLeOne {P : MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.SubringLamCondition m k₀ k₁) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    P.of_applyInProof h η j μ ≤ 1 := by
  unfold MatrixInProof.of_applyInProof
  split_ifs
  · exact hP.2.1 _ _
  · exact zero_le_one

theorem expBound_115 : ∃ subringInProof_20 : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (T' : ℝ), sc.T ≤ T' → T'⁻¹ ≤ sc.e →
    SubringOrderExponentTestData subringInProof_20 sc g T' → (g.β * T') ^ subringInProof_20 ≤ sc.G → sc.τ ≤ (T' ^ subringInProof_20)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ {σ : Type} (P : σ → MatrixInProof) (k₁ : ℤ), (∀ α, (P α).SubringLamCondition sc.n 0 k₁) → k₁ ≤ g.K →
    ∀ (q : ℕ) [NeZero q], sc.Y ^ sc.n * (g.β * T') ^ subringInProof_20 ≤ q → (q : ℝ) ≤ Real.exp sc.T →
    Nonempty (∀ α, w.AtTopMeasureCondition sc q ((P α).of_applyInProof g.β g.η)) := by
  obtain ⟨c, hc⟩ := ZeroFreeHalfPlane.cardBound_6 coefficientNormLamNon
  refine ⟨c, fun w sc g T' h1 h2 h3 h4 h5 h6Impl σ P k₁ hP hk q _ hq1Impl hq2Impl => ?_⟩
  have hJImpl : ∀ α, Nonempty (w.AtTopMeasureCondition sc q ((P α).of_applyInProof g.β g.η)) := fun α =>
    hc w sc g T' h1 h2 h3 h4 h5 h6Impl _ q (MatrixInProof.measurableConditionOfApply (hP α) _ _)
      (MatrixInProof.ofApply_2 (hP α) g le_rfl hk) (MatrixInProof.ofApplyLeOne (hP α) _ _) hq1Impl hq2Impl
  exact ⟨fun α => (hJImpl α).some⟩

end ArtinLSeries
