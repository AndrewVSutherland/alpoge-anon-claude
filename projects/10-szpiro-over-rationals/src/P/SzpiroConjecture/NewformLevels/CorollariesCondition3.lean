module
public import P.SzpiroConjecture.NewformLevels.CorollariesCondition

@[expose] public section

namespace Corollaries

def WeierstrassCurveCuspFormCondition_6 : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.Δ ≠ 0 → ∃ (M : ℕ) (f : CuspForm (CongruenceSubgroup.Gamma0 M) 2) (w : ℤ),
    1 ≤ M ∧ (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n = ((W.LFunction n : ℤ) : ℂ)) ∧
      (w = 1 ∨ w = -1) ∧ ∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
        f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ

def WeierstrassCurveCuspFormCondition_5 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ∃ (M : ℕ) (f : CuspForm (CongruenceSubgroup.Gamma0 M) 2) (w : ℤ),
    1 ≤ M ∧ M ∣ 1728 * ∏ p ∈ W.Δ.natAbs.primeFactors, (if (p : ℤ) ∣ W.c₄ then p ^ 2 else p) ∧
      (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n = (((W.baseChange ℚ).LFunction n : ℤ) : ℂ)) ∧
      (w = 1 ∨ w = -1) ∧ ∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
        f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ

theorem corollariesInProof_414 (h : WeierstrassCurveCuspFormCondition_6) : WeierstrassCurveCuspFormCondition_4 := by
  intro W hW
  obtain ⟨M, f, w, hM, hq, hw, hf⟩ := h W hW
  refine ⟨M, f, hM, hq, ?_⟩
  rcases hw with rfl | rfl
  · exact ⟨1, by simpa using hf⟩
  · exact ⟨-1, by simpa using hf⟩

def CorollariesCondition_614 : Prop :=
  WeierstrassCurvePeriodPairCondition → WeierstrassCurveIsGloballyMinimal → WeierstrassCurveCuspFormCondition → WeierstrassCurveMaxCondition → WeierstrassCurveIsGloballyMinimal_9 →
    WeierstrassCurvePeriodPairCondition_10 → WeierstrassCurvePeriodPairCondition_12 → WeierstrassCurveCuspFormCondition_5 → WeierstrassCurveIsGloballyMinimal_25 ∧ WeierstrassCurveIsGloballyMinimal_27

end Corollaries
