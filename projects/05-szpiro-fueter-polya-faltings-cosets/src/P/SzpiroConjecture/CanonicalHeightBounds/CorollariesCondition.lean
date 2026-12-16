module
public import P.SzpiroConjecture.CanonicalHeightBounds.NegCubicDiscr

@[expose] public section

namespace Corollaries

open Filter Topology

noncomputable def limUnderAtTop_6 {W : WeierstrassCurve ℚ} (P : W.toAffine.Point) : ℝ :=
  limUnder atTop fun m : ℕ ↦ ((2 ^ m) • P).naiveHeight / 4 ^ m

def WeierstrassCurveIsGloballyMinimal_24 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    ∀ P : (W.baseChange ℚ).toAffine.Point, ¬ IsOfFinAddOrder P →
      c * Real.log |(W.Δ : ℝ)| ≤ limUnderAtTop_6 P

def CorollariesCondition_347 : Prop := PrimeConditionMaxCondition_2 → WeierstrassCurveIsGloballyMinimal_24

def WeierstrassCurveVariableChange_2 : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ),
    ∃ e : W.toAffine.Point ≃+ (C • W).toAffine.Point, ∃ a b : ℚ, a ≠ 0 ∧
      ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
        (h' : (C • W).toAffine.Nonsingular (a * x + b) y'),
        e (.some x y h) = .some (a * x + b) y' h'

def WeierstrassCurveIsGloballyMinimal_29 : Prop :=
  ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    ∃ A B : ℤ, negCubicDiscr A B ≠ 0 ∧ IsScalingMinimal A B ∧
      Real.log |(W.Δ : ℝ)| ≤ Real.log |(negCubicDiscr A B : ℝ)| + C ∧
      ∃ e : (W.baseChange ℚ).toAffine.Point ≃+ ShortWeierstrassPoint A B, ∃ a b : ℚ, a ≠ 0 ∧
        ∀ (x y : ℚ) (h : (W.baseChange ℚ).toAffine.Nonsingular x y), ∃ (y' : ℚ)
          (h' : (shortWeierstrass A B).toAffine.Nonsingular (a * x + b) y'),
          e (.some x y h) = .some (a * x + b) y' h'

def CorollariesCondition_107 : Prop := WeierstrassCurveIsGloballyMinimal_2 → WeierstrassCurveVariableChange_2 → WeierstrassCurveIsGloballyMinimal_29

def HeightLogHeightCondition : Prop :=
  ∀ a b : ℚ, a ≠ 0 → ∃ C : ℝ, ∀ x : ℚ, |Height.logHeight₁ (a * x + b) - Height.logHeight₁ x| ≤ C

def CorollariesCondition_112 : Prop :=
  PrimeConditionIsOfFinAddOrder → WeierstrassCurveIsGloballyMinimal_29 → CorollariesCondition_24 → HeightLogHeightCondition → WeierstrassCurveIsGloballyMinimal_24

theorem corollariesInProof_302 (hL : CorollariesCondition_98) (hS : CorollariesCondition_107)
    (hM : WeierstrassCurveIsGloballyMinimal_2) (hV : WeierstrassCurveVariableChange_2) (hH : CorollariesCondition_24)
    (hA : HeightLogHeightCondition) (hC : CorollariesCondition_112) : CorollariesCondition_347 :=
  fun hCoeffInProof_8 ↦ hC (hL hCoeffInProof_8) (hS hM hV) hH hA

end Corollaries
