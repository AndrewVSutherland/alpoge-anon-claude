import P.TranscendenceValuations.ErgodicHeights.IsWeightedHomogeneousBoundedContinuousFunction

set_option autoImplicit false
noncomputable section
namespace EffectiveDefinability.AnalyticAtCondition_3
open Filter Set MvPolynomial ErgodicHeights.A Matrix
section uniformMordellCountSharpEqRoot
variable {ι κ M : Type}
abbrev submoduleInProof_6 (κ ι : Type) (e c : ℕ) := (Fin e → κ) × (Fin c → Option ι)
def optionEquivLeftEqZero {e c : ℕ} (s : κ → ℂ) (y : ι → ℂ) (w : submoduleInProof_6 κ ι e c) : ℂ := (∏ i, s (w.1 i)) * ∏ i, (w.2 i).elim 1 y
def inlIdentity_2 [Fintype M] (a : M → ℤ) (m : M → ℂ) : ℂ := ∑ w, a w * m w
def lengthInProof [Fintype M] (a : M → ℤ) : ℕ := ∑ w, (a w).natAbs
def IsAlgebraicSubringCondition (p : Ideal (valuationSubringInProof ι)) : Prop := (range fun τ => idealValuationSubring_3 τ p).Finite
def IsAlgebraicCondition_2 (s : κ → valuationSubringInProof ι) : Prop := ∀ τ, mapDomainEqDegree τ s = s
def fixedFieldMemIcc (S : Set (ι → ℂ)) : Set (ι → ℂ) := {y | ∃ τ : IsUnitCondition, τ ∘ y ∈ S}
def IsAlgebraicInlIdentityCondition (A : NumberFieldFinrankCondition_4) : Prop := ∀ (κ : Type) [Fintype κ] (x : κ → ℂ) (τ : IsUnitCondition), (∀ k, IsAlgebraic ℚ (x k)) → A.h (τ ∘ x) = A.h x
def mvPowerSeries_2 [Fintype M] {X : Type} (S : Set X) (m : X → M → ℂ) (T : ℕ) (a b : M → ℤ) (q : ℕ) : Prop := 0 < q ∧ T * lengthInProof b ≤ q ∧ ∀ x ∈ S, q * inlIdentity_2 a (m x) = inlIdentity_2 b (m x)
end uniformMordellCountSharpEqRoot

def InlIdentityUnivCondition : Prop := ∀ (A : MeasureIsProbabilityMeasureData) (M : Type) [Fintype M] (m : M → ℂ) (a b : M → ℤ), inlIdentity_2 a m ≠ 0 → (∀ T q, mvPowerSeries_2 univ (fun _ : Unit => m) T a b q → Real.log T ≤ A.h m) ∧
  ∀ z : ℂ, z * inlIdentity_2 a m = inlIdentity_2 b m → A.h ![1, z] ≤ A.h m + (lengthInProof a + lengthInProof b)
def SubmoduleCondition_7 : Prop := ∀ (A : MeasureIsProbabilityMeasureData) (ι κ : Type) [Fintype ι] [Fintype κ] e c (s : κ → ℂ) (y : ι → ℂ), s ≠ 0 → (optionEquivLeftEqZero s y : submoduleInProof_6 κ ι e c → ℂ) ≠ 0 ∧
  A.h (optionEquivLeftEqZero s y : submoduleInProof_6 κ ι e c → ℂ) = e * A.h s + c * A.h (ev (existsDifferentiableOnMetric ι) y)

def CharZeroIsAlgClosedCondition : Prop := (∀ a : ℂ, (∀ τ : IsUnitCondition, τ a = a) → a ∈ range ((↑) : ℚ → ℂ)) ∧ ∀ a : ℂ, (range fun τ : IsUnitCondition => τ a).Finite ↔ IsAlgebraic ℚ a
def IdealValuationSubringCondition : Prop := ∃ A, IsAlgebraicInlIdentityCondition A
def IsCompactSpanBoundCondition : Prop := ∀ (ι : Type) [Fintype ι] (y : ι → ℂ), ∃ p : Ideal (valuationSubringInProof ι), p.IsPrime ∧ IsAlgebraicSubringCondition p ∧ ∃ᶠ x in gen p, x ∈ fixedFieldMemIcc {y}
def MvPolynomialAnalyticOnNhdCondition : Prop := ∀ (M : Type) [Fintype M] (W : Submodule ℂ (M → ℂ)), (∀ τ : IsUnitCondition, ∀ w ∈ W, τ ∘ w ∈ W) → W ≤ .span ℂ {w ∈ W | ∃ a : M → ℤ, w = fun k => (a k : ℂ)}
def isHomogeneousMemAlgebraMap {n : ℕ} (P : MvPolynomial (Fin n) ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs
def MvPolynomialDegreeOfCondition_3 : Prop := ∀ n (P : MvPolynomial (Fin n) ℤ) (δ T : ℕ), P ≠ 0 → 0 < T → (∀ i, P.degreeOf i ≤ δ) → ∃ (a w : MvPolynomial (Fin n) ℤ) (q : ℕ), 0 < q ∧ T * isHomogeneousMemAlgebraMap w ≤ q ∧
  isHomogeneousMemAlgebraMap w ≤ (T * (2 * δ + 1) ^ n + 2) ^ 2 ^ n ∧ (∀ i, a.degreeOf i ≤ 2 * δ ∧ w.degreeOf i ≤ 2 * δ) ∧ P ∣ q • a - w ∧ (P ∣ a → w ≠ 0)
def PolynomialIsIntegralCondition : Prop := ∀ (A : MeasureIsProbabilityMeasureData) (w : Polynomial ℂ) (L : ℝ), w ≠ 0 → (∀ i, IsIntegral ℤ (w.coeff i)) → (∀ τ : IsUnitCondition, ∑ i ∈ w.support, ‖τ (w.coeff i)‖ ≤ L) →
  (w.roots.map fun z => A.h ![1, z]).sum ≤ Real.log L
def IdealValuationSubringCondition_14 : Prop := ∀ r, ∃ c : ℝ, ∀ (ι : Type) [Fintype ι] (p : Ideal (valuationSubringInProof ι)) (s : Fin (r + 1) → Fin 2 → valuationSubringInProof ι) A (Λ : ℕ), elimInr p r → IsAlgebraicInlIdentityCondition A → IsAlgebraicSubringCondition p → (∀ i, IsAlgebraicCondition_2 (s i) ∧ s i 1 ∉ p) →
  (ContainsSpecialLinearImpl p fun k : Fin (r + 1) → Fin 2 => ∏ i, s i (k i)) → (∃ᶠ y in gen p, ∑ i, A.h (ev (s i) y) ≤ c * (Λ + 1)) ∨
    ∃ (e : ℕ) (a b : submoduleInProof_6 (Fin (r + 1) → Fin 2) ι e 0 → ℤ) (q : ℕ), let m := fun y => optionEquivLeftEqZero (fun k => ∏ i, ev (s i) y (k i)) y
      mvPowerSeries_2 (idealMvPolynomial_9 p) m (3 ^ (Λ * (e + 1))) a b q ∧ ∃ y ∈ idealMvPolynomial_9 p, inlIdentity_2 a (m y) ≠ 0
def ValuationSubringSubCondition : Prop := ElimInrCondition_3 fun ι _ p _ => ∀ (κ : Type) [Fintype κ] (s : κ → valuationSubringInProof ι) (u v : ℕ), IsAlgebraicSubringCondition p → IsAlgebraicCondition_2 s → Sub (aevalIdentity_2 p (existsDifferentiableOnMetric ι) ^ v) (aevalIdentity_2 p s ^ u) → ∃ c, ∀ j i, ∃ a b : submoduleInProof_6 κ ι (u * j) c → ℤ,
  (∀ y ∈ idealMvPolynomial_9 p, y i ^ (v * j) * inlIdentity_2 a (optionEquivLeftEqZero (ev s y) y) = inlIdentity_2 b (optionEquivLeftEqZero (ev s y) y)) ∧ ∃ y ∈ idealMvPolynomial_9 p, inlIdentity_2 a (optionEquivLeftEqZero (ev s y) y) ≠ 0

end EffectiveDefinability.AnalyticAtCondition_3
