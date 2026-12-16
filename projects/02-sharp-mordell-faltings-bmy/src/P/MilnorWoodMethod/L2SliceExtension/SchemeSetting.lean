import P.MilnorWoodMethod.L2SliceExtension.Closed

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace Arithmetic.MilnorWood.L2Extension
open Hyperbolic (Space detIdentity fderivInProof endInProof_2 fderivInProof_2 tendstoGtAtTop_3 ContDiffHasCompactSupportCondition IsOpenContDiffOnCondition)

def MeasurableSpaceTopologicalSpace_5 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : MvPolynomialSubmoduleSubgroupData Y n) (φ : Y → ℝ)
  (τ : Space n → ℝ) (α : Y → Space n) (b : Y → ℂ), C.ValuationCondition → C.SmoothImpl φ → GenColCondition C.base τ → MemLp α 2 C.μ →
  MemLp b 2 C.μ → C.ClosedImpl α → C.SecCondition (fun x => Real.exp (-φ x) • α x) b →
    Integrable (fun x => polynomialMvPolynomial_2 τ (φ ∘ C.sec x) (C.p x) (α x) (b x)) C.μ ∧
      ∫ x, polynomialMvPolynomial_2 τ (φ ∘ C.sec x) (C.p x) (α x) (b x) ∂C.μ ≤ 0

def CharZeroModelCondition_11 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : MvPolynomialSubmoduleSubgroupData Y n) (ψ : Y → ℝ) (c : ℝ)
  (a v : Y → Space n) (b : Y → ℂ), C.ValuationCondition → ContinuousOn ψ C.mvPolynomialEqAdjoin → (∀ x ∈ C.mvPolynomialEqAdjoin, |ψ x| ≤ c) → MemLp a 2 C.μ →
  C.SecCondition a b → MemLp v 2 C.μ → C.ClosedImpl v → ∃ α : Y → Space n, MemLp α 2 C.μ ∧ C.ClosedImpl α ∧
    C.SecCondition (fun x => Real.exp (-ψ x) • α x) b ∧
    ∫ x, detIdentity (α x) * Real.exp (-ψ x) ∂C.μ ≤ ∫ x, detIdentity (a x) * Real.exp (ψ x) ∂C.μ ∧
    ∫ x, evalEqZero (v x) (a x) ∂C.μ = ∫ x, evalEqZero (v x) (Real.exp (-ψ x) • α x) ∂C.μ

def ConeNumberFieldCondition_3 : Prop := ∀ (n : ℕ) (τ ψ : Space n → ℝ) (y v a : Space n) (b : ℂ) (F A L f t ε : ℝ), 0 < t → 0 < ε →
  0 ≤ F → 0 ≤ τ y → L ≤ fderivInProof ψ y a → f ≤ ψ y →
  (0 < A → 0 ≤ τ y * L - fderivInProof τ y a - ‖fderivInProof_3 τ y a‖ ^ 2 / A →
    ‖evalEqZero v a‖ ^ 2 ≤ F * (τ y * L - fderivInProof τ y a - ‖fderivInProof_3 τ y a‖ ^ 2 / A) →
      2 * ‖evalEqZero v (Real.exp (-ψ y) • a)‖ ≤
        t * (F * Real.exp (-f)) + t⁻¹ * (polynomialMvPolynomial_2 τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y)))) ∧
  (fderivInProof τ y a ≤ τ y * L + ε ^ 2 * detIdentity a → Real.exp (-ψ y) ≤ ε ^ 2 * Real.exp (-f) →
    2 * ‖evalEqZero v (Real.exp (-ψ y) • a)‖ ≤ t⁻¹ * polynomialMvPolynomial_2 τ ψ y a 0 + (t⁻¹ * ε ^ 2 + ε) * (detIdentity a * Real.exp (-ψ y)) +
      ε * (detIdentity v * Real.exp (-f)))

def MeasurableSpaceTopologicalSpace_3 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : MvPolynomialSubmoduleSubgroupData Y n) (φ F : Y → ℝ)
  (τ A : Space n → ℝ) (v : Y → Space n), C.ValuationCondition → IsOpenContDiffOnCondition C.base → C.SubmoduleAnalyticOnNhdAnalyticAtIs φ → ContDiffOn ℝ ∞ τ C.base →
  ContinuousOn A C.base → (∀ y ∈ C.base, 0 < τ y ∧ 0 < A y) → C.ValuationSubringMvPolynomial v →
  Integrable (fun x => F x * Real.exp (-φ x)) C.μ → (∀ x ∈ C.mvPolynomialEqAdjoin, 0 ≤ F x ∧ ∀ a,
    0 ≤ τ (C.p x) * C.subMembership φ x a - fderivInProof τ (C.p x) a - ‖fderivInProof_3 τ (C.p x) a‖ ^ 2 / A (C.p x) ∧ ‖evalEqZero (v x) a‖ ^ 2 ≤
      F x * (τ (C.p x) * C.subMembership φ x a - fderivInProof τ (C.p x) a - ‖fderivInProof_3 τ (C.p x) a‖ ^ 2 / A (C.p x))) →
  ∀ a K, C.SmoothImpl a → C.IsCompactBaseCondition K a → ‖∫ x, evalEqZero (v x) (a x) ∂C.μ‖ ^ 2 ≤ (∫ x, F x * Real.exp (-φ x) ∂C.μ) *
    ∫ x, ‖C.natDegreeBound a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)) ∂C.μ

def MeasurableSpaceTopologicalSpace_2 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : MvPolynomialSubmoduleSubgroupData Y n) (w : Y → ℝ)
  (v : Y → Space n) (M : ℝ), C.ValuationCondition → ContinuousOn w C.mvPolynomialEqAdjoin → (∀ x ∈ C.mvPolynomialEqAdjoin, 0 < w x) → C.SmoothImpl v → 0 ≤ M →
  (∀ a K, C.SmoothImpl a → C.IsCompactBaseCondition K a → ‖∫ x, evalEqZero (v x) (a x) ∂C.μ‖ ^ 2 ≤ M * ∫ x, ‖C.natDegreeBound a x‖ ^ 2 * w x ∂C.μ) →
    ∃ u : Y → ℂ, ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2 / w x) ∂C.μ ≤ ENNReal.ofReal M ∧
      ∀ O σ, C.IsOpenDifferentiableOnCondition O σ → LocallyIntegrableOnFderivCondition O (u ∘ σ) (v ∘ σ)

def RegularImpl : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : MvPolynomialSubmoduleSubgroupData Y n) (u : Y → ℂ)
  (v : Y → Space n), C.ValuationCondition → C.ValuationSubringMvPolynomial v → (∀ O σ, C.IsOpenDifferentiableOnCondition O σ → LocallyIntegrableOnFderivCondition O (u ∘ σ) (v ∘ σ)) →
    ∃ u', C.SmoothMatrixMembershipCondition u' v ∧ u' =ᵐ[C.μ] u

def HomogeneousElimCondition : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : MvPolynomialSubmoduleSubgroupData Y n) (φ F : Y → ℝ)
  (s : Space n → ℝ) (v : Y → Space n), C.ValuationCondition → IsOpenContDiffOnCondition C.base → C.SubmoduleAnalyticOnNhdAnalyticAtIs φ → ContDiffOn ℝ ∞ s C.base →
  (∀ y ∈ C.base, s y ≤ 0) → C.ValuationSubringMvPolynomial v → Integrable (fun x => F x * Real.exp (-φ x)) C.μ →
  (∀ x ∈ C.mvPolynomialEqAdjoin, 0 ≤ F x ∧ ∀ a, 0 ≤ C.subMembership φ x a + fderivInProof s (C.p x) a ∧
    ‖evalEqZero (v x) a‖ ^ 2 ≤ F x * (C.subMembership φ x a + fderivInProof s (C.p x) a)) → ∃ u, C.SmoothMatrixMembershipCondition u v ∧
      ∫⁻ x, wt u (fun x => φ x - s (C.p x)) x ∂C.μ ≤ ENNReal.ofReal (8 * ∫ x, F x * Real.exp (-φ x) ∂C.μ)

def SpaceRootCondition : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : MvPolynomialSubmoduleSubgroupData Y (n + 1))
  (a : Space (n + 1)) (φ : Y → ℝ) (f : Y → ℂ), C.ValuationCondition → ContinuousOn φ C.mvPolynomialEqAdjoin → C.DifferentiableOnSupIdentityCondition a f →
  ∃ (N : Set (Space (n + 1))) (g : Y → ℂ), IsOpen N ∧ N ⊆ C.base ∧ (∀ z ∈ C.base, normLeN a z = 0 → z ∈ N) ∧
    (C.restrictImpl N).OpensDifferentiableAtToMulData g ∧ (∀ x ∈ C.mvPolynomialEqAdjoin, normLeN a (C.p x) = 0 → g x = f x) ∧ ∀ z ∈ N,
      ∑' x : C.p ⁻¹' {z}, wt g φ x ≤ 3 * ∑' x : C.p ⁻¹' {supIdentity a (Fin.tail z)}, wt f φ x

def InitCondition : Prop := ∃ c : ℝ, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : MvPolynomialSubmoduleSubgroupData Y (n + 1))
  (a : Space (n + 1)) (g : Y → ℂ) (ε : ℝ), C.ValuationCondition → 0 < ε → (C.restrictImpl (C.base ∩ {z | ‖normLeN a z‖ < ε})).OpensDifferentiableAtToMulData g →
  ∃ (G : Y → ℂ) (v : Y → Space (n + 1)), C.ValuationSubringMvPolynomial v ∧ (∀ u, C.SmoothMatrixMembershipCondition u v → C.OpensDifferentiableAtToMulData fun x => G x - normLeN a (C.p x) * u x) ∧
    ∀ x ∈ C.mvPolynomialEqAdjoin, ‖G x‖ ≤ ‖g x‖ ∧ (normLeN a (C.p x) = 0 → G x = g x) ∧ (ε ≤ ‖normLeN a (C.p x)‖ → G x = 0 ∧ v x = 0) ∧
      ∀ w, ‖evalEqZero (v x) w‖ ^ 2 ≤
        c / ε ^ 2 * ‖g x‖ ^ 2 * fderivInProof (fun z => Real.log (ε ^ 2 + ‖normLeN a z‖ ^ 2)) (C.p x) w

def MeasurableSpaceTopologicalSpace_6 : Prop := ∃ c : ℝ≥0, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y]
  (C : MvPolynomialSubmoduleSubgroupData Y (n + 1)) (a : Space (n + 1)) (φ : Y → ℝ) (g : Y → ℂ) (ε : ℝ) (M : ℝ≥0), C.ValuationCondition → IsOpenContDiffOnCondition C.base →
  C.SubmoduleAnalyticOnNhdAnalyticAtIs φ → 0 < ε → ε ≤ 1 → (C.restrictImpl (C.base ∩ {z | ‖normLeN a z‖ < ε})).OpensDifferentiableAtToMulData g →
  ∫⁻ x in C.p ⁻¹' (C.base ∩ {z | ‖normLeN a z‖ < ε}), wt g (φ + C.α) x ∂C.μ ≤ ENNReal.ofReal (ε ^ 2) * M →
    ∃ F, C.OpensDifferentiableAtToMulData F ∧ (∀ x ∈ C.mvPolynomialEqAdjoin, normLeN a (C.p x) = 0 → F x = g x) ∧
      ∫⁻ x, wt F (φ + 2 • C.α) x ∂C.μ ≤ c * ENNReal.ofReal (1 + detIdentity a) * M

def MeasurableSpaceTopologicalSpace_7 : Prop := ∃ c : ℝ≥0, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y]
  (C : MvPolynomialSubmoduleSubgroupData Y (n + 1)) (a : Space (n + 1)) (B : Set (Space (n + 1))) (φ : Y → ℝ) (f : Y → ℂ) (M : ℝ≥0), C.ValuationCondition →
  IsOpenContDiffOnCondition B → IsCompact (closure B) → closure B ⊆ C.base → C.SubmoduleAnalyticOnNhdAnalyticAtIs φ → C.DifferentiableOnSupIdentityCondition a f →
  C.supIdentity_6 a (wt f (φ + C.α)) ≤ M → ∃ F, (C.restrictImpl B).OpensDifferentiableAtToMulData F ∧ (∀ x, C.p x ∈ B → normLeN a (C.p x) = 0 → F x = f x) ∧
    ∫⁻ x in C.p ⁻¹' B, wt F (φ + 2 • C.α) x ∂C.μ ≤ c * ENNReal.ofReal (1 + detIdentity a) * M

def MeasurableSpaceTopologicalSpace : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : MvPolynomialSubmoduleSubgroupData Y n) (F : ℕ → Y → ℂ),
  C.ValuationCondition → (∀ x ∈ C.mvPolynomialEqAdjoin, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (F k ∘ C.sec x) (ball (C.p x) s) ∧
    ∀ z ∈ ball (C.p x) s, ‖F k (C.sec x z)‖ ≤ b) →
  ∃ (G : Y → ℂ) (ν : ℕ → ℕ), StrictMono ν ∧ C.OpensDifferentiableAtToMulData G ∧ ∀ x ∈ C.mvPolynomialEqAdjoin, Tendsto (fun k => F (ν k) x) atTop (𝓝 (G x))

def ContinuousDifferentiableAtCondition : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : MvPolynomialSubmoduleSubgroupData Y n)
  (B : ℕ → Set (Space n)) (φ : ℕ → Y → ℝ) (F : ℕ → Y → ℂ) (M : ℝ≥0∞), C.ValuationCondition → Monotone B → (∀ k, IsOpen (B k)) →
  ⋃ k, B k = C.base → (∀ k, ContinuousOn (φ k) C.mvPolynomialEqAdjoin) → Antitone φ → M < ⊤ →
  (∀ k, (C.restrictImpl (B k)).OpensDifferentiableAtToMulData (F k) ∧ ∫⁻ x in C.p ⁻¹' B k, wt (F k) (φ k) x ∂C.μ ≤ M) →
  ∃ (G : Y → ℂ) (ν : ℕ → ℕ), StrictMono ν ∧ C.OpensDifferentiableAtToMulData G ∧ (∀ x ∈ C.mvPolynomialEqAdjoin, Tendsto (fun k => F (ν k) x) atTop (𝓝 (G x))) ∧
    ∫⁻ x, ⨆ k, wt G (φ k) x ∂C.μ ≤ M

def MeasurableSpaceTopologicalSpace_4 : Prop := ∃ c : ℝ≥0, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y]
  (C : MvPolynomialSubmoduleSubgroupData Y (n + 1)) (a : Space (n + 1)) (Δ : MvPolynomial (Fin (n + 1)) ℂ) (φ : ℕ → Y → ℝ) (f : Y → ℂ) (M : ℝ≥0),
  C.ValuationCondition → C.base = {ξ | MvPolynomial.eval ξ Δ ≠ 0} → (∀ k, C.SubmoduleAnalyticOnNhdAnalyticAtIs (φ k)) → Antitone φ → C.DifferentiableOnSupIdentityCondition a f →
  (∀ k, C.supIdentity_6 a (wt f (φ k + C.α)) ≤ M) → ∃ F, C.OpensDifferentiableAtToMulData F ∧ (∀ x ∈ C.mvPolynomialEqAdjoin, normLeN a (C.p x) = 0 → F x = f x) ∧
    ∫⁻ x, ⨆ k, wt F (φ k + 2 • C.α) x ∂C.μ ≤ c * ENNReal.ofReal (1 + detIdentity a) * M

def SchemeSettingImpl : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) [MeasurableSpace U.Ω] [BorelSpace U.Ω],
  U.MvPolynomialEvalCondition → ∃ C : MvPolynomialSubmoduleSubgroupData U.Ω n, C.ValuationCondition ∧ (∀ x, C.p x = U.p x) ∧ C.base = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} ∧
    (∀ f : X → ℂ, U.OpensDifferentiableAtToMulData f ↔ C.OpensDifferentiableAtToMulData fun x => f x) ∧
    ∀ g : X → ℝ≥0∞, (Measurable fun x : U.Ω => g x) → U.eNNRealLeMetric g = ∫⁻ x, g x ∂C.μ

def TopologicalSpaceMeasurableSpace : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) [MeasurableSpace U.Ω]
  (C : MvPolynomialSubmoduleSubgroupData U.Ω (n + 1)) (a : Space (n + 1)), (∀ x, C.p x = U.p x) →
    (∀ f : X → ℂ, (U.slice a).OpensDifferentiableAtToMulData f → C.DifferentiableOnSupIdentityCondition a fun x => f x) ∧
    ∀ (g : U.Ω → ℝ≥0∞) (g' : X → ℝ≥0∞), (∀ x : U.Ω, g x ≤ g' x) → C.supIdentity_6 a g ≤ (U.slice a).eNNRealLeMetric g'

end Arithmetic.MilnorWood.L2Extension
