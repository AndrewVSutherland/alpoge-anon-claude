import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.CutOutInWeight

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace Arithmetic.MilnorWood.L2Extension
open Hyperbolic (Space detIdentity fderivInProof endInProof_2 fderivInProof_2 tendstoGtAtTop_3 ContDiffHasCompactSupportCondition IsOpenContDiffOnCondition)

structure MvPolynomialSubmoduleSubgroupData (Y : Type) [MeasurableSpace Y] (n : ℕ) where
  p : Y → Space n
  sec : Y → Space n → Y
  base : Set (Space n)
  μ : Measure Y

def wt {Y : Type} (f : Y → ℂ) (φ : Y → ℝ) (x : Y) : ℝ≥0∞ := ENNReal.ofReal (‖f x‖ ^ 2 * Real.exp (-φ x))

namespace MvPolynomialSubmoduleSubgroupData
variable {Y : Type} [MeasurableSpace Y] {n : ℕ} (C : MvPolynomialSubmoduleSubgroupData Y n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def mvPolynomialEqAdjoin : Set Y := C.p ⁻¹' C.base

def restrictImpl (B : Set (Space n)) : MvPolynomialSubmoduleSubgroupData Y n := ⟨C.p, C.sec, B, C.μ.restrict (C.p ⁻¹' B)⟩

def SmoothImpl (f : Y → E) : Prop := ∀ x ∈ C.mvPolynomialEqAdjoin, ContDiffAt ℝ ∞ (f ∘ C.sec x) (C.p x)

def OpensDifferentiableAtToMulData (f : Y → ℂ) : Prop := ∀ x ∈ C.mvPolynomialEqAdjoin, DifferentiableAt ℂ (f ∘ C.sec x) (C.p x)

def subMembership (φ : Y → ℝ) (x : Y) (v : Space n) : ℝ := fderivInProof (φ ∘ C.sec x) (C.p x) v

def matrixMembership (u : Y → ℂ) (x : Y) : Space n := evalLeUniv (u ∘ C.sec x) (C.p x)

def natDegreeBound (a : Y → Space n) (x : Y) : ℂ := arithmeticInProof_130 (a ∘ C.sec x) (C.p x)

def SubmoduleAnalyticOnNhdAnalyticAtIs (φ : Y → ℝ) : Prop := C.SmoothImpl φ ∧ ∀ x ∈ C.mvPolynomialEqAdjoin, ∀ v, 0 ≤ C.subMembership φ x v

def ValuationSubringMvPolynomial (v : Y → Space n) : Prop := ∀ x ∈ C.mvPolynomialEqAdjoin, ∃ g : Space n → ℂ,
  ∀ᶠ ξ in 𝓝 (C.p x), ContDiffAt ℝ ∞ g ξ ∧ evalLeUniv g ξ = v (C.sec x ξ)

def SmoothMatrixMembershipCondition (u : Y → ℂ) (v : Y → Space n) : Prop := C.SmoothImpl u ∧ ∀ x ∈ C.mvPolynomialEqAdjoin, C.matrixMembership u x = v x

def IsCompactBaseCondition (K : Set (Space n)) (f : Y → E) : Prop := IsCompact K ∧ K ⊆ C.base ∧ ∀ x ∈ C.mvPolynomialEqAdjoin, C.p x ∉ K → f x = 0

def lift (O : Set (Space n)) (σ : Space n → Y) (θ : Space n → E) : Y → E := (σ '' O).indicator (θ ∘ C.p)

def α (x : Y) : ℝ := Real.log (1 + detIdentity (C.p x))

def supIdentity_6 (C : MvPolynomialSubmoduleSubgroupData Y (n + 1)) (a : Space (n + 1)) (g : Y → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ η, ∑' x : C.p ⁻¹' {supIdentity a η}, g x

variable [TopologicalSpace Y]

def IsOpenDifferentiableOnCondition (O : Set (Space n)) (σ : Space n → Y) : Prop :=
  IsOpen O ∧ O ⊆ C.base ∧ ContinuousOn σ O ∧ ∀ ξ ∈ O, C.p (σ ξ) = ξ

def LowOrbitRangeActionData (O : Set (Space n)) {d : ℕ} (σ : Fin d → Space n → Y) : Prop :=
  (∀ i, C.IsOpenDifferentiableOnCondition O (σ i)) ∧ ∀ ξ ∈ O, BijOn (fun i => σ i ξ) univ (C.p ⁻¹' {ξ})

structure ValuationCondition : Prop where
  t2 : T2Space Y
  second : SecondCountableTopology Y
  borel : BorelSpace Y
  isOpen : IsOpen C.base
  cont : Continuous C.p
  sec : ∀ x ∈ C.mvPolynomialEqAdjoin, (∃ O, C.IsOpenDifferentiableOnCondition O (C.sec x) ∧ C.p x ∈ O) ∧ ∀ᶠ y in 𝓝 x, C.sec x (C.p y) = y
  split : ∀ O, IsOpen O → Convex ℝ O → O ⊆ C.base → ∃ (d : ℕ) (σ : Fin d → Space n → Y), C.LowOrbitRangeActionData O σ
  mass : ∀ g : Y → ℝ≥0∞, Measurable g → ∫⁻ x, g x ∂C.μ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x

def ClosedImpl (v : Y → Space n) : Prop := ∀ O σ, C.IsOpenDifferentiableOnCondition O σ → FderivCondition_2 O (v ∘ σ) 0

def SecCondition (a : Y → Space n) (b : Y → ℂ) : Prop := ∀ O σ, C.IsOpenDifferentiableOnCondition O σ → ArithmeticCondition_164 O (a ∘ σ) (b ∘ σ)

def DifferentiableOnSupIdentityCondition (C : MvPolynomialSubmoduleSubgroupData Y (n + 1)) (a : Space (n + 1)) (f : Y → ℂ) : Prop :=
  ∀ O σ, C.IsOpenDifferentiableOnCondition O σ → DifferentiableOn ℂ (fun η => f (σ (supIdentity a η))) (supIdentity a ⁻¹' O)

structure RestrictIsOpenBaseSecData : Prop where
  restrict : ∀ B, IsOpen B → B ⊆ C.base → (C.restrictImpl B).ValuationCondition
  hSecEqX : ∀ x ∈ C.mvPolynomialEqAdjoin, C.sec x (C.p x) = x
  hSecIdentity : ∀ x ∈ C.mvPolynomialEqAdjoin, ∀ᶠ ξ in 𝓝 (C.p x), C.sec x ξ ∈ C.mvPolynomialEqAdjoin ∧ C.p (C.sec x ξ) = ξ ∧ C.sec (C.sec x ξ) =ᶠ[𝓝 ξ] C.sec x
  fderivIdentity_2 : ∀ O σ, C.IsOpenDifferentiableOnCondition O σ → IsOpen (σ '' O) ∧ ∀ ξ ∈ O, C.sec (σ ξ) =ᶠ[𝓝 ξ] σ
  unique : ∀ O σ σ', C.IsOpenDifferentiableOnCondition O σ → C.IsOpenDifferentiableOnCondition O σ' → IsPreconnected O → (∃ ξ ∈ O, σ ξ = σ' ξ) → EqOn σ σ' O
  proper : ∀ K, IsCompact K → K ⊆ C.base → IsCompact (C.p ⁻¹' K)
  smooth : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Y → E), C.SmoothImpl f →
    ContinuousOn f C.mvPolynomialEqAdjoin ∧ ∀ O σ, C.IsOpenDifferentiableOnCondition O σ → ContDiffOn ℝ ∞ (f ∘ σ) O
  pull : ∀ (E : Type) (f : Space n → E), ∀ x ∈ C.mvPolynomialEqAdjoin, (fun y => f (C.p y)) ∘ C.sec x =ᶠ[𝓝 (C.p x)] f
  differentiableAtGtTop : ∀ f, C.OpensDifferentiableAtToMulData f → C.SmoothImpl f ∧ (∀ x ∈ C.mvPolynomialEqAdjoin, AnalyticAt ℂ (f ∘ C.sec x) (C.p x)) ∧
    ∀ O σ, C.IsOpenDifferentiableOnCondition O σ → DifferentiableOn ℂ (f ∘ σ) O
  lift : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (O : Set (Space n)) (σ : Space n → Y) (θ : Space n → E),
    C.IsOpenDifferentiableOnCondition O σ → ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ O →
      C.SmoothImpl (C.lift O σ θ) ∧ C.IsCompactBaseCondition (tsupport θ) (C.lift O σ θ) ∧ ∀ x ∈ C.mvPolynomialEqAdjoin,
        (x ∈ σ '' O → C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] θ) ∧ (x ∉ σ '' O → C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] 0)

structure FiniteIsCompactBaseSecData : Prop where
  hXMembership : ∀ᵐ x ∂C.μ, x ∈ C.mvPolynomialEqAdjoin
  finite : ∀ K, IsCompact K → K ⊆ C.base → C.μ (C.p ⁻¹' K) < ⊤
  fibre : ∀ g : Y → ℝ≥0∞, ContinuousOn g C.mvPolynomialEqAdjoin → ∫⁻ x, g x ∂C.μ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x
  split : ∀ O d (σ : Fin d → Space n → Y), IsOpen O → C.LowOrbitRangeActionData O σ →
    C.μ.restrict (C.p ⁻¹' O) = ∑ i, C.μ.restrict (σ i '' O)
  integralIdentity_13 : ∀ O σ, C.IsOpenDifferentiableOnCondition O σ → (∀ P : Y → Prop, (∀ᵐ x ∂C.μ.restrict (σ '' O), P x) ↔
    ∀ᵐ ξ ∂volume.restrict O, P (σ ξ)) ∧ ∀ g : Y → ℝ≥0∞, ∫⁻ x in σ '' O, g x ∂C.μ = ∫⁻ ξ in O, g (σ ξ)
  fderivIdentity_2 : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (O : Set (Space n)) (σ : Space n → Y) (g : Y → E),
    C.IsOpenDifferentiableOnCondition O σ → ∫ x in σ '' O, g x ∂C.μ = ∫ ξ in O, g (σ ξ) ∧
      ∀ q, MemLp g q (C.μ.restrict (σ '' O)) ↔ MemLp (g ∘ σ) q (volume.restrict O)
  cont : ∀ (E : Type) [NormedAddCommGroup E] (g : Y → E), ContinuousOn g C.mvPolynomialEqAdjoin → AEStronglyMeasurable g C.μ ∧
    (∀ K q, C.IsCompactBaseCondition K g → MemLp g q C.μ) ∧ ∀ W, IsOpen W → IsCompact (closure W) → closure W ⊆ C.base →
      (∃ b, ∀ x ∈ C.p ⁻¹' W, ‖g x‖ ≤ b) ∧ ∀ q, MemLp g q (C.restrictImpl W).μ

structure SubgroupCoreConditionCondition : Prop where
  exact : ∀ v, C.ValuationSubringMvPolynomial v → C.SmoothImpl v ∧ C.ClosedImpl v
  matrixMembership : ∀ u, C.SmoothImpl u → C.ValuationSubringMvPolynomial (C.matrixMembership u) ∧ ∀ K, C.IsCompactBaseCondition K u → C.IsCompactBaseCondition K (C.matrixMembership u)
  natDegreeBound : ∀ a, C.SmoothImpl a → C.SmoothImpl (C.natDegreeBound a) ∧ C.SecCondition a (C.natDegreeBound a) ∧ ∀ K, C.IsCompactBaseCondition K a → C.IsCompactBaseCondition K (C.natDegreeBound a)
  linear : ∀ (a a' : Y → Space n) (c : ℂ), C.SmoothImpl a → C.SmoothImpl a' → C.SmoothImpl (a + a') ∧ C.SmoothImpl (c • a) ∧
    ∀ x ∈ C.mvPolynomialEqAdjoin, C.natDegreeBound (a + a') x = C.natDegreeBound a x + C.natDegreeBound a' x ∧ C.natDegreeBound (c • a) x = c * C.natDegreeBound a x
  subMembership : ∀ (φ : Y → ℝ) (κ : Space n → ℝ), C.SmoothImpl φ → ContDiffOn ℝ ∞ κ C.base → C.SmoothImpl (fun x => φ x + κ (C.p x)) ∧
    ∀ x ∈ C.mvPolynomialEqAdjoin, ∀ v, C.subMembership (fun x => φ x + κ (C.p x)) x v = C.subMembership φ x v + fderivInProof κ (C.p x) v

end MvPolynomialSubmoduleSubgroupData

def ForAllDataInProof (P : ∀ {Y : Type} [MeasurableSpace Y] {n : ℕ}, MvPolynomialSubmoduleSubgroupData Y n → [TopologicalSpace Y] → Prop) : Prop :=
  ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : MvPolynomialSubmoduleSubgroupData Y n), C.ValuationCondition → P C

def ForAllDataCondition : Prop := ForAllDataInProof MvPolynomialSubmoduleSubgroupData.RestrictIsOpenBaseSecData

def ForAllDataCondition_7 : Prop := ForAllDataInProof MvPolynomialSubmoduleSubgroupData.FiniteIsCompactBaseSecData

def SpaceContinuousOnCondition : Prop := ForAllDataInProof MvPolynomialSubmoduleSubgroupData.SubgroupCoreConditionCondition

end Arithmetic.MilnorWood.L2Extension
