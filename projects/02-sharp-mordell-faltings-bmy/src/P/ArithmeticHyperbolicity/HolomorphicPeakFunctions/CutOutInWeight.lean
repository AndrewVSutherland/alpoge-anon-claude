import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.Positivity

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace Arithmetic.MilnorWood.L2Extension
open Hyperbolic (Space detIdentity fderivInProof endInProof_2 fderivInProof_2 tendstoGtAtTop_3 ContDiffHasCompactSupportCondition IsOpenContDiffOnCondition)

variable {n : ℕ}

def evalEqZero (v a : Space n) : ℂ := ∑ j, v j * conj (a j)

def fderivInProof_3 (f : Space n → ℝ) (y v : Space n) : ℂ := endInProof_2 (fun z => (f z : ℂ)) y v

def evalLeUniv (g : Space n → ℂ) (y : Space n) : Space n := fun j => fderivInProof_2 g y (tendstoGtAtTop_3 j)

def arithmeticInProof_130 (a : Space n → Space n) (y : Space n) : ℂ := ∑ j, endInProof_2 (fun z => a z j) y (tendstoGtAtTop_3 j)

def GenColCondition (O : Set (Space n)) (τ : Space n → ℝ) : Prop :=
  ContDiff ℝ ∞ τ ∧ HasCompactSupport τ ∧ tsupport τ ⊆ O ∧ ∀ y, 0 ≤ τ y

def FderivCondition_2 (O : Set (Space n)) (α : Space n → Space n) (γ : Fin n → Fin n → Space n → ℂ) : Prop :=
  ∀ θ, ContDiffHasCompactSupportCondition O θ → ∀ j k,
    ∫ y in O, γ j k y * θ y = -∫ y in O, (α y k * fderivInProof_2 θ y (tendstoGtAtTop_3 j) - α y j * fderivInProof_2 θ y (tendstoGtAtTop_3 k))

def ArithmeticCondition_164 (O : Set (Space n)) (a : Space n → Space n) (b : Space n → ℂ) : Prop :=
  ∀ θ, ContDiffHasCompactSupportCondition O θ → ∫ y in O, b y * θ y = -∫ y in O, ∑ j, a y j * endInProof_2 θ y (tendstoGtAtTop_3 j)

def LocallyIntegrableOnFderivCondition (O : Set (Space n)) (u : Space n → ℂ) (v : Space n → Space n) : Prop :=
  LocallyIntegrableOn u O ∧ ∀ θ, ContDiffHasCompactSupportCondition O θ → ∀ j, ∫ y in O, u y * fderivInProof_2 θ y (tendstoGtAtTop_3 j) = -∫ y in O, v y j * θ y

def polynomialMvPolynomial_2 (τ φ : Space n → ℝ) (y a : Space n) (b : ℂ) : ℝ :=
  (τ y * fderivInProof φ y a - fderivInProof τ y a) * Real.exp (-φ y) - τ y * ‖b‖ ^ 2 * Real.exp (φ y) - 2 * (b * conj (fderivInProof_3 τ y a)).re

def normLeN (a z : Space (n + 1)) : ℂ := z 0 - (a 0 + ∑ i : Fin n, a i.succ * z i.succ)

def supIdentity (a : Space (n + 1)) (η : Space n) : Space (n + 1) := Fin.cons (a 0 + ∑ i : Fin n, a i.succ * η i) η

structure CoordsSpaceFderivMemLpData : Prop where
  coords : ∀ (n : ℕ) (g : Space n → ℂ) (y v : Space n),
    endInProof_2 g y v = ∑ j, v j * endInProof_2 g y (tendstoGtAtTop_3 j) ∧ fderivInProof_2 g y v = evalEqZero (evalLeUniv g y) v
  star : ∀ (n : ℕ) (g : Space n → ℂ) (y v : Space n),
    endInProof_2 (fun z => conj (g z)) y v = conj (fderivInProof_2 g y v) ∧ fderivInProof_2 (fun z => conj (g z)) y v = conj (endInProof_2 g y v)
  ring : ∀ (n : ℕ) (f g : Space n → ℂ) (y v : Space n), DifferentiableAt ℝ f y → DifferentiableAt ℝ g y →
    endInProof_2 (fun z => f z + g z) y v = endInProof_2 f y v + endInProof_2 g y v ∧ fderivInProof_2 (fun z => f z + g z) y v = fderivInProof_2 f y v + fderivInProof_2 g y v ∧
    endInProof_2 (fun z => f z - g z) y v = endInProof_2 f y v - endInProof_2 g y v ∧ fderivInProof_2 (fun z => f z - g z) y v = fderivInProof_2 f y v - fderivInProof_2 g y v ∧
    endInProof_2 (fun z => f z * g z) y v = f y * endInProof_2 g y v + endInProof_2 f y v * g y ∧
    fderivInProof_2 (fun z => f z * g z) y v = f y * fderivInProof_2 g y v + fderivInProof_2 f y v * g y
  differentiableAtGtTop : ∀ (n : ℕ) (g : Space n → ℂ) (y : Space n), DifferentiableAt ℝ g y → (DifferentiableAt ℂ g y ↔ evalLeUniv g y = 0)
  chain : ∀ (n : ℕ) (h : ℂ → ℂ) (l : Space n → ℂ) (y v : Space n), DifferentiableAt ℝ h (l y) →
    DifferentiableAt ℂ l y → fderivInProof_2 (fun z => h (l z)) y v = fderivInProof_2 h (l y) 1 * conj (fderiv ℂ l y v)
  real : ∀ (n : ℕ) (χ : ℝ → ℝ) (f : Space n → ℝ) (y v : Space n), DifferentiableAt ℝ f y →
    DifferentiableAt ℝ χ (f y) → fderivInProof_3 (fun z => χ (f z)) y v = (deriv χ (f y) : ℝ) * fderivInProof_3 f y v
  bound : ∀ (n : ℕ) (f : Space n → ℝ) (y v a : Space n), ‖fderivInProof_3 f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ ∧
    ‖evalEqZero v a‖ ^ 2 ≤ detIdentity v * detIdentity a ∧ ‖v‖ ^ 2 ≤ detIdentity v ∧ detIdentity v ≤ n * ‖v‖ ^ 2
  smooth : ∀ (n : ℕ) (g : Space n → ℂ) (y v : Space n), ContDiffAt ℝ ∞ g y →
    ContDiffAt ℝ ∞ (fun z => endInProof_2 g z v) y ∧ ContDiffAt ℝ ∞ (fun z => fderivInProof_2 g z v) y

structure SpaceContDiffAtFderivMemLpData : Prop where
  spaceContDiffAt : ∀ (n : ℕ) (f g : Space n → ℝ) (c : ℝ) (y v : Space n), ContDiffAt ℝ 2 f y → ContDiffAt ℝ 2 g y →
    fderivInProof (fun z => f z + g z) y v = fderivInProof f y v + fderivInProof g y v ∧ fderivInProof (fun z => f z - g z) y v = fderivInProof f y v - fderivInProof g y v ∧
    fderivInProof (fun z => c * f z) y v = c * fderivInProof f y v ∧ fderivInProof (fun _ => c) y v = 0 ∧
    fderivInProof (fun z => f z * g z) y v = f y * fderivInProof g y v + fderivInProof f y v * g y + 2 * (fderivInProof_3 f y v * conj (fderivInProof_3 g y v)).re
  spaceInProof_2 : ∀ (n : ℕ) (f g : Space n → ℝ) (y v : Space n),
    |fderivInProof f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 ∧ (f =ᶠ[𝓝 y] g → fderivInProof f y v = fderivInProof g y v)
  symm : ∀ (n : ℕ) (g : Space n → ℂ) (y u v : Space n), ContDiffAt ℝ 2 g y →
    fderivInProof_2 (fun z => fderivInProof_2 g z u) y v = fderivInProof_2 (fun z => fderivInProof_2 g z v) y u
  parts : ∀ (n : ℕ) (O : Set (Space n)) (g θ : Space n → ℂ) (v : Space n), IsOpen O → ContDiffOn ℝ ∞ g O → ContDiffHasCompactSupportCondition O θ →
    ContDiffHasCompactSupportCondition O (fun z => g z * θ z) ∧ ContDiffHasCompactSupportCondition O (fun z => conj (θ z)) ∧ ContDiffHasCompactSupportCondition O (fun z => endInProof_2 θ z v) ∧
    ContDiffHasCompactSupportCondition O (fun z => fderivInProof_2 θ z v) ∧ ∫ y in O, g y * endInProof_2 θ y v = -∫ y in O, endInProof_2 g y v * θ y ∧
    ∫ y in O, g y * fderivInProof_2 θ y v = -∫ y in O, fderivInProof_2 g y v * θ y
  sumIdentity_221 : ∀ (n k : ℕ) (t : Fin k → Space n → ℝ) (φ : Space n → ℝ) (y a : Space n) (b : ℂ),
    (∀ i, ContDiffAt ℝ 2 (t i) y) → polynomialMvPolynomial_2 (∑ i, t i) φ y a b = ∑ i, polynomialMvPolynomial_2 (t i) φ y a b
  spaceInProof_5 : ∀ (n : ℕ) (τ τ' φ φ' : Space n → ℝ) (y a : Space n) (b : ℂ),
    (τ =ᶠ[𝓝 y] τ' → φ =ᶠ[𝓝 y] φ' → polynomialMvPolynomial_2 τ φ y a b = polynomialMvPolynomial_2 τ' φ' y a b) ∧ (y ∉ tsupport τ → polynomialMvPolynomial_2 τ φ y a b = 0)

def SpaceContDiffCondition_5 : Prop := ∀ (n : ℕ) (φ τ : Space n → ℝ) (α : Space n → Space n) (b : Space n → ℂ)
  (γ : Fin n → Fin n → Space n → ℂ) (R : ℝ), ContDiff ℝ ∞ φ → ContDiff ℝ ∞ τ → (∀ y, 0 ≤ τ y) → MemLp α 2 → MemLp b 2 →
  (∀ j k, MemLp (γ j k) 2) → (∀ y, R < ‖y‖ → α y = 0 ∧ b y = 0 ∧ ∀ j k, γ j k y = 0) →
  (∀ y, τ y ≠ 0 → ∀ j k, γ j k y = 0) → FderivCondition_2 univ α γ → ArithmeticCondition_164 univ (fun y => Real.exp (-φ y) • α y) b →
    Integrable (fun y => polynomialMvPolynomial_2 τ φ y (α y) (b y)) ∧ ∫ y, polynomialMvPolynomial_2 τ φ y (α y) (b y) ≤ 0

def SpaceIsOpenCondition_10 : Prop := ∀ (n : ℕ) (O : Set (Space n)) (φ τ : Space n → ℝ) (α : Space n → Space n) (b : Space n → ℂ),
  IsOpen O → ContDiffOn ℝ ∞ φ O → GenColCondition O τ → MemLp α 2 (volume.restrict O) → MemLp b 2 (volume.restrict O) →
  FderivCondition_2 O α 0 → ArithmeticCondition_164 O (fun y => Real.exp (-φ y) • α y) b →
    IntegrableOn (fun y => polynomialMvPolynomial_2 τ φ y (α y) (b y)) O ∧ ∫ y in O, polynomialMvPolynomial_2 τ φ y (α y) (b y) ≤ 0

def FrameGenusCondition_2 : Prop := ∀ (n : ℕ) (B : Set (Space n)) (τ : Space n → ℝ), IsOpen B → GenColCondition B τ →
  ∃ (k : ℕ) (O : Fin k → Set (Space n)) (t : Fin k → Space n → ℝ),
    (∀ i, IsOpen (O i) ∧ Convex ℝ (O i) ∧ O i ⊆ B ∧ GenColCondition (O i) (t i)) ∧ τ = ∑ i, t i

def SpaceIsCompactCondition : Prop := ∀ (n : ℕ) (B Q : Set (Space n)), IsOpenContDiffOnCondition B → IsCompact Q → Q ⊆ B →
  ∃ (G : Set (Space n)) (κ : Space n → ℝ), IsOpen G ∧ Q ⊆ G ∧ IsCompact (closure G) ∧ closure G ⊆ B ∧
    ContDiffOn ℝ ∞ κ B ∧ (∀ y ∈ Q, κ y = 0) ∧ (∀ y ∈ B, 0 ≤ κ y ∧ ∀ v, 0 ≤ fderivInProof κ y v) ∧
    ∀ y ∈ B \ G, 1 ≤ κ y ∧ ∀ v, detIdentity v ≤ fderivInProof κ y v

def SpaceIsCompactCondition_3 : Prop := ∀ (n : ℕ) (B Q : Set (Space n)) (τ : Space n → ℝ), IsOpenContDiffOnCondition B → IsCompact Q → Q ⊆ B →
  ContDiffOn ℝ ∞ τ B → (∀ y ∈ B, 0 < τ y) → ∃ (G W : Set (Space n)) (τ' : Space n → ℝ), IsOpen G ∧ IsOpen W ∧ Q ⊆ G ∧
    G ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ B ∧ GenColCondition W τ' ∧ EqOn τ' τ G ∧ ∀ ε > (0 : ℝ), ∃ κ : Space n → ℝ,
      ContDiffOn ℝ ∞ κ B ∧ (∀ y ∈ Q, κ y = 0) ∧ (∀ y ∈ B, 0 ≤ κ y ∧ ∀ v, 0 ≤ fderivInProof κ y v) ∧
      ∀ y ∈ W \ G, Real.exp (-κ y) ≤ ε ∧ ∀ v, fderivInProof τ' y v ≤ τ' y * fderivInProof κ y v + ε * detIdentity v

def PivotHeightOneSpectrumInfiniteData : Prop := ∀ (n : ℕ) (s : Space n → ℝ) (y v : Space n) (L : ℝ), ContDiffAt ℝ 2 s y → s y ≤ 0 →
  Real.exp (s y) * (3 - s y - Real.exp (s y) + 4 * Real.exp (-s y)) ≤ 8 ∧ (0 ≤ L → 0 ≤ L + fderivInProof s y v →
    L + fderivInProof s y v ≤ (3 - s y - Real.exp (s y)) * L - fderivInProof (fun z => 3 - s z - Real.exp (s z)) y v -
      ‖fderivInProof_3 (fun z => 3 - s z - Real.exp (s z)) y v‖ ^ 2 / (4 * Real.exp (-s y)))

def SpaceAnalyticAtCondition_2 : Prop := ∀ (n : ℕ) (y : Space n) (δ : ℝ), 0 < δ →
  (∀ (ι : Type) [Fintype ι] (G : Space n → ι → ℂ), (∀ i, AnalyticAt ℂ (fun z => G z i) y) →
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + detIdentity (G z))) y ∧ ∀ v, 0 ≤ fderivInProof (fun z => Real.log (δ + detIdentity (G z))) y v) ∧
  ∀ l : Space n → ℂ, AnalyticAt ℂ l y → ContDiffAt ℝ ∞ (fun z => Real.log (δ + ‖l z‖ ^ 2)) y ∧ ∀ v,
    fderivInProof (fun z => Real.log (δ + ‖l z‖ ^ 2)) y v = δ * ‖fderiv ℂ l y v‖ ^ 2 / (δ + ‖l y‖ ^ 2) ^ 2

def CutOutInWeightImpl : Prop := ∃ c : ℝ, ∀ ε > (0 : ℝ), ∃ h : ℂ → ℂ, ContDiff ℝ ∞ h ∧
  ∀ z, ‖1 + z * h z‖ ≤ 1 ∧ ‖fderivInProof_2 h z 1‖ ≤ c / ε ^ 2 ∧ (ε / 2 ≤ ‖z‖ → 1 + z * h z = 0)

def MvPolynomialSpaceCondition_2 : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ), ∃ B : ℕ → Set (Space n), Monotone B ∧
  ⋃ k, B k = {ξ | MvPolynomial.eval ξ Δ ≠ 0} ∧
  ∀ k, IsOpenContDiffOnCondition (B k) ∧ IsCompact (closure (B k)) ∧ closure (B k) ⊆ {ξ | MvPolynomial.eval ξ Δ ≠ 0}

def IntegralIdentityLogCondition_2 : Prop := ∀ (n : ℕ) (a : Space (n + 1)),
  (∀ z, AnalyticAt ℂ (normLeN a) z ∧ ‖normLeN a z‖ ^ 2 ≤ (1 + detIdentity a) * (1 + detIdentity z) ∧ (normLeN a z = 0 ↔ supIdentity a (Fin.tail z) = z) ∧
    detIdentity z = ‖z 0‖ ^ 2 + detIdentity (Fin.tail z : Space n)) ∧ Differentiable ℂ (supIdentity a) ∧
  ∀ (G : Space n → ℝ≥0∞) (ε : ℝ),
    ∫⁻ z in {z | ‖normLeN a z‖ < ε}, G (Fin.tail z) ≤ ENNReal.ofReal (Real.pi * ε ^ 2) * ∫⁻ η, G η

def ENNRealOfRealCondition_2 : Prop := ∀ (w : ℂ) (q c t : ℝ) (m : ℕ), 0 ≤ q → 0 ≤ c → 0 < t →
  ⨆ k : ℕ, ENNReal.ofReal (‖w‖ ^ 2 * Real.exp (-(c * Real.log (((k : ℝ) + 1)⁻¹ + q) + m * Real.log t))) =
    ‖w‖ₑ ^ 2 * (ENNReal.ofReal q ^ (-c) * ENNReal.ofReal (t ^ m)⁻¹)

def MeasurableSpaceMeasureCondition_4 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] (μ : Measure Y) (ψ : Y → ℝ) (c : ℝ)
  (T : Set (Y → Space n)) (a : Y → Space n), AEStronglyMeasurable ψ μ → (∀ᵐ x ∂μ, |ψ x| ≤ c) → (∀ t ∈ T, MemLp t 2 μ) →
  MemLp a 2 μ → ∃ α : Y → Space n, MemLp α 2 μ ∧ (∀ t ∈ T, ∫ x, evalEqZero (α x) (t x) ∂μ = 0) ∧
    ∫ x, detIdentity (α x) * Real.exp (-ψ x) ∂μ ≤ ∫ x, detIdentity (a x) * Real.exp (ψ x) ∂μ ∧
    ∀ v : Y → Space n, MemLp v 2 μ → (∀ t ∈ T, ∫ x, evalEqZero (v x) (t x) ∂μ = 0) →
      ∫ x, evalEqZero (v x) (a x) ∂μ = ∫ x, evalEqZero (v x) (Real.exp (-ψ x) • α x) ∂μ

def AddSubgroupFinsuppCondition : Prop := ∀ (Y V : Type) [MeasurableSpace Y] [AddCommGroup V] [Module ℂ V] (μ : Measure Y)
  (D : V → Y → ℂ) (Λ : V →ₗ[ℂ] ℂ) (M : ℝ), 0 ≤ M → (∀ a, MemLp (D a) 2 μ) → (∀ a a', D (a + a') =ᵐ[μ] D a + D a') →
  (∀ (c : ℂ) (a : V), D (c • a) =ᵐ[μ] c • D a) → (∀ a, ‖Λ a‖ ^ 2 ≤ M * ∫ x, ‖D a x‖ ^ 2 ∂μ) →
    ∃ h : Y → ℂ, MemLp h 2 μ ∧ ∫ x, ‖h x‖ ^ 2 ∂μ ≤ M ∧ ∀ a, Λ a = ∫ x, h x * D a x ∂μ

def NormedAddCommGroupInnerProduct : Prop := ∀ P : ℕ → (ℕ → ℕ) → Prop,
  (∀ (i : ℕ) (ν : ℕ → ℕ), StrictMono ν → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P i (ν ∘ ρ)) →
  (∀ i (ν ν' ρ : ℕ → ℕ), P i ν → Tendsto ρ atTop atTop → ν' =ᶠ[atTop] ν ∘ ρ → P i ν') → ∃ ν, StrictMono ν ∧ ∀ i, P i ν

end Arithmetic.MilnorWood.L2Extension
