import Mathlib

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic

def detIdentity {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

section SubgroupCoreConditionCondition
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def fderivInProof (f : E → ℝ) (y v : E) : ℝ :=
  (fderiv ℝ (fderiv ℝ f) y v v + fderiv ℝ (fderiv ℝ f) y (I • v) (I • v)) / 4

def endInProof_2 (g : E → ℂ) (y v : E) : ℂ := (fderiv ℝ g y v - I * fderiv ℝ g y (I • v)) / 2

def fderivInProof_2 (g : E → ℂ) (y v : E) : ℂ := (fderiv ℝ g y v + I * fderiv ℝ g y (I • v)) / 2

def ExpCondition (Ω : Set E) (w : E → ℝ) : Prop :=
  UpperSemicontinuousOn w Ω ∧ ∀ y ∈ Ω, ∃ b, ∀ᶠ z in 𝓝 y, b ≤ w z

def ExpConditionClosedBallCondition (Ω : Set E) (w : E → ℝ) : Prop := ExpCondition Ω w ∧ ∀ y v : E,
  (∀ ζ ∈ closedBall (0 : ℂ) 1, y + ζ • v ∈ Ω) → w y ≤ Real.circleAverage (fun ζ => w (y + ζ • v)) 0 1

def ContDiffIsLocalMaxCondition (Ω : Set E) (w : E → ℝ) : Prop :=
  ∀ y ∈ Ω, ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y → ∀ v, 0 ≤ fderivInProof ψ y v

def IsOpenContDiffOnCondition (Ω : Set E) : Prop := IsOpen Ω ∧ ∃ ρ : E → ℝ, ContDiffOn ℝ ∞ ρ Ω ∧
  (∀ y ∈ Ω, ∀ v, 0 ≤ fderivInProof ρ y v) ∧ ∀ a, IsCompact {y ∈ Ω | ρ y ≤ a}

end SubgroupCoreConditionCondition

abbrev Space (n : ℕ) : Type := Fin n → ℂ

variable {n : ℕ}

def tendstoGtAtTop_3 (j : Fin n) : Space n := Pi.single j 1

def fderivInProof_6 (f : Space n → ℝ) (y : Space n) : ℝ := ∑ j, fderivInProof f y (tendstoGtAtTop_3 j)

def MatrixDetCondition_11 (c : ℝ) (f : Space n → ℝ) (y : Space n) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) ℂ, 1 < c * ‖M.det‖ ^ 2 → (n : ℝ) ≤ ∑ j, fderivInProof f y (M j)

def SpaceContDiffCondition_2 (Ω : Set (Space n)) (c : ℝ) (w : Space n → ℝ) : Prop :=
  ∀ y ∈ Ω, ∀ ψ : Space n → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y → MatrixDetCondition_11 c ψ y

def ContDiffTsupportCondition (ρ : Space n → ℝ) : Prop := ContDiff ℝ ∞ ρ ∧ (∀ ζ, 0 ≤ ρ ζ) ∧ tsupport ρ ⊆ ball 0 1 ∧
  ∫ ζ, ρ ζ = 1 ∧ ∀ (c : ℂ) (ζ : Space n), ‖c‖ = 1 → ρ (c • ζ) = ρ ζ

def arithmeticHyperbolic (ρ : Space n → ℝ) (s : ℝ) (w : Space n → ℝ) (y : Space n) : ℝ := ∫ ζ, ρ ζ * w (y + s • ζ)

def eNNRealLeMetric (Ω : Set (Space n)) (f w : Space n → ℝ) : ENNReal := ∫⁻ y in Ω, ENNReal.ofReal (f y * Real.exp (-w y))

def ContDiffHasCompactSupportCondition (Ω : Set (Space n)) (θ : Space n → ℂ) : Prop :=
  ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ω

def SpaceContDiffAtCondition : Prop :=
  (∀ (n : ℕ) (f : Space n → ℝ) (y : Space n), ContDiffAt ℝ 2 f y → ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧
    ∀ v, fderivInProof f y v = (star v ⬝ᵥ H.mulVec v).re) ∧
  (∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : F → ℝ) (g : E → F) (y v : E), ContDiffAt ℝ 2 f (g y) → AnalyticAt ℂ g y →
      fderivInProof (f ∘ g) y v = fderivInProof f (g y) (fderiv ℂ g y v)) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (χ : ℝ → ℝ) (f : E → ℝ) (y v : E), ContDiffAt ℝ 2 f y →
    ContDiffAt ℝ 2 χ (f y) → fderivInProof (χ ∘ f) y v =
      deriv χ (f y) * fderivInProof f y v + deriv (deriv χ) (f y) * ‖endInProof_2 (fun z => (f z : ℂ)) y v‖ ^ 2) ∧
  ∀ (n : ℕ) (y v : Space n), fderivInProof detIdentity y v = detIdentity v ∧ endInProof_2 (fun z => (detIdentity z : ℂ)) y v = star y ⬝ᵥ v

def ClosedBallContDiffAtCondition : Prop :=
  (∀ u : ℂ → ℝ, (∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) → Real.circleAverage u 0 1 - u 0 =
    ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * fderivInProof u z 1) ∧
  ∀ g : ℂ → ℂ, (∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 g z) →
    ∫ z in ball (0 : ℂ) 1, fderivInProof_2 g z 1 = Real.pi * Real.circleAverage (fun z => g z * z) 0 1

def SpaceIsOpenCondition : Prop := ∀ (n : ℕ) (Ω : Set (Space n)), IsOpen Ω →
  (∀ h : Space n → ℂ, DifferentiableOn ℂ h Ω → AnalyticOnNhd ℂ h Ω ∧ ∀ y s, 0 < s → ball y s ⊆ Ω →
    ENNReal.ofReal (‖h y‖ ^ 2) * volume (ball y s) ≤ ∫⁻ z in ball y s, ENNReal.ofReal (‖h z‖ ^ 2)) ∧
  ∀ h : ℕ → Space n → ℂ, (∀ y ∈ Ω, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (h k) (ball y s) ∧
    ∀ z ∈ ball y s, ‖h k z‖ ≤ b) → ∃ (g : Space n → ℂ) (σ : ℕ → ℕ), StrictMono σ ∧ DifferentiableOn ℂ g Ω ∧
      TendstoLocallyUniformlyOn (fun k => h (σ k)) g atTop Ω

def SpaceIsOpenCondition_4 : Prop := ∀ (n : ℕ) (Ω : Set (Space n)) (w : Space n → ℝ), IsOpen Ω → ExpCondition Ω w →
  (ContDiffIsLocalMaxCondition Ω w ↔ ExpConditionClosedBallCondition Ω w)

def SpaceIsOpenCondition_3 : Prop := ∀ n : ℕ, (∃ ρ : Space n → ℝ, ContDiffTsupportCondition ρ) ∧ ∀ (Ω : Set (Space n)) (w ρ : Space n → ℝ),
  IsOpen Ω → ExpConditionClosedBallCondition Ω w → ContDiffTsupportCondition ρ → (∀ y ∈ Ω, Tendsto (fun s => arithmeticHyperbolic ρ s w y) (𝓝[>] 0) (𝓝 (w y))) ∧
    ∀ s > 0, ∀ y, closedBall y s ⊆ Ω → ContDiffAt ℝ ∞ (arithmeticHyperbolic ρ s w) y ∧ w y ≤ arithmeticHyperbolic ρ s w y ∧
      ∀ v, 0 ≤ fderivInProof (arithmeticHyperbolic ρ s w) y v

def EuclideanSpaceUpperSemicontinuous : Prop := ∀ (d : ℕ) (w : EuclideanSpace ℝ (Fin d) → ℝ) (b : ℝ),
  UpperSemicontinuousOn w (closedBall 0 1) → (∀ y ∈ closedBall 0 1, b ≤ w y) →
  (∀ y ∈ ball 0 1, ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y →
    0 ≤ ∑ j, fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) →
  w 0 ≤ ⨍ y in ball 0 1, w y

def SpaceIsOpenCondition_9 : Prop := ∀ (n : ℕ) (Ω : Set (Space n)) (w ρ : Space n → ℝ) (c : ℝ), IsOpen Ω → ExpCondition Ω w →
  SpaceContDiffCondition_2 Ω c w → ContDiffTsupportCondition ρ → ∀ s > 0, ∀ y, closedBall y s ⊆ Ω → MatrixDetCondition_11 c (arithmeticHyperbolic ρ s w) y

def SpaceContDiffAtCondition_2 : Prop := ∀ (n : ℕ) (f : Space n → ℝ) (y : Space n) (c : ℝ), 0 < c → ContDiffAt ℝ 2 f y →
  MatrixDetCondition_11 c f y → (∀ v, 0 ≤ fderivInProof f y v ∧ fderivInProof f y v ≤ fderivInProof_6 f y * detIdentity v) ∧
    ∀ Λ, fderivInProof_6 f y ≤ Λ → ∀ v, c / Λ ^ (n - 1) * detIdentity v ≤ fderivInProof f y v

def SpaceBallCondition : Prop := ∀ (n : ℕ) (y₀ : Space n) (r b : ℝ) (w ρ : Space n → ℝ), 0 < r → ExpConditionClosedBallCondition (ball y₀ r) w →
  (∀ y ∈ ball y₀ r, |w y| ≤ b) → ContDiffTsupportCondition ρ → ∃ Λ, volume {y ∈ ball y₀ (r / 2) | ∀ s ∈ Ioo 0 (r / 100),
    arithmeticHyperbolic ρ s w y ≤ w y + Λ * s ^ 2 ∧ ∀ z ∈ ball y (10 * s), fderivInProof_6 (arithmeticHyperbolic ρ s w) z ≤ Λ} ≠ 0

def NNRealSpaceCondition : Prop := ∀ n : ℕ, ∃ κ > 0, ∃ C : NNReal, ∀ k : Space n → ℝ, ExpConditionClosedBallCondition (ball 0 4) k →
  (∀ y ∈ ball 0 4, k y ≤ 0) → -κ ≤ k 0 → eNNRealLeMetric (ball 0 1) 1 k ≤ C

def SpaceContDiffCondition_3 : Prop := ∀ (n : ℕ) (φ : Space n → ℝ) (α : Fin n → Space n → ℂ), ContDiff ℝ ∞ φ →
  (∀ j, ContDiffHasCompactSupportCondition univ (α j)) → ∫ y, fderivInProof φ y (fun j => α j y) * Real.exp (-φ y) ≤
    ∫ y, (‖∑ j, (endInProof_2 (α j) y (tendstoGtAtTop_3 j) - endInProof_2 (fun z => (φ z : ℂ)) y (tendstoGtAtTop_3 j) * α j y)‖ ^ 2 +
      (∑ j, ∑ k, ‖fderivInProof_2 (α k) y (tendstoGtAtTop_3 j) - fderivInProof_2 (α j) y (tendstoGtAtTop_3 k)‖ ^ 2) / 2) * Real.exp (-φ y)

def SpaceContDiffCondition : Prop := ∀ (n : ℕ) (φ : Space n → ℝ) (α : Fin n → Space n → ℂ) (β : Space n → ℂ)
  (γ : Fin n → Fin n → Space n → ℂ) (R : ℝ), ContDiff ℝ ∞ φ → (∀ j, MemLp (α j) 2) → MemLp β 2 →
  (∀ j k, MemLp (γ j k) 2) → (∀ y, R < ‖y‖ → β y = 0 ∧ ∀ j, α j y = 0 ∧ ∀ k, γ j k y = 0) →
  (∀ θ, ContDiffHasCompactSupportCondition univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α j y * endInProof_2 θ y (tendstoGtAtTop_3 j) ∧ ∀ j k,
    ∫ y, γ j k y * θ y = -∫ y, (α k y * fderivInProof_2 θ y (tendstoGtAtTop_3 j) - α j y * fderivInProof_2 θ y (tendstoGtAtTop_3 k))) →
  ∫ y, fderivInProof φ y (fun j => α j y) * Real.exp (-φ y) ≤
    ∫ y, (‖β y - ∑ j, endInProof_2 (fun z => (φ z : ℂ)) y (tendstoGtAtTop_3 j) * α j y‖ ^ 2 + (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) *
      Real.exp (-φ y)

def SpaceIsOpenCondition_2 : Prop := ∀ (n : ℕ) (Ω : Set (Space n)) (u : Space n → ℂ), IsOpen Ω → LocallyIntegrableOn u Ω →
  (∀ θ, ContDiffHasCompactSupportCondition Ω θ → ∀ j, ∫ y in Ω, u y * fderivInProof_2 θ y (tendstoGtAtTop_3 j) = 0) →
    ∃ h, DifferentiableOn ℂ h Ω ∧ u =ᵐ[volume.restrict Ω] h

def ContDiffOnContinuousOnCondition (Ω : Set (Space n)) (g : Space n → ℂ) (F φ : Space n → ℝ) : Prop :=
  ContDiffOn ℝ ∞ g Ω ∧ ContDiffOn ℝ ∞ φ Ω ∧ ContinuousOn F Ω ∧
    ∀ y ∈ Ω, 0 ≤ F y ∧ ∀ v, 0 ≤ fderivInProof φ y v ∧ ‖fderivInProof_2 g y v‖ ^ 2 ≤ F y * fderivInProof φ y v

def SpaceIsOpenCondition_8 : Prop := ∀ (n : ℕ) (Ω : Set (Space n)) (g : Space n → ℂ) (F φ₀ φ ψ : Space n → ℝ), IsOpen Ω →
  ContDiffOnContinuousOnCondition Ω g F φ₀ → ContDiffOn ℝ ∞ φ Ω → ContDiffOn ℝ ∞ ψ Ω →
  (∀ y ∈ Ω, ∀ v, fderivInProof φ₀ y v + 2 * detIdentity (fun j => endInProof_2 (fun z => (ψ z : ℂ)) y (tendstoGtAtTop_3 j)) * detIdentity v ≤ fderivInProof φ y v) →
  (∃ (η : ℕ → Space n → ℝ) (b : ℝ), (∀ k, ContDiffHasCompactSupportCondition Ω fun z => (η k z : ℂ)) ∧ (∀ k z, η k z ∈ Icc (0 : ℝ) 1) ∧
    ∀ y ∈ Ω, (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (ψ y)) ∧ ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1) →
  eNNRealLeMetric Ω (fun y => ‖g y‖ ^ 2) (φ - 2 • ψ) < ⊤ → eNNRealLeMetric Ω (fun y => detIdentity fun j => fderivInProof_2 g y (tendstoGtAtTop_3 j)) (φ - ψ) < ⊤ →
  ∃ h, DifferentiableOn ℂ h Ω ∧ eNNRealLeMetric Ω (fun y => ‖g y - h y‖ ^ 2) (φ - 2 • ψ) ≤ 2 * eNNRealLeMetric Ω F (φ - 2 • ψ)

def SpaceIsCompactCondition_2 : Prop := ∀ (n : ℕ) (Ω Q : Set (Space n)) (g : Space n → ℂ) (F φ : Space n → ℝ),
  IsOpenContDiffOnCondition Ω → IsCompact Q → Q ⊆ Ω → ContDiffOnContinuousOnCondition Ω g F φ →
    ∃ h, DifferentiableOn ℂ h (interior Q) ∧ eNNRealLeMetric (interior Q) (fun y => ‖g y - h y‖ ^ 2) φ ≤ 2 * eNNRealLeMetric Ω F φ

def SpaceDifferentiableOnCondition_2 : Prop := ∀ (n : ℕ) (Ω : Set (Space n)) (g : Space n → ℂ) (F φ w : Space n → ℝ),
  IsOpenContDiffOnCondition Ω → ExpConditionClosedBallCondition Ω w → ContDiffOnContinuousOnCondition Ω g F φ →
    ∃ h, DifferentiableOn ℂ h Ω ∧ eNNRealLeMetric Ω (fun y => ‖g y - h y‖ ^ 2) (w + φ) ≤ 2 * eNNRealLeMetric Ω F (w + φ)

def SpaceContDiffOnCondition_3 : Prop := ∀ n : ℕ, ∃ C, ∀ (v : Space n → ℝ) (Λ : ℝ), ContDiffOn ℝ ∞ v (ball 0 3) →
  (∀ y ∈ ball 0 3, ∀ u, |fderivInProof v y u| ≤ Λ * detIdentity u) → ∃ P : Space n → ℂ, ContDiffOn ℝ ∞ P (ball 0 1) ∧
    ∀ y ∈ ball (0 : Space n) 1, |(P y).re - v y| ≤ C * Λ * ‖y‖ ^ 2 ∧ ∀ u, ‖fderivInProof_2 P y u‖ ≤ C * Λ * ‖y‖ * ‖u‖

def SpaceContDiffOnCondition_2 : Prop := ∀ (n : ℕ) (l Λ : ℝ), 0 < n → 0 < l → ∃ C, ∀ R ≥ (3 : ℝ), ∀ v : Space n → ℝ,
  ContDiffOn ℝ ∞ v (ball 0 R) → (∀ y ∈ ball 0 R, ∀ u, l * detIdentity u ≤ fderivInProof v y u ∧ fderivInProof v y u ≤ Λ * detIdentity u) →
    ∃ h : Space n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧ 1 ≤ eNNRealLeMetric (ball 0 1) (fun y => ‖h y‖ ^ 2) v ∧
      ∀ y ∈ ball (0 : Space n) (R - 1), ‖h y‖ ^ 2 * Real.exp (-v y) ≤ C * Real.exp (-(l / 8) * ‖y‖ ^ 2)

def SpaceVolumeCondition : Prop := ∀ (n : ℕ) (G : Set (Space n)), volume G ≠ 0 → ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ),
  ∃ (k : ℕ) (y : Fin k → Space n), c ≤ k * s ^ (2 * n) ∧ (∀ i, y i ∈ G) ∧
    (Pairwise fun i j => Disjoint (ball (y i) s) (ball (y j) s)) ∧
      ∀ i, ∀ z ∈ ball (y i) s, ∃ a ∈ G, dist z a < ε * s

def NNRealIocCondition (U : Set (Space n)) (w ψ : Space n → ℝ) : Prop :=
  ∀ C : NNReal, ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ᶠ m : ℕ in atTop, ∃ (k : ℕ) (g : Fin k → Space n → ℂ), C * τ * m ^ n ≤ k ∧
    (∀ i, ContDiffHasCompactSupportCondition U (g i) ∧ ∃ y ∈ U, ∀ z ∈ tsupport (g i), τ * m * ‖z - y‖ ^ 2 ≤ 1) ∧
    (Pairwise fun i j => Disjoint (tsupport (g i)) (tsupport (g j))) ∧
      ∀ i, C * eNNRealLeMetric U (fun y => detIdentity fun j => fderivInProof_2 (g i) y (tendstoGtAtTop_3 j)) ((m : ℝ) • (w + τ • ψ)) <
        ENNReal.ofReal (τ * m) * eNNRealLeMetric U (fun y => ‖g i y‖ ^ 2) ((m : ℝ) • (w + τ • ψ))

def SpaceExpConditionCondition : Prop := ∀ (n : ℕ) (y₀ : Space n) (r b c : ℝ) (w : Space n → ℝ), 0 < n → 0 < r → 0 < c →
  ExpCondition (ball y₀ r) w → (∀ y ∈ ball y₀ r, |w y| ≤ b) → SpaceContDiffCondition_2 (ball y₀ r) c w → NNRealIocCondition (ball y₀ r) w 0

def SpaceContDiffCondition_4 : Prop := ∀ (n : ℕ) (y₀ : Space n) (r : ℝ) (w ψ : Space n → ℝ), ContDiff ℝ ∞ ψ →
  NNRealIocCondition (ball y₀ r) w 0 → NNRealIocCondition (ball y₀ r) w ψ

end Arithmetic.Hyperbolic
