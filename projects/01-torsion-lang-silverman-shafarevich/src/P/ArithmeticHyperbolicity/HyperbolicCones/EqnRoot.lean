import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.Space

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic

variable {n : ℕ}

def derivationInProof_2 (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : Space n × ℂ) : ℂ := S.eval₂ (MvPolynomial.eval p.1) p.2

structure UniformlyEncardCondition (n : ℕ) where
  eqn : Polynomial (MvPolynomial (Fin n) ℂ)
  metricStrictBound : MvPolynomial (Fin n) ℂ
  monic : eqn.Monic
  degree_pos : 0 < eqn.natDegree
  powNeZero_2 : metricStrictBound ≠ 0
  normIdentity_2 : ∃ a b, a * eqn + b * eqn.derivative = Polynomial.C metricStrictBound

namespace UniformlyEncardCondition
variable (Z : UniformlyEncardCondition n)

def pts : Set (Space n × ℂ) := {p | derivationInProof_2 Z.eqn p = 0 ∧ MvPolynomial.eval p.1 Z.metricStrictBound ≠ 0}

def IsOpenDifferentiableOnCondition (U : Set (Space n)) (t : Space n → ℂ) : Prop :=
  IsOpen U ∧ DifferentiableOn ℂ t U ∧ ∀ ξ ∈ U, (ξ, t ξ) ∈ Z.pts

def DifferentiableOnCondition (h : Space n × ℂ → ℂ) : Prop := ∀ U t, Z.IsOpenDifferentiableOnCondition U t → DifferentiableOn ℂ (fun ξ => h (ξ, t ξ)) U

def completionIdentity (a : ℕ) (ξ : Space n) : ℝ := (‖MvPolynomial.eval ξ Z.metricStrictBound‖ / (2 + detIdentity ξ) ^ a) ^ a

def ExpConditionCondition (w : Space n × ℂ → ℝ) : Prop :=
  ∀ U t, Z.IsOpenDifferentiableOnCondition U t → ExpCondition U (fun ξ => w (ξ, t ξ)) ∧ ContDiffIsLocalMaxCondition U fun ξ => w (ξ, t ξ)

def ExpConditionBallCondition (w : Space n × ℂ → ℝ) : Prop := ∀ U t, Z.IsOpenDifferentiableOnCondition U t → ExpCondition U (fun ξ => w (ξ, t ξ)) ∧
  ∀ y ∈ U, ∃ r > 0, ∃ c > 0, SpaceContDiffCondition_2 (ball y r) c fun ξ => w (ξ, t ξ)

def NNRealCompletionIdentityCondition (a : ℕ) (w : Space n × ℂ → ℝ) (h : Space n × ℂ → ℂ) : Prop := ∃ B : NNReal, ∀ U t, Z.IsOpenDifferentiableOnCondition U t →
  eNNRealLeMetric U (fun ξ => Z.completionIdentity a ξ * ‖h (ξ, t ξ)‖ ^ 2) (fun ξ => w (ξ, t ξ)) ≤ B

def matrixIdentity_3 {ι : Type} (S : ι → Polynomial (MvPolynomial (Fin n) ℂ)) (e : ℕ) (p : Space n × ℂ) : ι → ℂ :=
  fun i => derivationInProof_2 (S i) p / MvPolynomial.eval p.1 Z.metricStrictBound ^ e

end UniformlyEncardCondition

def PolynomialMvPolynomialCondition : Prop := ∀ (n N e : ℕ) (Z : UniformlyEncardCondition n) (S : Fin N → Polynomial (MvPolynomial (Fin n) ℂ)),
  Z.pts.Nonempty ∧ (∀ p ∈ Z.pts, ∀ U t, Z.IsOpenDifferentiableOnCondition U t → p.1 ∈ U → t p.1 = p.2 → ∀ᶠ q in 𝓝[Z.pts] p, t q.1 = q.2) ∧
  ∀ᶠ a : ℕ in atTop, ∀ p ∈ Z.pts, Z.completionIdentity a p.1 ≤ 1 ∧ ‖p.2‖ ≤ (2 + detIdentity p.1) ^ a ∧ ∃ t, Z.IsOpenDifferentiableOnCondition (ball p.1 (Z.completionIdentity a p.1)) t ∧
    t p.1 = p.2 ∧ ∀ ξ ∈ ball p.1 (Z.completionIdentity a p.1), ‖MvPolynomial.eval p.1 Z.metricStrictBound‖ ≤ 2 * ‖MvPolynomial.eval ξ Z.metricStrictBound‖ ∧
      ‖Z.matrixIdentity_3 S e (ξ, t ξ) - Z.matrixIdentity_3 S e p‖ ≤ 1 / 2

def SpaceRootCondition : Prop := ∀ (n : ℕ) (Z : UniformlyEncardCondition n), ∃ (Ω : Set (Space (n + 1))) (root : Space (n + 1) → ℂ) (a : ℕ),
  IsOpenContDiffOnCondition Ω ∧ DifferentiableOn ℂ root Ω ∧ (∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.pts ∧ ‖q 0 - root q‖ ≤ 1) ∧
    ∀ p ∈ Z.pts, ∀ s : ℂ, ‖s - p.2‖ ^ 2 < Z.completionIdentity a p.1 → Fin.cons s p.1 ∈ Ω ∧ root (Fin.cons s p.1) = p.2

def SpaceClosedBallCondition_2 : Prop := ∀ (n : ℕ) (Z : UniformlyEncardCondition n), ∃ a : ℕ, ∀ (U : Set (Space n)) (t : Space n → ℂ) (y₀ : Space n)
  (r : ℝ), Z.IsOpenDifferentiableOnCondition U t → closedBall y₀ r ⊆ U → ∃ C : NNReal, ∀ (w : Space n × ℂ → ℝ) (l : ℝ) (g : Space n → ℂ),
    Z.ExpConditionCondition w → 0 < l → ContDiffHasCompactSupportCondition (ball y₀ r) g → ∃ h, Z.DifferentiableOnCondition h ∧
      Z.NNRealCompletionIdentityCondition a (fun p => w p + l * Real.log (1 + detIdentity p.1)) h ∧
      ENNReal.ofReal l * eNNRealLeMetric (ball y₀ r) (fun ξ => ‖g ξ - h (ξ, t ξ)‖ ^ 2)
          (fun ξ => w (ξ, t ξ) + l * Real.log (1 + detIdentity ξ)) ≤
        C * eNNRealLeMetric (ball y₀ r) (fun ξ => detIdentity fun j => fderivInProof_2 g ξ (tendstoGtAtTop_3 j))
          (fun ξ => w (ξ, t ξ) + l * Real.log (1 + detIdentity ξ))

def PtsDetIdentityCondition : Prop := ∀ (n : ℕ) (Z : UniformlyEncardCondition n), ∃ e : ℕ, ∀ h, Z.DifferentiableOnCondition h →
  (∃ (B : ℝ) (a : ℕ), ∀ p ∈ Z.pts, ‖h p‖ ≤ B * (1 + detIdentity p.1) ^ a) → ∃ S : Polynomial (MvPolynomial (Fin n) ℂ),
    S.natDegree < Z.eqn.natDegree ∧ ∀ p ∈ Z.pts, derivationInProof_2 S p = MvPolynomial.eval p.1 Z.metricStrictBound ^ e * h p

def SpaceNNRealCondition : Prop := ∀ (n : ℕ) (Z : UniformlyEncardCondition n) (w : Space n × ℂ → ℝ), 0 < n → Z.ExpConditionBallCondition w → ∃ a : ℕ,
  ∀ C : NNReal, ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ᶠ m : ℕ in atTop, ∃ (k : ℕ) (h : Fin k → Space n × ℂ → ℂ), C * τ * m ^ n ≤ k ∧
    (∀ i, Z.DifferentiableOnCondition (h i) ∧ Z.NNRealCompletionIdentityCondition a (fun p => m * w p + τ * m * Real.log (1 + detIdentity p.1)) (h i)) ∧
      ∀ c : Fin k → ℂ, (∀ p ∈ Z.pts, ∑ i, c i * h i p = 0) → c = 0

def AddSubmonoidIsFormCondition_2 : Prop := ∀ (n N e a : ℕ) (Z : UniformlyEncardCondition n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ)),
  X 0 = Polynomial.C (Z.metricStrictBound ^ e) → ∃ E E' : ℕ, ∀ (h : Space n × ℂ → ℂ) (w : Space n × ℂ → ℝ) (i j : ℕ) (A : ℝ),
    Z.DifferentiableOnCondition h → Z.NNRealCompletionIdentityCondition a w h →
    (∀ p ∈ Z.pts, w p ≤ A + j * Real.log (1 + detIdentity p.1) - i * Real.log (detIdentity (Z.matrixIdentity_3 X e p))) → ∃ B : ℝ, ∀ p ∈ Z.pts,
      ‖MvPolynomial.eval p.1 Z.metricStrictBound ^ E * h p‖ ^ 2 * detIdentity (Z.matrixIdentity_3 X e p) ^ i ≤ B * (1 + detIdentity p.1) ^ (j + E')

def PolynomialMvPolynomialCondition_9 : Prop := ∀ (n N e b : ℕ) (Z : UniformlyEncardCondition n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ))
  (w : Space n × ℂ → ℝ) (a A : ℝ), 0 < n → 0 ≤ a → X 0 = Polynomial.C (Z.metricStrictBound ^ e) → Z.ExpConditionBallCondition w →
  (∀ p ∈ Z.pts, w p ≤ A + a * Real.log (1 + detIdentity p.1) - b * Real.log (detIdentity (Z.matrixIdentity_3 X e p))) →
  ∀ C : NNReal, ∃ τ ∈ Ioc (0 : ℝ) 1, ∃ E : ℕ, ∀ᶠ m : ℕ in atTop,
    ∃ (k : ℕ) (S : Fin k → Polynomial (MvPolynomial (Fin n) ℂ)), C * τ * m ^ n ≤ k ∧ LinearIndependent ℂ S ∧
      ∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ p ∈ Z.pts,
        ‖derivationInProof_2 (S i) p‖ ^ 2 * detIdentity (Z.matrixIdentity_3 X e p) ^ (b * m) ≤ B * (1 + detIdentity p.1) ^ (⌈m * (a + τ)⌉₊ + E)

end Arithmetic.Hyperbolic
