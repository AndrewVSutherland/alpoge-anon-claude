import P.ArithmeticHyperbolicity.HyperbolicCones.Regular
import P.ArithmeticHyperbolicity.HyperbolicCones.EqnRoot

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic

def PtsCondition_3 : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ), 0 < n → (∃ c : ℝ, C.PtsCondition_2 δ fun _ => c) ∧
  (∀ φ, C.PtsCondition_2 δ φ → ∀ᶠ δ' in 𝓝 δ, C.PtsCondition_2 δ' φ) ∧
  (∀ φ, ContDiffOnCondition φ → ∀ y ∈ C.pts, (∀ c : ℂ, c ≠ 0 → C.SpaceConsCondition δ φ y → C.SpaceConsCondition δ φ (c • y)) ∧
    ∀ V, C.EqnCondition y V → C.natDegreeIdentity δ φ y V < 0 → C.SpaceConsCondition δ φ y) ∧
  ∀ φ, ContDiffOnCondition φ → ∀ S ⊆ C.pts, IsCompact S → (∀ y ∈ S, C.SpaceConsCondition δ φ y) → ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.pts →
    ∀ ψ, φ y - η ≤ ψ y → (∀ V, C.EqnCondition y V → fderivInProof ψ y V ≤ fderivInProof φ y V + η * measurableEqCons y V) → C.SpaceConsCondition δ ψ y

def ConeSpaceCondition_3 : Prop := ∀ (N n : ℕ) (C : Cone N n) (f : Space N → ℝ), ContDiffOnCondition f → ∀ η > 0,
  ∃ g : Space N → ℝ, ContDiffOnCondition g ∧ (∀ y, y ≠ 0 → |g y| ≤ η ∧ ∀ V, |fderivInProof g y V| ≤ η * measurableEqCons y V) ∧
    ∀ y ∈ C.pts, f y + g y = 0 → ∃ V, C.EqnCondition y V ∧ fderiv ℝ (f + g) y V ≠ 0

def SpacePtsCondition_2 : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ ψ : Space N → ℝ) (η : ℝ), 0 < n → 0 < η →
  C.PtsCondition_2 δ φ → ContDiffOnCondition ψ → (∀ y ∈ C.pts, ψ y ≤ φ y + η → C.SpaceConsCondition δ ψ y) →
    ∃ χ, C.PtsCondition_2 δ χ ∧ ∀ y ∈ C.pts, χ y ≤ φ y ∧ χ y ≤ ψ y + η

def SpacePtsCondition : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (ψ : Space N → ℝ) (y : Space N), 0 < n →
  ContDiffOnCondition ψ → C.SpaceConsCondition δ ψ y → (∀ᶠ z in 𝓝[C.pts] y, ∀ η > 0, ∃ φ, C.PtsCondition_2 δ φ ∧ φ z < ψ z + η) →
    ∃ φ, C.PtsCondition_2 δ φ ∧ φ y < ψ y

def SpaceAnalyticAtCondition : Prop := ∀ (N n : ℕ) (χ : Space n → Space N) (t₀ : Space n) (ψ : Space n → ℝ), AnalyticAt ℂ χ t₀ →
  LinearIndependent ℂ (spaceInProof χ t₀) → (∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ ∞ ψ t) →
    ∃ φ, ContDiffOnCondition φ ∧ ∀ᶠ t in 𝓝 t₀, φ (χ t) = ψ t

def SpaceIsOpenCondition_7 : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (U : Set (Space n)) (χ : Space n → Space N)
  (g : Space n → ℂ) (w : Space n → ℝ), 0 < n → IsOpen U → AnalyticOnNhd ℂ χ U → AnalyticOnNhd ℂ g U →
  (∀ t ∈ U, C.OrthonormalCondition (χ t) (spaceInProof χ t) ∧ g t ≠ 0 ∧
    w t = logDetIdentity δ (C.sInfPtsCondition δ) (χ t) (spaceInProof χ t) - (1 + δ) * Real.log (‖g t‖ ^ 2) ∧
    ∃ D, ∀ᶠ s in 𝓝 t, ∀ φ, C.PtsCondition_2 δ φ → -D ≤ φ (χ s)) →
  ExpCondition U w ∧ ∀ t ∈ U, ∃ r > 0, ∃ c > 0, SpaceContDiffCondition_2 (ball t r) c w

def NoEntireCurve {N : ℕ} (S : Set (Space N)) : Prop := ∀ f : ℂ → Space N, Differentiable ℂ f → (∀ z, f z ∈ S) →
  ∀ z w i j, f z i * f w j = f z j * f w i

def IsClosedInsertCondition {N : ℕ} (S : Set (Space N)) : Prop :=
  0 ∉ S ∧ IsClosed (insert 0 S) ∧ ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S

def BrodyImpl : Prop := ∀ (N : ℕ) (S : Set (Space N)), IsClosedInsertCondition S → NoEntireCurve S → ∃ D, ∀ X : ℂ → Space N,
  DifferentiableOn ℂ X (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) → measurableEqCons (X 0) (deriv X 0) ≤ D

def ConeSpaceCondition : Prop := ∀ (N n M e : ℕ) (C : Cone N n) (S : Set (Space M)) (a : Fin M → MvPolynomial (Fin N) ℂ)
  (b : Fin N → MvPolynomial (Fin M) ℂ) (h : MvPolynomial (Fin N) ℂ), IsClosedInsertCondition S → NoEntireCurve S → 0 < e →
  (∀ i, (b i).IsHomogeneous e) → (∀ y ∈ C.pts, (fun i => MvPolynomial.eval y (a i)) ∈ insert 0 S ∧
    ∀ l, MvPolynomial.eval (fun i => MvPolynomial.eval y (a i)) (b l) = MvPolynomial.eval y h * y l) →
  ∀ y ∈ C.pts, MvPolynomial.eval y h ≠ 0 → ∃ D, ∀ᶠ x in 𝓝 y, C.DerivCondition x D

def conjIdentity {R : Type} [CommRing R] {k N : ℕ} (l : Fin N → (Fin k → Fin N) → R) (y : Fin N → R)
    (B : Fin k → Fin N → R) : R := ∑ i, ∑ α, l i α * (y i * adjugateEqPerm B α)

structure ConeNumPolynomialNumData {M n : ℕ} (C : Cone (M + 1) n) (Z : UniformlyEncardCondition n) where
  e : ℕ
  num : Fin (n + 1) → Fin (M + 1) → Polynomial (MvPolynomial (Fin n) ℂ)
  coeff : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℂ
  num_zero : num 0 0 = Polynomial.C (Z.metricStrictBound ^ e)
  frame : ∀ p ∈ Z.pts, C.OrthonormalCondition (Z.matrixIdentity_3 (num 0) e p) fun a => Z.matrixIdentity_3 (num a) e p
  supportMemIdeal : ∀ U t, Z.IsOpenDifferentiableOnCondition U t → ∀ ξ ∈ U,
    spaceInProof (fun ζ => Z.matrixIdentity_3 (num 0) e (ζ, t ζ)) ξ = fun a => Z.matrixIdentity_3 (num a) e (ξ, t ξ)
  compare : ∃ B : ℝ, ∀ p ∈ Z.pts,
    detIdentity (Z.matrixIdentity_3 (num 0) e p) * cardEqT (fun a => Z.matrixIdentity_3 (num a) e p) ≤
      B * (‖conjIdentity coeff (Z.matrixIdentity_3 (num 0) e p) fun a => Z.matrixIdentity_3 (num a) e p‖ ^ 2 * (1 + detIdentity p.1)) ∧
    ‖conjIdentity coeff (Z.matrixIdentity_3 (num 0) e p) fun a => Z.matrixIdentity_3 (num a) e p‖ ^ 2 * (1 + detIdentity p.1) ≤
      B * (detIdentity (Z.matrixIdentity_3 (num 0) e p) * cardEqT fun a => Z.matrixIdentity_3 (num a) e p)

def ConeNumPolynomialNumData.valuationIdentity_4 {M n : ℕ} {C : Cone (M + 1) n} {Z : UniformlyEncardCondition n} (u : ConeNumPolynomialNumData C Z) (p : Space n × ℂ) :
    Space (M + 1) := Z.matrixIdentity_3 (u.num 0) u.e p

def ConeMvPolynomialCondition : Prop := ∀ (M n e m j : ℕ) (C : Cone (M + 1) n) (Z : UniformlyEncardCondition n) (u : ConeNumPolynomialNumData C Z)
  (A B : MvPolynomial (Fin (M + 1)) ℂ) (δ c : ℝ), A.IsHomogeneous e → B.IsHomogeneous e → 0 < m →
  (j : ℝ) ≤ (1 + δ) * m → (∀ y ∈ C.pts, MvPolynomial.eval y B ≠ 0 → ∃ p ∈ Z.pts, y = y 0 • u.valuationIdentity_4 p) →
  (∀ p ∈ Z.pts, ‖MvPolynomial.eval (u.valuationIdentity_4 p) A‖ ^ 2 * detIdentity (u.valuationIdentity_4 p) ^ ((n + 2) * m) ≤
    c * ‖MvPolynomial.eval (u.valuationIdentity_4 p) B‖ ^ 2 * (1 + detIdentity p.1) ^ j) →
  ∀ p ∈ Z.pts, MvPolynomial.eval (u.valuationIdentity_4 p) (A * B) ≠ 0 → C.SpaceAnalyticOnNhdCondition δ (u.valuationIdentity_4 p)

def ConePtsCondition : Prop := ∀ (M n : ℕ) (C : Cone (M + 1) n) (Z : UniformlyEncardCondition n) (u : ConeNumPolynomialNumData C Z) (δ : ℝ),
  0 < n → 0 ≤ δ → (∀ p ∈ Z.pts, ∃ D, ∀ᶠ x in 𝓝 (u.valuationIdentity_4 p), C.DerivCondition x D) →
  (∀ δ' > δ, ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.pts, MvPolynomial.eval p.1 h ≠ 0 →
    C.SpaceAnalyticOnNhdCondition δ' (u.valuationIdentity_4 p)) →
  ∃ (w : Space n × ℂ → ℝ) (A : ℝ), Z.ExpConditionBallCondition w ∧
    ∀ p ∈ Z.pts, w p ≤ A + (1 + δ) * Real.log (1 + detIdentity p.1) - (n + 2 : ℕ) * Real.log (detIdentity (u.valuationIdentity_4 p))

end Arithmetic.Hyperbolic
