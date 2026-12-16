import P.ArithmeticHyperbolicity.LogGeneralType.Pair

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.Log

def PtsCondition_3 : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ), 0 < n → (∃ c : ℝ, C.PtsCondition_2 δ fun _ => c) ∧
  (∀ φ, C.PtsCondition_2 δ φ → ∀ᶠ δ' in 𝓝 δ, C.PtsCondition_2 δ' φ) ∧
  (∀ φ, ContDiffOnCondition φ → ∀ y ∈ C.pts, (∀ c : ℂ, c ≠ 0 → C.SpaceConsCondition δ φ y → C.SpaceConsCondition δ φ (c • y)) ∧
    (y ∉ C.valuationBound_6 → C.SpaceConsCondition δ φ y) ∧ ∀ V, C.EqnCondition y V → C.natDegreeIdentity δ φ y V < 0 → C.SpaceConsCondition δ φ y) ∧
  ∀ φ, ContDiffOnCondition φ → ∀ S ⊆ C.pts, IsCompact S → (∀ y ∈ S, C.SpaceConsCondition δ φ y) → ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.pts →
    ∀ ψ, φ y - η ≤ ψ y → (∀ V, C.EqnCondition y V → fderivInProof ψ y V ≤ fderivInProof φ y V + η * measurableEqCons y V) → C.SpaceConsCondition δ ψ y

def SpacePtsCondition_2 : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ ψ : Space N → ℝ) (η : ℝ), 0 < n → 0 < η →
  C.PtsCondition_2 δ φ → ContDiffOnCondition ψ → (∀ y ∈ C.pts, ψ y ≤ φ y + η → C.SpaceConsCondition δ ψ y) →
    ∃ χ, C.PtsCondition_2 δ χ ∧ ∀ y ∈ C.pts, χ y ≤ φ y ∧ χ y ≤ ψ y + η

def SpacePtsCondition : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (ψ : Space N → ℝ) (y : Space N), 0 < n →
  ContDiffOnCondition ψ → C.SpaceConsCondition δ ψ y → (∀ᶠ z in 𝓝[C.pts] y, ∀ η > 0, ∃ φ, C.PtsCondition_2 δ φ ∧ φ z < ψ z + η) →
    ∃ φ, C.PtsCondition_2 δ φ ∧ φ y < ψ y

def SpaceIsOpenCondition_7 : Prop := ∀ (N n : ℕ) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (U : Set (Space n)) (χ : Space n → Space N)
  (c : Space n → Fin n → Space C.R) (g : Space n → ℂ) (w : Space n → ℝ), 0 < n → IsOpen U → AnalyticOnNhd ℂ χ U →
  AnalyticOnNhd ℂ c U → AnalyticOnNhd ℂ g U → (∀ t ∈ U, C.OrthonormalCondition (χ t) (spaceInProof χ t) ∧ C.BijectiveOfRealCondition (χ t) (c t) ∧
    (∀ j, sumEqRange C.field (χ t) (c t j) = fderiv ℂ χ t (tendstoGtAtTop_3 j)) ∧ g t ≠ 0 ∧
    w t = C.logDetIdentity δ (C.sInfPtsCondition δ) (χ t) (c t) - (1 + δ) * Real.log (‖g t‖ ^ 2) ∧
    ∃ D, ∀ᶠ s in 𝓝 t, ∀ φ, C.PtsCondition_2 δ φ → -D ≤ φ (χ s)) →
  ExpCondition U w ∧ ∀ t ∈ U, ∃ r > 0, ∃ c > 0, SpaceContDiffCondition_2 (ball t r) c w

def ConeSpaceCondition : Prop := ∀ (N n M e e' : ℕ) (C : Pair N n) (S Δ : Set (Space M)) (a₀ : Fin M → MvPolynomial (Fin N) ℂ)
  (b : Fin N → MvPolynomial (Fin M) ℂ) (h : MvPolynomial (Fin N) ℂ), 0 ∉ S → (∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) →
  HyperbolicModulo S Δ → 0 < e → (∀ i, (b i).IsHomogeneous e) → (∀ i, (a₀ i).IsHomogeneous e') →
  (∀ y ∈ C.valuationBound_6, ∃ a : Fin M → MvPolynomial (Fin N) ℂ, (fun i => MvPolynomial.eval y (a i)) ∈ S ∧
    ∀ z ∈ C.pts, ∀ i j, MvPolynomial.eval z (a i * a₀ j) = MvPolynomial.eval z (a j * a₀ i)) →
  (∀ y ∈ C.pts, ∀ l, MvPolynomial.eval (fun i => MvPolynomial.eval y (a₀ i)) (b l) = MvPolynomial.eval y h * y l) →
  ∀ y ∈ C.valuationBound_6, MvPolynomial.eval y h ≠ 0 → (fun i => MvPolynomial.eval y (a₀ i)) ∉ Δ →
    ∃ D, ∀ᶠ x in 𝓝 y, C.DerivCondition x D

def conjIdentity {A : Type} [CommRing A] {r N P : ℕ} (l : Fin N → (Fin r → Fin P) → A) (y : Fin N → A)
    (B : Fin r → Fin P → A) : A := ∑ i, ∑ α, l i α * (y i * adjugateEqPerm B α)

structure ConeNumPolynomialNumData {M n : ℕ} (C : Pair (M + 1) n) (Z : UniformlyEncardCondition n) where
  num : Fin (M + 1) → Polynomial (MvPolynomial (Fin n) ℂ)
  lift : Fin n → Fin C.R → Polynomial (MvPolynomial (Fin n) ℂ)
  coeff : Fin (M + 1) → (Fin (n + 1) → Fin C.P) → ℂ
  num_zero : num 0 = Polynomial.C (Z.metricStrictBound ^ 1)
  basis : ∀ p ∈ Z.pts, Z.matrixIdentity_3 num 1 p ∈ C.valuationBound_6 ∧ C.BijectiveOfRealCondition (Z.matrixIdentity_3 num 1 p) fun j => Z.matrixIdentity_3 (lift j) 1 p
  supportMemIdeal : ∀ U t, Z.IsOpenDifferentiableOnCondition U t → ∀ ξ ∈ U, ∀ j, fderiv ℂ (fun ζ => Z.matrixIdentity_3 num 1 (ζ, t ζ)) ξ (tendstoGtAtTop_3 j) =
    sumEqRange C.field (Z.matrixIdentity_3 num 1 (ξ, t ξ)) (Z.matrixIdentity_3 (lift j) 1 (ξ, t ξ))
  compare : ∃ B : ℝ, ∀ p ∈ Z.pts, ∀ W, W = C.finrankEqLogHeight (Z.matrixIdentity_3 num 1 p) (fun j => Z.matrixIdentity_3 (lift j) 1 p) →
    detIdentity (Z.matrixIdentity_3 num 1 p) * cardEqT W ≤ B * (‖conjIdentity coeff (Z.matrixIdentity_3 num 1 p) W‖ ^ 2 * (1 + detIdentity p.1)) ∧
    ‖conjIdentity coeff (Z.matrixIdentity_3 num 1 p) W‖ ^ 2 * (1 + detIdentity p.1) ≤ B * (detIdentity (Z.matrixIdentity_3 num 1 p) * cardEqT W)

def ConeMvPolynomialCondition : Prop := ∀ (M n e m j : ℕ) (C : Pair (M + 1) n) (Z : UniformlyEncardCondition n) (u : ConeNumPolynomialNumData C Z)
  (A B : MvPolynomial (Fin (M + 1)) ℂ) (δ c : ℝ), A.IsHomogeneous e → B.IsHomogeneous e → 0 < m →
  (j : ℝ) ≤ (1 + δ) * m → (∀ y ∈ C.pts, MvPolynomial.eval y B ≠ 0 → ∃ p ∈ Z.pts, y = y 0 • Z.matrixIdentity_3 u.num 1 p) →
  (∀ p ∈ Z.pts, ‖MvPolynomial.eval (Z.matrixIdentity_3 u.num 1 p) A‖ ^ 2 * detIdentity (Z.matrixIdentity_3 u.num 1 p) ^ (((n + 1) * (C.k + 1) + 1) * m) ≤
    c * ‖MvPolynomial.eval (Z.matrixIdentity_3 u.num 1 p) B‖ ^ 2 * (1 + detIdentity p.1) ^ j) →
  ∀ p ∈ Z.pts, MvPolynomial.eval (Z.matrixIdentity_3 u.num 1 p) (A * B) ≠ 0 → C.SpaceAnalyticOnNhdCondition δ (Z.matrixIdentity_3 u.num 1 p)

def ConePtsCondition : Prop := ∀ (M n : ℕ) (C : Pair (M + 1) n) (Z : UniformlyEncardCondition n) (u : ConeNumPolynomialNumData C Z) (δ : ℝ),
  0 < n → 0 ≤ δ → (∀ p ∈ Z.pts, ∃ D, ∀ᶠ x in 𝓝 (Z.matrixIdentity_3 u.num 1 p), C.DerivCondition x D) →
  (∀ δ' > δ, ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.pts, MvPolynomial.eval p.1 h ≠ 0 →
    C.SpaceAnalyticOnNhdCondition δ' (Z.matrixIdentity_3 u.num 1 p)) →
  ∃ (w : Space n × ℂ → ℝ) (A : ℝ), Z.ExpConditionBallCondition w ∧ ∀ p ∈ Z.pts, w p ≤ A + (1 + δ) * Real.log (1 + detIdentity p.1) -
    ((n + 1) * (C.k + 1) + 1 : ℕ) * Real.log (detIdentity (Z.matrixIdentity_3 u.num 1 p))

end Arithmetic.Hyperbolic.Log
