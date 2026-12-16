import P.ArithmeticHyperbolicity.HyperbolicCones.Value
import P.ArithmeticHyperbolicity.HyperbolicCones.ArithmeticBrodyCondition
import P.ArithmeticHyperbolicity.LogGeneralType.ConePtsCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology MvPolynomial

namespace Arithmetic.Brody
open Hyperbolic Hyperbolic.Log V.EffectiveForm

def LogSpaceCondition_2 : Prop := ∀ (N n : ℕ) (C : Log.ConeSpaceToConeEqnData N n) (φ : Space N → ℝ) (x : Space N) (D : ℝ)
  (g : Space N ≃ₗ[ℂ] Space N) (c : Fin n → Space C.R), C.PtsCondition_2 0 φ → x ∈ C.valuationBound_6 → C.toPair.SpaceAnalyticOnNhdCondition 0 x →
  (∀ X, C.toPair.DifferentiableOnBallCondition X → X 0 = x → measurableEqCons (g x) (g (deriv X 0)) ≤ D) → C.BijectiveOfRealCondition x c →
    cardEqT (Fin.cons (g x) fun j => g (sumEqRange C.field x (c j)) : Fin (n + 1) → Space N) ≤
      detIdentity (g x) ^ (n + 1) * Real.exp (D + C.logDetIdentity 0 φ x c)

def LogSpaceCondition_3 : Prop := ∀ (N n : ℕ) (C : Log.ConeSpaceToConeEqnData N n) (φ : Space N → ℝ) (x : Space N) (L : ℝ)
  (P : Space N →L[ℂ] Space n) (c : Fin n → Space C.R), C.PtsCondition_2 0 φ → x ∈ C.valuationBound_6 → C.toPair.SpaceAnalyticOnNhdCondition 0 x →
  0 < L → P x = 0 → (∀ X, C.toPair.DifferentiableOnBallCondition X → X 0 = x → detIdentity (P (deriv X 0)) ≤ L) → C.BijectiveOfRealCondition x c →
    ‖(Matrix.of fun j => P (sumEqRange C.field x (c j))).det‖ ^ 2 ≤ 3 * L ^ n * Real.exp (C.logDetIdentity 0 φ x c)

def LogSpaceCondition : Prop := ∀ (N n : ℕ) (C : Log.ConeSpaceToConeEqnData N n) (U : Set (Space n)) (χ : Space n → Space N)
  (c : Space n → Fin n → Space C.R) (g : Space n → ℂ) (w : Space n → ℝ), 0 < n → IsOpen U → AnalyticOnNhd ℂ χ U →
  AnalyticOnNhd ℂ c U → AnalyticOnNhd ℂ g U → (∀ t ∈ U, C.OrthonormalCondition (χ t) (spaceInProof χ t) ∧ C.BijectiveOfRealCondition (χ t) (c t) ∧
    (∀ j, sumEqRange C.field (χ t) (c t j) = fderiv ℂ χ t (tendstoGtAtTop_3 j)) ∧ g t ≠ 0 ∧
    w t = C.logDetIdentity 0 (C.sInfPtsCondition 0) (χ t) (c t) - (1 + 0) * Real.log (‖g t‖ ^ 2) ∧
    ∃ D, ∀ᶠ s in 𝓝 t, ∀ φ, C.PtsCondition_2 0 φ → -D ≤ φ (χ s)) →
  ∀ t ∈ U, SpaceContDiffCondition_6 (Real.exp (C.logDetIdentity 0 (C.sInfPtsCondition 0) (χ t) (c t))) w t

def AnalyticAtFderivCondition_5 {N n : ℕ} (C : Pair N n) (η : Space N → Space n) (L : ℝ) (x : Space N) : Prop := AnalyticAt ℂ η x ∧
  fderiv ℂ η x x = 0 ∧ ∀ X, C.DifferentiableOnBallCondition X → X 0 = x → detIdentity (fderiv ℂ η x (deriv X 0)) ≤ L

def PairLogCondition : Prop := ∀ (M n : ℕ) (C : Pair (M + 1) n) (Z : UniformlyEncardCondition n) (u : Log.ConeNumPolynomialNumData C Z),
  0 < n → (∀ p ∈ Z.pts, ∃ D, ∀ᶠ x in 𝓝 (Z.matrixIdentity_3 u.num 1 p), C.DerivCondition x D) →
  (∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.pts, eval p.1 h ≠ 0 → C.SpaceAnalyticOnNhdCondition 0 (Z.matrixIdentity_3 u.num 1 p)) →
  ∃ (w : Space n × ℂ → ℝ) (A : ℝ), Z.ExpConditionCondition w ∧ (∀ p ∈ Z.pts, w p ≤ A + 1 * Real.log (1 + detIdentity p.1) -
      ((n + 1) * (C.k + 1) + 1 : ℕ) * Real.log (detIdentity (Z.matrixIdentity_3 u.num 1 p))) ∧
    ∀ (η : Space (M + 1) → Space n) (L : ℝ) U t, 0 < L → Z.IsOpenDifferentiableOnCondition U t →
      (∀ ξ ∈ U, AnalyticAtFderivCondition_5 C η L (Z.matrixIdentity_3 u.num 1 (ξ, t ξ))) → ∀ ξ ∈ U,
        SpaceContDiffCondition_6 ((3 * L ^ n)⁻¹ * matrixFderiv_5 (fun ζ => η (Z.matrixIdentity_3 u.num 1 (ζ, t ζ))) ξ) (fun ζ => w (ζ, t ζ)) ξ

def PairSpaceCondition_4 : Prop := ∀ (N n M e : ℕ) (C : Pair N n) (S : Set (Space (M + 1)))
  (a₀ : Fin (M + 1) → MvPolynomial (Fin N) ℂ) (T : Fin n → Fin (M + 1)) (c R : ℝ), 0 ∉ S →
  (∀ y ∈ S, ∀ a : ℂ, a ≠ 0 → a • y ∈ S) → CharZeroCondition S c → (∀ i, (a₀ i).IsHomogeneous e) → Function.Injective T →
  (∀ y ∈ C.valuationBound_6, ∃ a : Fin (M + 1) → MvPolynomial (Fin N) ℂ, (fun i => eval y (a i)) ∈ S ∧
    ∀ z ∈ C.pts, ∀ i j, eval z (a i * a₀ j) = eval z (a j * a₀ i)) →
  ∀ x ∈ C.valuationBound_6, eval x (a₀ 0) ≠ 0 → detIdentity (fun i => eval x (a₀ i) / eval x (a₀ 0)) ≤ R →
    AnalyticAtFderivCondition_5 C (fun y j => eval y (a₀ (T j)) / eval y (a₀ 0)) (c * R ^ 2) x

def EtaleCoordinatesCoordConstPrimesData : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (τ : Fin n → K) (u : ι → K), IsTranscendenceBasis k τ → ∃ f : MvPolynomial (Fin n) k, f ≠ 0 ∧
    ∀ η : Space n, aeval η f ≠ 0 → ∃ z : ι → ℂ, ∀ H : MvPolynomial (Fin n ⊕ ι) k,
      aeval (Sum.elim τ u) H = 0 → aeval (Sum.elim η z) H = 0

def MvPolynomialBoundedDegreeCondition_26 (G : ℕ → ℕ) : Prop := ∀ (g n N : ℕ) (H : Fin N → MvPolynomial (Option (Fin n)) ℤ), n + N ≤ g →
  (∀ b, H b ≠ 0 ∧ V.EffectiveForm.Bounded g (H b)) → ∃ specCommRingCat_9 : Space n, ∀ η ∈ ball specCommRingCat_9 (G g : ℝ)⁻¹, ∀ b (x : ℂ),
    aeval (fun o : Option (Fin n) => o.elim x η) (H b) = 0 → ‖x‖ ≤ G g

def LogPtsConditionCondition_2 : Prop := SpaceContDiffAtCondition → DepLamAllDepData → ConeIsCompactCondition → PairPtsCondition → Log.SpaceContinuousOnCondition → Log.SpacePtsConditionCondition_2 → LogSpaceCondition_2
def LogPtsConditionCondition : Prop := DepLamAllDepData → ConeIsCompactCondition → PairPtsCondition → LogSpaceCondition_2 → LogSpaceCondition_3
def LogPtsConditionCondition_3 : Prop := SpaceContDiffAtCondition → DepLamAllDepData → ConeIsCompactCondition → SpaceAnalyticAtCondition → Log.SpaceContinuousOnCondition → Log.PtsCondition_3 → Log.SpacePtsCondition →
  LogSpaceCondition
def LogConeConditionCondition : Prop := SpaceIsOpenCondition → DepLamAllDepData → SpaceContDiffAtCondition_2 → PairPtsCondition → Log.ConeCondition_2 → Log.PtsCondition_3 →
  Log.SpacePtsConditionCondition_2 → Log.SpaceIsOpenCondition_7 → LogSpaceCondition_3 → LogSpaceCondition → PairLogCondition
def LiftCondition_252 : Prop := DepLamAllDepData → PairSpaceCondition_4
def LiftCondition_254 : Prop := ∀ G G', Lift G G' → MvPolynomialBoundedDegreeCondition_26 G'

end Arithmetic.Brody
