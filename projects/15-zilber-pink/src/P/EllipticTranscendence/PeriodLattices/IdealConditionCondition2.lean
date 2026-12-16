import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.ArithmeticAction
import P.EllipticTranscendence.PeriodLattices.BinaryPolynomial
import P.EllipticTranscendence.PeriodLattices.PeriodPair
import P.EllipticTranscendence.PeriodLattices.PeriodPairDerivWeierstrassP

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.J

open UpperHalfPlane ModularForm
open scoped MatrixGroups

noncomputable section

def SubgroupCondition (g : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∀ d : ℤ, (∀ i j, d ∣ g i j) → IsUnit d

def mvPolynomialEqSubtype (g : Matrix (Fin 2) (Fin 2) ℤ) : ℕ :=
  Int.gcd (Int.gcd (g 0 0) (g 0 1) : ℤ) (Int.gcd (g 1 0) (g 1 1) : ℤ)

def ringHomEqSupport (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![N, 0; 0, 1]

def matrixInProof_407 (a b c κ : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![κ, -c; a, κ + b]

def ModularFormPolynomialCondition : Prop :=
  ∀ (m : ℕ) (f : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)), ∃ P : Polynomial ℂ, P.natDegree ≤ m ∧
    ∀ τ : ℍ, f τ = discriminant τ ^ m * P.eval (discriminantInProof τ)

def PolynomialEvalEvalCondition : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ Φ : Polynomial (Polynomial ℂ), Φ ≠ 0 ∧
    ∀ x y : ℂ, Polynomial.evalEval x y Φ = 0 ↔ DiscriminantCondition N x y

def SubmoduleIdealConditionCondition : Prop := ModularFormPolynomialCondition ∧ PolynomialEvalEvalCondition

def MatrixSubgroupConditionCondition_2 : Prop :=
  ∀ g : Matrix (Fin 2) (Fin 2) ℤ, SubgroupCondition g → 0 < g.det →
    ∃ γ γ' : SL(2, ℤ),
      g = (γ' : Matrix (Fin 2) (Fin 2) ℤ) * ringHomEqSupport g.det * (γ : Matrix (Fin 2) (Fin 2) ℤ)

def MatrixDetConditionCondition : Prop :=
  ∀ (g : Matrix (Fin 2) (Fin 2) ℤ) (z w : ℂ), z ∈ HsInProof → DetCondition g z w →
    DiscriminantCondition (g.det / (mvPolynomialEqSubtype g : ℤ) ^ 2).toNat (upperHalfPlaneOfComplex z) (upperHalfPlaneOfComplex w)

def MatrixSubgroupConditionCondition : Prop :=
  ∀ (N : ℕ) (z w : ℂ), z ∈ HsInProof → w ∈ HsInProof → DiscriminantCondition N (upperHalfPlaneOfComplex z) (upperHalfPlaneOfComplex w) →
    ∃ g : Matrix (Fin 2) (Fin 2) ℤ, SubgroupCondition g ∧ g.det = (N : ℤ) ∧ DetCondition g z w

def GcdCondition_5 : Prop := MatrixDetConditionCondition ∧ MatrixSubgroupConditionCondition

def GcdCondition_4 : Prop := ∀ (N : ℕ) (x y : ℂ), DiscriminantCondition N x y → DiscriminantCondition N y x

def GcdCondition_7 : Prop :=
  ∀ (N M : ℕ) (x y w : ℂ), DiscriminantCondition N x y → DiscriminantCondition M y w → ∃ K : ℕ, DiscriminantCondition K x w

def IsCMCondition_4 : Prop := ∀ (N : ℕ) (x y : ℂ), DiscriminantCondition N x y → (IsCMImpl x ↔ IsCMImpl y)

def IsCMConditionCondition : Prop := GcdCondition_4 ∧ GcdCondition_7 ∧ IsCMCondition_4

def IsUnitDetConditionCondition : Prop :=
  ∀ (τ : ℂ) (a b c κ : ℤ), τ ∈ HsInProof → a ≠ 0 →
    (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 →
    (∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → IsUnit d) → (2 * κ + b = 2 ∨ 2 * κ + b = 3) →
      DetCondition (matrixInProof_407 a b c κ) τ τ ∧ SubgroupCondition (matrixInProof_407 a b c κ) ∧
        max 2 ((|b ^ 2 - 4 * a * c| : ℤ) / 4 : ℝ) ≤ ((matrixInProof_407 a b c κ).det : ℝ) ∧
          (matrixInProof_407 a b c κ).det ≤ |b ^ 2 - 4 * a * c|

def IsCMCondition_3 : Prop := ∀ x : ℂ, IsCMImpl x ↔ ∃ N : ℕ, 2 ≤ N ∧ DiscriminantCondition N x x

def IsCMPeriodPairCondition : Prop :=
  ∀ x : ℂ, IsCMImpl x ↔ ∃ L : PeriodPair, JInvariantUnlikelyIntersections.P.germInProof L = x ∧
    ∃ β : ℂ, β ∉ Set.range (Int.cast : ℤ → ℂ) ∧ ∀ ω ∈ L.lattice, β * ω ∈ L.lattice

def IsCMConditionCondition_2 : Prop := IsUnitDetConditionCondition ∧ IsCMCondition_3 ∧ IsCMPeriodPairCondition

def GcdCondition_2 : Prop := MatrixSubgroupConditionCondition_2 ∧ GcdCondition_5 ∧ IsCMConditionCondition ∧ IsCMConditionCondition_2

def IdealConditionCondition_8 : Prop := JInvariantUnlikelyIntersections.P.LamAlgebraicNumbersCondition ∧ JInvariantUnlikelyIntersections.P.NumberFieldIsCMCondition ∧ JInvariantUnlikelyIntersections.P.IdealCondition ∧ SubmoduleIdealConditionCondition ∧ GcdCondition_2

theorem subgroupConditionMatrix_2 : SubgroupCondition (1 : Matrix (Fin 2) (Fin 2) ℤ) := fun d h =>
  isUnit_of_dvd_one (by simpa using h 0 0)

theorem matrixEqOne_101 : mvPolynomialEqSubtype (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  simp [mvPolynomialEqSubtype]

theorem detEqN (N : ℤ) : (ringHomEqSupport N).det = N := by
  simp [ringHomEqSupport, Matrix.det_fin_two_of]

theorem matrixEqAdd_15 (a b c κ : ℤ) : (matrixInProof_407 a b c κ).det = κ * (κ + b) + a * c := by
  simp [matrixInProof_407, Matrix.det_fin_two_of]
  ring

theorem matrixIdentity_954 : (matrixInProof_407 1 0 1 1).det = 2 := by
  rw [matrixEqAdd_15]; norm_num

theorem detConditionMatrix_4 : DetCondition (matrixInProof_407 1 0 1 1) Complex.I Complex.I := by
  refine ⟨by rw [matrixIdentity_954]; norm_num, ?_⟩
  simp [matrixInProof_407]
  ring_nf
  simp [Complex.I_sq]
  ring

end

end JInvariantUnlikelyIntersections.J
