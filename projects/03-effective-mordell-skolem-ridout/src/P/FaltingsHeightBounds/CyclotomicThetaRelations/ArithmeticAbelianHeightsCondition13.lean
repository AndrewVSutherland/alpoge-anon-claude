module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition10

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory

variable {ι : Type} {d : ℕ}

def mvPolynomialEval_21 (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ) : Set (ι → ℂ) :=
  {x | (∀ i, mvPolynomialInProof_21 (E i) (fun j => eval x (coord j)) (x i) = 0) ∧
    eval (fun j => eval x (coord j)) N = 0}

def arithmeticAbelianHeights_141 [Fintype ι] (b : Fin d → ι → ℂ) (p : ι → ℂ) (i₀ : ι) (x : ι → ℂ) : Fin d → ℂ :=
  fun j => -(∑ i, b j i * (x i - p i)) / (x i₀ - p i₀)

def IdealMvPolynomialCondition_77 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : CoordMvPolynomialSepEqnData ι d), P.IsPrime → 𝒢.EqnMonicCondition P h →
    ∀ g : MvPolynomial ι ℂ, g ∉ P → ∃ N : MvPolynomial (Fin d) ℂ, N ≠ 0 ∧
      ∀ x ∈ zeroLocus ℂ P, eval x g = 0 → eval (𝒢.imLmEqReLm x) N = 0

def CoordMvPolynomialCondition : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ), (∀ i, (E i).Monic) →
    N ≠ 0 → ∀ (p : ι → ℂ) (i₀ : ι) (b : Fin d → ι → ℂ), ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧
      ∀ x ∈ mvPolynomialEval_21 coord E N, x i₀ ≠ p i₀ → eval (arithmeticAbelianHeights_141 b p i₀ x) R = 0

def IsClosedMvPolynomialCondition : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (S : Set (ι → ℂ)) (p : ι → ℂ), IsClosed S →
    (∀ (i₀ : ι) (b : Fin d → ι → ℂ), ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧
      ∀ x ∈ S, x i₀ ≠ p i₀ → eval (arithmeticAbelianHeights_141 b p i₀ x) R = 0) →
    ∀ᵐ a : Fin d → ι → ℂ, ∀ x ∈ S, (∀ j, eval x (mvPolynomialInProof_135 a j) = eval p (mvPolynomialInProof_135 a j)) →
      x = p

def CoordMvPolynomialCondition_2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ), (∀ i, (E i).Monic) →
    N ≠ 0 → ∀ p : ι → ℂ, ∀ᵐ a : Fin d → ι → ℂ, ∀ x ∈ mvPolynomialEval_21 coord E N,
      (∀ j, eval x (mvPolynomialInProof_135 a j) = eval p (mvPolynomialInProof_135 a j)) → x = p

def ArithmeticAbelianHeightsCondition_406 : Prop :=
  IsClosedMvPolynomialCondition → CoordMvPolynomialCondition →
    CoordMvPolynomialCondition_2

def ArithmeticAbelianHeightsCondition_217 : Prop :=
  IdealMvPolynomialCondition_77 → CoordMvPolynomialCondition_2 → IdealMvPolynomialCondition_63

end Arithmetic.AbelianHeights
