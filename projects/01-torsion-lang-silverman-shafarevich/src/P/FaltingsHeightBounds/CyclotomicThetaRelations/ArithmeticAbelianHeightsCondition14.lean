module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition10

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory

variable {ι : Type}

def evalHomogeneousComponent (P : Ideal (MvPolynomial ι ℂ)) : Set (ι → ℂ) :=
  {v | ∀ f ∈ P, eval v (homogeneousComponent f.totalDegree f) = 0}

def PolynomialMvPolynomialCondition_25 (P : Ideal (MvPolynomial ι ℂ)) {d : ℕ} (coord : Fin d → MvPolynomial ι ℂ) :
    Prop :=
  ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
    ∀ x ∈ zeroLocus ℂ P, mvPolynomialInProof_21 E (fun j => eval x (coord j)) (x i) = 0

def IdealMvPolynomialCondition_64 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (d : ℕ) (a : Fin d → ι → ℂ),
    (∀ v ∈ evalHomogeneousComponent P, (∀ j, ∑ i, a j i * v i = 0) → v = 0) →
      PolynomialMvPolynomialCondition_25 P (mvPolynomialInProof_135 a)

def IdealMvPolynomialCondition_72 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : CoordMvPolynomialSepEqnData ι d), P.IsPrime → 𝒢.EqnMonicCondition P h →
      ∀ᵐ a : Fin d → ι → ℂ, ∀ v ∈ evalHomogeneousComponent P, (∀ j, ∑ i, a j i * v i = 0) → v = 0

def IdealMvPolynomialCondition_83 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : CoordMvPolynomialSepEqnData ι d) (coord : Fin d → MvPolynomial ι ℂ), P.IsPrime →
    𝒢.EqnMonicCondition P h → PolynomialMvPolynomialCondition_25 P coord →
      ∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval coord R ∉ P

def ArithmeticAbelianHeightsCondition_420 : Prop :=
  IdealMvPolynomialCondition_64 → IdealMvPolynomialCondition_72 → IdealMvPolynomialCondition_83 → IdealMvPolynomialCondition_56

end Arithmetic.AbelianHeights
