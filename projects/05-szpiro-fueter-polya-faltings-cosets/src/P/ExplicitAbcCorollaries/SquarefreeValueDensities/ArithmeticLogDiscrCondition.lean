module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.RootCountMod

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial NumberField

def matrixZMod_5 (g : ℤ[X]) : MvPolynomial (Fin 2) (𝓞 ℚ) :=
  MvPolynomial.X 1 * ∑ i ∈ Finset.range (g.natDegree + 1),
    MvPolynomial.C ((g.coeff i : ℤ) : 𝓞 ℚ) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (g.natDegree - i)

def MatrixZModIsHomogeneousCondition : Prop := ∀ g : ℤ[X], (matrixZMod_5 g).IsHomogeneous (g.natDegree + 1)

def NatDegreeCastRingHomCondition_2 : Prop :=
  ∀ g : ℤ[X], 1 ≤ g.natDegree → (g.map (Int.castRingHom ℚ)).Separable →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 ℚ) ℚ) (matrixZMod_5 g))

def LogMaxCondition_3 : Prop :=
  ∀ (g : ℤ[X]) (B : ℝ), (∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B) → ∀ c, Arithmetic.modularFormCard.varLocalHeight ((matrixZMod_5 g).coeff c) ≤ B

def ArithmeticRangeCoeffCondition : Prop :=
  ∀ (g : ℤ[X]) (a b : ℤ),
    Arithmetic.BinaryForms.rangeCoeff (matrixZMod_5 g) (a : 𝓞 ℚ) (b : 𝓞 ℚ) = ((b * Corollaries.rangeNatDegree g a b : ℤ) : 𝓞 ℚ)

def MvPolynomialIsCoprimeCondition : Prop :=
  ∀ (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 ℚ)) (a b c : ℤ), IsCoprime a b → c ≠ 0 →
    Arithmetic.BinaryForms.rangeCoeff G (a : 𝓞 ℚ) (b : 𝓞 ℚ) = (c : 𝓞 ℚ) →
      Arithmetic.BinaryForms.heightOneSpectrumIntValuation q G (a : 𝓞 ℚ) (b : 𝓞 ℚ) ≤ Real.log (AbcStatement.naturalRadical c.natAbs)

def IsCoprimeAbcStatementCondition : Prop :=
  ∀ a b : ℤ, IsCoprime a b → b ≠ 0 →
    AbcStatement.ht (((a : 𝓞 ℚ) : ℚ) / ((b : 𝓞 ℚ) : ℚ)) = Real.log (max |(a : ℝ)| |(b : ℝ)|)

def ArithmeticLogDiscrCondition : Prop := Arithmetic.modularFormCard.logDiscr ℚ = 1 ∧ ∀ b : ℤ, b ≠ 0 → (b : 𝓞 ℚ) ≠ 0

end Arithmetic.PolynomialAbcCorollaries
