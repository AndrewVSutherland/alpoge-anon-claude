module
public import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc
public import P.SmallPlaneModels.FunctionFieldReduction.SpaceDetIdentityCondition

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open NumberField IsDedekindDomain IntermediateField Module AbcStatement

def HasPlaneModel (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K] (n : ℕ) (B : ℝ) : Prop :=
  ∃ (z : Fin 2 → K) (G : MvPolynomial (Fin 2) F), adjoin F (Set.range z) = ⊤ ∧ Irreducible G ∧
    MvPolynomial.aeval z G = 0 ∧ G.totalDegree ≤ n ∧ ∑ m ∈ G.support, ht (G.coeff m) ≤ B

def conductorSize (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  1 + (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) / finrank ℚ F + Real.log |(discr F : ℝ)|

def NumberFieldFinrankCondition_104 (g d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K L : Type) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L] [Algebra (AlgebraicClosure F) L]
      [IsScalarTower F K L] [IsScalarTower F (AlgebraicClosure F) L],
      Algebra.IsPushout F K (AlgebraicClosure F) L → AlgebraicFunctionFields.V.submoduleInProof_4 (AlgebraicClosure F) L →
      AlgebraicFunctionFields.V.genusImpl (AlgebraicClosure F) L = g →
      ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ l ∉ S, SpaceDetIdentityCondition K (AlgebraicClosure F) L l) →
        HasPlaneModel F K (8 * g - 8) (A * conductorSize F S)

def ArithmeticCondition_180 : Prop := ∀ g d : ℕ, 2 ≤ g → ∃ A : ℝ, NumberFieldFinrankCondition_104 g d A

end Arithmetic.CurveReduction
