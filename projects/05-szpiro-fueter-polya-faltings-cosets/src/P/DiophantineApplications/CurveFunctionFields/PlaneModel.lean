module
public import P.DiophantineApplications.CurveFunctionFields.IsModel
public import P.DiophantineApplications.CurveFunctionFields.UnivCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open NumberField Module Polynomial Corollaries.Curves

def PlaneModelImpl : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n : ℕ, ∀ (F : Type) [Field F] [CharZero F] (K : Type) [Field K]
  [Algebra F K], IsCurveFunctionField F K → Corollaries.Curves.functionFieldGenus F K = g → ∃ (G : F[X][X]) (t y : K), Corollaries.Curves.IsModel G t y ∧ DegreeLe G n

def IdealMvPolynomialCondition_26 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], IsCurveFunctionField F K → IntermediateFieldTrdegClosedTrdeg F K

def NumberFieldFinrankCondition_353 (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ d ∈ 𝒟, ∃ C : ℝ, 0 ≤ C ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    IsCurveFunctionField F K → Corollaries.Curves.functionFieldGenus F K = g → ∀ (G : F[X][X]) (t y : K), Corollaries.Curves.IsModel G t y → DegreeLe G n →
      {O ∈ pointsImpl F K | ¬ ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
        AbcStatement.ht a ≤ A * (height G + 1 + C * (1 + Real.log |(discr F : ℝ)|))}.encard ≤ N

def NumberFieldFinrankCondition_374 (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η → ∃ N : ℕ, ∀ d ∈ 𝒟,
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    IsCurveFunctionField F K → Corollaries.Curves.functionFieldGenus F K = g → ∀ (G : F[X][X]) (t y : K), Corollaries.Curves.IsModel G t y → DegreeLe G n →
      ∀ J : ℝ, height G ≤ J →
        (N : ℕ∞) < {O ∈ pointsImpl F K | ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
          AbcStatement.ht a ≤ A * J}.encard →
        ∃ (G' : F[X][X]) (t' y' : K), Corollaries.Curves.IsModel G' t' y' ∧ DegreeLe G' n₀ ∧
          height G' ≤ η * J + C * (1 + Real.log |(discr F : ℝ)|)

def TranscendentalPointsCondition : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], IsCurveFunctionField F K →
  ∀ t : K, Transcendental F t → ∀ Z : Set F,
    {O ∈ pointsImpl F K | ∃ a ∈ Z, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}.encard ≤
      finrank (IntermediateField.adjoin F {t}) K * Z.encard

def ArithmeticCondition_414 : Prop := IdealMvPolynomialCondition_26 → TranscendentalFinrankCondition_2 → TranscendentalPointsCondition

def NumberFieldFinrankCondition_253 : Prop := ∀ (d : ℕ) (B : ℝ), ∃ k : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  {a : F | AbcStatement.ht a ≤ B}.encard ≤ k

def ArithmeticCondition_607 : Prop := Arithmetic.PreperiodicPoints.NumberFieldFinrankCondition_21 → NumberFieldFinrankCondition_253

def CenterInvariantUnivCondition : Prop := PlaneModelImpl → TranscendentalPointsCondition → NumberFieldFinrankCondition_253 → (∀ d : ℕ, NumberFieldFinrankCondition_353 {d}) →
  (∀ d : ℕ, NumberFieldFinrankCondition_374 {d}) → NumberFieldGenusCondition_5

def UnivCenterInvariantCondition : Prop := PlaneModelImpl → NumberFieldFinrankCondition_353 Set.univ → NumberFieldFinrankCondition_374 Set.univ → NumberFieldFinrankCondition_67

end Arithmetic.CurveFunctionFields
