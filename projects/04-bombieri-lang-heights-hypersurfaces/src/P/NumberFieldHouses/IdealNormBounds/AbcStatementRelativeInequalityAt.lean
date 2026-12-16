import P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg

namespace Arithmetic.E.PosMatrixSubData
open NumberField IsDedekindDomain

def CoprimeAbcStatementCondition : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → AbcStatement.ht ((a : ℚ) / c) = Real.log c

def HeightOneSpectrumIdealCondition : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 ℚ), (Ideal.absNorm v.asIdeal).Prime ∧
    ∀ n : ℤ, n ≠ 0 → (v.valuation ℚ (n : ℚ) ≠ 1 ↔ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ n)

def InjectiveHeightOneSpectrumCondition : Prop := Function.Injective fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal

def CoprimeAbcStatementCondition_2 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    AbcStatement.logarithmicRadical ((a : ℚ) / c) ≤ Real.log (AbcStatement.naturalRadical (a * b * c))

def ArithmeticCondition_185 : Prop := HeightOneSpectrumIdealCondition → InjectiveHeightOneSpectrumCondition → CoprimeAbcStatementCondition_2

def AbcStatementRelativeInequalityAt_7 : Prop := ∀ (d : ℕ) (ε A A' : ℝ), A ≤ A' → AbcStatement.RelativeInequalityAt d ε A → AbcStatement.RelativeInequalityAt d ε A'

def AbcStatementRelativeInequalityAt_6 : Prop :=
  CoprimeAbcStatementCondition → CoprimeAbcStatementCondition_2 → ∀ (ε : ℝ) (A : ℕ), 0 ≤ ε → AbcStatement.RelativeInequalityAt 1 ε A → AbcStatement.NaturalInequalityAt ε ((3 ^ A : ℕ) : ℝ)

end Arithmetic.E.PosMatrixSubData
