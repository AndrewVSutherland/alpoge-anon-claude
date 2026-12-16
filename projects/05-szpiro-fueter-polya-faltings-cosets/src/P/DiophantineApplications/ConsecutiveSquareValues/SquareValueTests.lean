module
public import P.DiophantineApplications.ConsecutiveSquareValues.NaiveHeightLE
public import P.DiophantineApplications.ConsecutiveSquareValues.CoprimeConditionCondition

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open NumberField Module Polynomial AbcStatement Arithmetic.V.EffectiveForm

def BuchiBound (M₀ : ℕ) : Prop :=
  ∀ M : ℕ, M₀ ≤ M → ∀ x : ℕ → ℤ,
    (∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) →
      ∃ c : ℤ, ∀ i < M, x i ^ 2 = ((i : ℤ) + c) ^ 2

def MonicPowerfulValuesBound (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (f.map (Int.castRingHom ℚ)).Separable → ¬ ∀ i : ℕ, i < M r → IsPowerful (f.eval (i : ℤ))

def MonicPowerValuesBound (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (∀ i < M r, ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∃ c : ℤ, f = (X + C c) ^ r

def SeparableSquareValuesBound (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ f : ℚ[X], f.Separable → f.natDegree = r →
    ¬ ∀ i : ℕ, i < M r → IsSquare (f.eval (i : ℚ))

def SquareValuesBound (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, ∀ f : ℚ[X], ¬ IsSquare f → f.natDegree ≤ r →
    ¬ ∀ i : ℕ, i < M r → IsSquare (f.eval (i : ℚ))

def CubicSquareProgressionBound (M : ℕ) : Prop :=
  ∀ g : ℚ[X], g.Separable → g.natDegree = 3 → ∀ a b : ℚ, b ≠ 0 →
    ¬ ∀ i : ℕ, i < M → IsSquare (g.eval (a + b * i))

def valueRunBound (C : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ := iterate99Pow (boxSumStep C) 5

def RangeCondition_23 (G : ℕ → ℕ) : Prop :=
  ∀ g d J : ℕ, d ≤ g → J ≤ g → IsAlgClosedCharZeroCondition (rangeInProof_14 J) d 1 fun L => L / d + (G g : ℝ)

def LiftRangeConditionCondition_2 : Prop := ∀ G G', Lift G G' → CastRingHomSeparableCondition_52 G → RangeCondition_23 G'

def NumberFieldFinrankCondition_358 (G : ℕ → ℕ) : Prop :=
  ∀ (g J : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → J ≤ g →
    ∀ (p : ℤ[X]) (x : F) (D : ℤ), D ≠ 0 → p.leadingCoeff * p.discr ∣ D → aeval x p = 0 →
    (∀ i : ℕ, i < J → p.eval (i : ℤ) ≠ 0 ∧ PrimeCondition_19 D (p.eval (i : ℤ))) →
      ((J : ℝ) / 2 - 2) * ht x ≤
        Real.log |(D : ℝ)| + Real.log |(NumberField.discr F : ℝ)| / finrank ℚ F + G g

def LiftRangeConditionCondition : Prop := ∀ G G', Lift G G' → RangeCondition_23 G → NumberFieldFinrankCondition_358 G'

def IsPrimitiveNatDegreeCondition_2 (G : ℕ → ℕ) : Prop :=
  ∀ (r : ℕ) (p : ℤ[X]) (c : ℤ), p.IsPrimitive → p.natDegree ≤ r → p.discr ≠ 0 → c ≠ 0 →
    c ∣ (r.factorial : ℤ) → (∀ i : ℕ, i < G r → p.eval (i : ℤ) ≠ 0 ∧
      PrimeCondition_19 (c * p.leadingCoeff * p.discr) (p.eval (i : ℤ))) →
      (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ G r

def LiftCondition_162 : Prop := ∀ G G', Lift G G' → NumberFieldFinrankCondition_358 G → IsPrimitiveNatDegreeCondition_2 G'

def IsPrimitiveNatDegreeCondition (G : ℕ → ℕ) : Prop :=
  ∀ (r : ℕ) (p : ℤ[X]) (c : ℤ), p.IsPrimitive → 1 ≤ p.natDegree → p.natDegree ≤ r →
    p.discr ≠ 0 → c ≠ 0 → c ∣ (r.factorial : ℤ) → ¬ ∀ i : ℕ, i < G r → p.eval (i : ℤ) = 0 ∨
      PrimeCondition_19 (c * p.leadingCoeff * p.discr) (p.eval (i : ℤ))

def LiftCondition_129 : Prop := ∀ G G', Lift G G' → IsPrimitiveNatDegreeCondition_2 G → IsPrimitiveNatDegreeCondition G'

def CorollariesCondition_152 : Prop :=
  ∀ G, IsPrimitiveNatDegreeCondition G → MonicPowerfulValuesBound G ∧ BuchiBound (G 2)

def CorollariesCondition_228 : Prop := ∀ G, IsPrimitiveNatDegreeCondition G → MonicPowerValuesBound G

def LiftCondition_176 : Prop :=
  ∀ G G', Lift G G' → IsPrimitiveNatDegreeCondition G → SeparableSquareValuesBound G' ∧ CubicSquareProgressionBound (G' 3)

end Corollaries.EffectiveNumberFieldBounds
