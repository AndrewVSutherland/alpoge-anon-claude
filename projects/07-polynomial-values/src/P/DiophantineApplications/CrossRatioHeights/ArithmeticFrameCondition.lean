module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.NumberFieldSeparableCondition

@[expose] public section

noncomputable section
namespace Arithmetic.SuperellipticCurves.Frame.HyperbolicUniformPointsCondition
open Polynomial NumberField Height Module Arithmetic.SuperellipticCurves.Frame

def NumberFieldNatDegreeCondition_9 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F[X]), natDegreeInProof_3 g ≠ 0 →
  logHeightNatDegree g = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (natDegreeCoeff_2 v.1 g) +
    ∑ᶠ w : FinitePlace F, Real.log (natDegreeCoeff_2 w.1 g)

def CharZeroAbsoluteValueCondition_14 : Prop := ∀ (K : Type) [Field K] [CharZero K] (w : AbsoluteValue K ℝ) (g : K[X]) (r r' : K),
  g.Monic → 2 ≤ g.natDegree → g.eval r = 0 → g.eval r' = 0 →
    w (r - r') ≤ 4 * natDegreeCoeff_2 w g ∧ (IsNonarchimedean w → w (r - r') ≤ natDegreeCoeff_2 w g)

def NumberFieldMonicCondition_2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (g : L[X]) (r₁ r₂ r₃ : L), g.Monic →
  2 ≤ g.natDegree → g.eval r₁ = 0 → g.eval r₂ = 0 → g.eval r₃ = 0 → r₃ ≠ r₂ →
    logHeight₁ ((r₁ - r₂) / (r₃ - r₂)) ≤ logHeightNatDegree g + finrank ℚ L * Real.log 4

def ArithmeticFrameCondition_8 : Prop := NumberFieldNatDegreeCondition_9 → CharZeroAbsoluteValueCondition_14 → NumberFieldMonicCondition_2

def NumberFieldInfinitePlaceCondition_35 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (φ : InfinitePlace F → ℝ), ∑ w : InfinitePlace L, (w.mult : ℝ) * φ (w.comap (algebraMap F L)) =
    finrank F L * ∑ v : InfinitePlace F, (v.mult : ℝ) * φ v

def NumberFieldFinitePlaceCondition_50 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {ι : Type} [Finite ι] (x : ι → F), x ≠ 0 →
    ∑ᶠ w : FinitePlace L, Real.log (⨆ i, w (algebraMap F L (x i))) =
      finrank F L * ∑ᶠ v : FinitePlace F, Real.log (⨆ i, v (x i))

def NumberFieldHeightCondition_3 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {ι : Type} [Finite ι] (x : ι → F), logHeight (fun i => algebraMap F L (x i)) = finrank F L * logHeight x

def ArithmeticFrameCondition_4 : Prop := NumberFieldInfinitePlaceCondition_35 → NumberFieldFinitePlaceCondition_50 → NumberFieldHeightCondition_3

def NumberFieldAlgebraMapCondition_7 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
  (∀ g : F[X], logHeightNatDegree (g.map (algebraMap F L)) = finrank F L * logHeightNatDegree g) ∧
    ∀ (f : F[X]) (t : F), evalTaylor (f.map (algebraMap F L)) (algebraMap F L t) = finrank F L * evalTaylor f t

def ArithmeticFrameCondition_5 : Prop := NumberFieldHeightCondition_3 → NumberFieldAlgebraMapCondition_7

end Arithmetic.SuperellipticCurves.Frame.HyperbolicUniformPointsCondition
