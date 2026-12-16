module
public import P.AbcRelativeForms.TaylorHenselLifting.ArithmeticVariantsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.RelativeForm
open Polynomial Arithmetic.One Arithmetic.Variants.Toolkit.SymbolBound

section Defs
variable {L : Type} [Field L] [CharZero L]

def RangeCoeffPowerSeriesCondition (w : AbsoluteValue L ℝ) (N : ℝ) (ρ : L) (n : ℕ) (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ rangeCoeff_2 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = N ^ (-e) ∧ w (powerSeriesCoeff s - ρ * e) < 1

def PowerSeriesMonicCondition_2 (w : AbsoluteValue L ℝ) (q : ℕ) (N : ℝ) (ρ : L) (n : ℕ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → PowerSeriesCoeffCondition_2 w n g → RangeCoeffPowerSeriesCondition w N ρ n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = N ^ (-(e : ℝ)) ∧
      w (powerSeriesCoeff x - ρ * e) < 1
end Defs

def AbsoluteValuePrimeCondition : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q m : ℕ), q.Prime → IsNonarchimedean w →
  w (q : L) < 1 → ¬ q ∣ m → w (m : L) = 1

def AbsoluteValuePrimeCondition_3 : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q m : ℕ) (N : ℝ) (c : ℕ → L) (e : ℕ → ℚ)
  (y : L), q.Prime → m < q → IsNonarchimedean w → 1 < N → y ≠ 0 → c m ≠ 0 →
  ∑ k ∈ Finset.range (m + 1), c k * y ^ k = 0 →
  (∀ k ≤ m, c k ≠ 0 → ¬ q ∣ (e k).den ∧ w (c k) = N ^ (-(e k : ℝ))) →
  ∃ f : ℚ, ¬ q ∣ f.den ∧ w y = N ^ (-(f : ℝ))

def CharZeroAbsoluteValueCondition_5 : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ) (q m : ℕ) (N : ℝ) (ρ j : L)
  (z padicAlgCl_2 : ℕ → L) (e : ℕ → ℚ) (f : ℚ), q.Prime → IsNonarchimedean w → w (q : L) < 1 → 1 < N → w ρ ≤ 1 →
  ¬ q ∣ f.den → ∑ i ∈ Finset.range (m + 1), z i = 0 → ∑ i ∈ Finset.range (m + 1), (i : L) * z i ≠ 0 →
  (∀ k ≤ m, w (z k) ≤ w (∑ i ∈ Finset.range (m + 1), (i : L) * z i)) →
  (∀ k ≤ m, z k ≠ 0 → ¬ q ∣ (e k).den ∧ w (z k) = N ^ (-((e k + k * f : ℚ) : ℝ)) ∧
    w (padicAlgCl_2 k - ρ * (e k : L)) < 1) →
  (∑ i ∈ Finset.range (m + 1), (i : L) * z i) * j + ∑ i ∈ Finset.range (m + 1), z i * padicAlgCl_2 i = 0 →
  w (j - ρ * (f : L)) < 1

def CharZeroIsAlgClosedCondition_75 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (q n : ℕ)
  (N : ℝ) (ρ : L), q.Prime → n + 1 < q → IsNonarchimedean w → w (q : L) < 1 → 1 < N → w ρ ≤ 1 →
    PowerSeriesMonicCondition_2 w q N ρ n → PowerSeriesMonicCondition_2 w q N ρ (n + 1)

def ArithmeticRelativeFormCondition_14 : Prop := AbsoluteValuePrimeCondition → CharZeroIsAlgClosedCondition_12 → PowerSeriesMonicCondition → PowerSeriesEvalCondition → AbsoluteValueEvalCondition → CharZeroIsAlgClosedCondition_50 →
  AbsoluteValuePrimeCondition_3 → CharZeroAbsoluteValueCondition_5 → CharZeroIsAlgClosedCondition_75

end Arithmetic.RelativeForm
