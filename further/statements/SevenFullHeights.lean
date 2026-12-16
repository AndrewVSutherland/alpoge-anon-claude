import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Height bound for seven-full four-term sums: for a number field F of degree d, a finite set S of finite places of F,
and a ∈ F⁴ summing to zero with no term and no sum of two terms vanishing (`IsNondegenerateZeroSum`) that is
seven-full at every place outside S (`IsSevenFullOutside`), either a lies on one of the three permuted plane octics
(`IsOnOctic`) or logHeight a ≤ ack 13 28 · Σ_{v ∈ S} log N(v) + ack 13 (d + 28) · (1 + log |disc F|).
Proved in the source as `Arithmetic.PlaneOctic.sevenFull_isOnOctic_or_logHeight_le` (project 12). -/

namespace SevenFullHeights

noncomputable section

section
open Classical

def IsNondegenerateZeroSum {R : Type} [AddCommGroup R] (s : Fin 4 → R) : Prop :=
  ∑ i, s i = 0 ∧ (∀ i, s i ≠ 0) ∧ ∀ i j, i ≠ j → s i + s j ≠ 0

end

section
open Classical MvPolynomial IntermediateField NumberField Height Module
open IsDedekindDomain

def count {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F) → Prop) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : P v), Real.log (Ideal.absNorm v.asIdeal)

end

open NumberField IsDedekindDomain Height Module

section SubgroupCoreConditionCondition
variable {R : Type} [CommRing R]

def octicQuartic (m p t : R) : R :=
  m ^ 4 - p * t * (5248 * m ^ 2 + 81920 * m * (p + t) + 262144 * (p ^ 2 + t ^ 2) + 192512 * p * t)

def planeOctic (u : Fin 4 → R) : R := octicQuartic ((u 0 - u 1) ^ 2 - 4 * (u 2 * u 3)) (u 0 * u 1) (u 2 * u 3)

def pairSwap (j : Fin 3) : Equiv.Perm (Fin 4) := Equiv.swap 1 j.succ

def IsOnOctic (u : Fin 4 → R) : Prop := ∃ j, planeOctic (u ∘ pairSwap j) = 0

end SubgroupCoreConditionCondition

def IsSevenFullOutside {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (a : Fin 4 → F) : Prop :=
  ∀ v ∉ S, ∀ k, (∀ j, v.valuation F (a j) ≤ v.valuation F (a k)) →
    ∀ i, v.valuation F (a i / a k) = 1 ∨ v.valuation F (a i / a k) ≤ WithZero.exp (-7 : ℤ)

def SevenFullHeightBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))), S.Finite →
  ∀ a : Fin 4 → F, IsNondegenerateZeroSum a → IsSevenFullOutside S a → IsOnOctic a ∨
    logHeight a ≤ ack 13 28 * count (· ∈ S) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)

end

def Statement : Prop := SevenFullHeightBound

end SevenFullHeights
