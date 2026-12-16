import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Seven-full four-term sums and the curve y² = x³ + x + 2: for a number field F and a finite set S of finite places
of F containing every place above 2, there are infinitely many a ∈ F⁴ with a₀ = 1, a₀ + a₁ + a₂ + a₃ = 0 with no
term and no sum of two terms vanishing (`IsNondegenerateZeroSum`), and a seven-full at every place outside S
(`IsSevenFullOutside`), if and only if y² = x³ + x + 2 has infinitely many affine F-points.
Proved in the source as `Arithmetic.PlaneOctic.sevenFullSums_infinite_iff` (project 12). -/

namespace SevenFullSums

noncomputable section

section
open Classical

def IsNondegenerateZeroSum {R : Type} [AddCommGroup R] (s : Fin 4 → R) : Prop :=
  ∑ i, s i = 0 ∧ (∀ i, s i ≠ 0) ∧ ∀ i j, i ≠ j → s i + s j ≠ 0

end

open NumberField IsDedekindDomain Height Module

section SubgroupCoreConditionCondition
variable {R : Type} [CommRing R]

variable (R) in
def ellipticAffinePoints : Set (R × R) := {P | P.2 ^ 2 = P.1 ^ 3 + P.1 + 2}

end SubgroupCoreConditionCondition

def IsSevenFullOutside {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (a : Fin 4 → F) : Prop :=
  ∀ v ∉ S, ∀ k, (∀ j, v.valuation F (a j) ≤ v.valuation F (a k)) →
    ∀ i, v.valuation F (a i / a k) = 1 ∨ v.valuation F (a i / a k) ≤ WithZero.exp (-7 : ℤ)

def SevenFullSumsInfiniteIff : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))), S.Finite →
  (∀ v ∉ S, v.valuation F 2 = 1) → ({a : Fin 4 → F | a 0 = 1 ∧ IsNondegenerateZeroSum a ∧ IsSevenFullOutside S a}.Infinite ↔ (ellipticAffinePoints F).Infinite)

end

def Statement : Prop := SevenFullSumsInfiniteIff

end SevenFullSums
