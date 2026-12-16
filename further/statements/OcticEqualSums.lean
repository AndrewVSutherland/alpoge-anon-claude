import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Equal sums of two eighth powers: over a number field F having a finite place v with v(2) = 1 (that is, some
prime above 2 has ramification index one), only finitely many points of ℙ³(F) satisfy x₀⁸ + x₁⁸ = x₂⁸ + x₃⁸ with
x₀⁸ + x₁⁸ ≠ 0, x₀⁸ ≠ x₂⁸ and x₀⁸ ≠ x₃⁸ (conditions read on the representative `P.rep`; they are homogeneous).
Finiteness only: no height bound.
Proved in the source as `Arithmetic.PlaneOctic.octicEqualSums_finite` (project 12). -/

namespace OcticEqualSums

noncomputable section
open NumberField IsDedekindDomain Height Module

def OcticEqualSumsFinite : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∃ v : HeightOneSpectrum (𝓞 F), v.valuation F 2 = WithZero.exp (-1 : ℤ)) →
    {P : Projectivization F (Fin 4 → F) | P.rep 0 ^ 8 + P.rep 1 ^ 8 = P.rep 2 ^ 8 + P.rep 3 ^ 8 ∧
      P.rep 0 ^ 8 + P.rep 1 ^ 8 ≠ 0 ∧ P.rep 0 ^ 8 ≠ P.rep 2 ^ 8 ∧ P.rep 0 ^ 8 ≠ P.rep 3 ^ 8}.Finite

end

def Statement : Prop := OcticEqualSumsFinite

end OcticEqualSums
