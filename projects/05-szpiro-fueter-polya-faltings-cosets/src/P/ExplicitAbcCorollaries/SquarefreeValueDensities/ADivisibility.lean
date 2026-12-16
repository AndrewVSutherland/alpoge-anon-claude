module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.CorollariesCondition

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial

private theorem aDivisibility_9 {a : ℤ} {l : ℕ} (hl : l.Prime) (h : IsCoprime a l) : ¬ (l : ℤ) ∣ a := by
  intro hdvd
  have hu : IsUnit (l : ℤ) := h.isUnit_of_dvd' hdvd dvd_rfl
  exact hl.ne_one (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp hu))

theorem aDivisibility_4 : PrimeIsCoprimeCondition_5 := by
  intro f h l hl
  obtain ⟨a, hcop, hsq⟩ := h l hl
  exact ⟨a, aDivisibility_9 hl hcop, hsq⟩

end Arithmetic.PolynomialAbcCorollaries
