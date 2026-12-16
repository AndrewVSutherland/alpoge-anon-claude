module
public import P.EffectiveHeightBounds.EffectiveElimination.Equations

@[expose] public section

namespace Arithmetic.AbelianHeights

open MvPolynomial

theorem submonoidMvPolynomial : IdealMvPolynomialCondition_42 := by
  intro n I hI
  let M : Submonoid (MvPolynomial (Fin n) ℤ) :=
    (nonZeroDivisors ℤ).map (C : ℤ →+* MvPolynomial (Fin n) ℤ)
  have hdisj : Disjoint (I : Set (MvPolynomial (Fin n) ℤ)) M := by
    rw [Set.disjoint_left]
    intro x hx hAevalEqRange
    obtain ⟨c, hc, rfl⟩ := Submonoid.mem_map.mp hAevalEqRange
    exact nonZeroDivisors.ne_zero hc (hI c hx)
  obtain ⟨Q, hQ, hIQ, hQdisj⟩ := Ideal.exists_le_prime_disjoint I M hdisj
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (J := Q) hIQ
  refine ⟨P, hP, fun c hc => ?_⟩
  by_contra h
  exact Set.disjoint_left.mp hQdisj (hPQ hc)
    (Submonoid.mem_map.mpr ⟨c, mem_nonZeroDivisors_of_ne_zero h, rfl⟩)

end Arithmetic.AbelianHeights
