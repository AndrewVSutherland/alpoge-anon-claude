module
public import P.FaltingsHeightBounds.NeronModels.IsLocalRingIsLocalHomCondition

noncomputable section

namespace Arithmetic.AbelianHeights.Neron.NumberFieldHeightOneSpectrum_8

open IsLocalRing

public theorem isLocalRingResidueSurjective : IsLocalRingIsLocalHomCondition := by
  intro V O _ _ _ _ _ _ h
  refine ⟨fun y => ?_⟩
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨q, hq0Impl, hq1Impl⟩ := h x
  have logHeightLeFinrank : ∀ p : Polynomial V, Polynomial.aeval (residue O x) (p.map (algebraMap V (ResidueField V))) =
      residue O (Polynomial.aeval x p) := fun p => by
    rw [Polynomial.aeval_map_algebraMap]
    exact Polynomial.aeval_algebraMap_apply (B := ResidueField O) x p
  have oneLeExpExp : Polynomial.aeval (residue O x) (q.map (algebraMap V (ResidueField V))) = 0 := by
    rw [logHeightLeFinrank, IsLocalRing.residue_eq_zero_iff]; exact hq0Impl
  have hderImpl : Polynomial.aeval (residue O x)
      (Polynomial.derivative (q.map (algebraMap V (ResidueField V)))) ≠ 0 := by
    rw [Polynomial.derivative_map, logHeightLeFinrank, IsLocalRing.residue_ne_zero_iff_isUnit]; exact hq1Impl
  have hNeInProof : q.map (algebraMap V (ResidueField V)) ≠ 0 := by
    intro h0; rw [h0, Polynomial.derivative_zero, map_zero] at hderImpl; exact hderImpl rfl
  have hint : IsIntegral (ResidueField V) (residue O x) :=
    IsAlgebraic.isIntegral (⟨_, hNeInProof, oneLeExpExp⟩ : IsAlgebraic (ResidueField V) (residue O x))
  obtain ⟨r, hr⟩ := minpoly.dvd (ResidueField V) (residue O x) oneLeExpExp
  refine (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 fun h0 => hderImpl ?_
  rw [hr, Polynomial.derivative_mul, h0, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]

end Arithmetic.AbelianHeights.Neron.NumberFieldHeightOneSpectrum_8
