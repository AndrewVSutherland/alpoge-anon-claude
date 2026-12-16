import P.DiophantineApplications.PlaneOcticHeights.ExpInjWithZero
import P.DiophantineApplications.PlaneOcticHeights.ArithmeticCondition

noncomputable section

namespace Arithmetic.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven Arithmetic.LevelSeven.Field Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers

namespace algebraMapAlgebraicClosure_3

theorem mapSubMapMulGt {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (u : Fin 4 → R) :
    f (planeOctic u) = planeOctic (f ∘ u) := by
  simp only [planeOctic, octicQuartic, Function.comp_apply, map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem logBound_432 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hS : S.Finite) (a : Fin 4 → F) (hF : IsSevenFullOutside S a) : countHeightOneSpectrum a ≤ count (· ∈ S) := by
  refine Arithmetic.LevelSeven.Field.equivIdentityAlgebraMap.countBound_2 _ _ hS ?_
  rintro v ⟨i, j, hj, hlt, hgt⟩
  by_contra hvImpl
  rcases hF v hvImpl j hj i with h | h
  · rw [h] at hlt; exact lt_irrefl _ hlt
  · exact absurd h (not_le.2 hgt)

end algebraMapAlgebraicClosure_3

theorem algebraMapAlgebraicClosure_3 : ArithmeticPlaneOcticCondition_6 := by
  intro hT hO F _ _ S hS a hP hF
  rcases hT F a hP with h | h
  · left
    obtain ⟨j, hj⟩ := hO _ _ h
    refine ⟨j, ?_⟩
    have e : planeOctic ((fun i => algebraMap F (AlgebraicClosure F) (a i)) ∘ pairSwap j) =
        algebraMap F (AlgebraicClosure F) (planeOctic (a ∘ pairSwap j)) := by
      rw [algebraMapAlgebraicClosure_3.mapSubMapMulGt]; rfl
    rw [e] at hj
    exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).1 hj
  · right
    have hw := algebraMapAlgebraicClosure_3.logBound_432 S hS a hF
    have h0 : (0 : ℝ) ≤ (ack 13 28 : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hw h0]

end Arithmetic.PlaneOctic
