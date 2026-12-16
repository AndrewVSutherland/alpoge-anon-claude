import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



theorem hunitNeIff : ArithmeticSmoothCurveCondition_69 := by
  intro _ _ hV X _ L _ n p s
  obtain ⟨⟨φ, hvalImpl, hunit⟩, -, -⟩ := hV X L p
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨a, ha, u, hu⟩
    refine ⟨u, fun i => ((hvalImpl _ _).1 (hu i)).1, ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    obtain ⟨h, hφ⟩ := (hvalImpl _ _).1 (hu i)
    exact ⟨i, (hunit ⟨_, h⟩).1 (by rw [hφ]; exact hi)⟩
  · rintro ⟨u, hreg, i, hi⟩
    refine ⟨fun j => φ ⟨u * s j, hreg j⟩, fun h0 => ?_, u,
      fun j => (hvalImpl _ _).2 ⟨hreg j, rfl⟩⟩
    exact (hunit ⟨_, hreg i⟩).2 hi (congrFun h0 i)
  · rintro a a' ⟨ha, u, hu⟩ ⟨ha', u', hu'⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    obtain ⟨h, hφ⟩ := (hvalImpl _ _).1 (hu i)
    have hU : IsUnitAt (p (IsLocalRing.closedPoint L)) (u * s i) :=
      (hunit ⟨_, h⟩).1 (by rw [hφ]; exact hi)
    obtain ⟨h', -⟩ := (hvalImpl _ _).1 (hu' i)
    have hw : u' * s i * (u * s i)⁻¹ ∈ localRing (p (IsLocalRing.closedPoint L)) :=
      mul_mem h' hU.2.2
    have key : ∀ j, a' j = φ ⟨_, hw⟩ * a j := by
      intro j
      obtain ⟨hj, hAevalIdentity_62⟩ := (hvalImpl _ _).1 (hu j)
      obtain ⟨hj', hHjHu⟩ := (hvalImpl _ _).1 (hu' j)
      rw [← hAevalIdentity_62, ← hHjHu, ← map_mul]
      congr 1
      apply Subtype.ext
      show u' * s j = u' * s i * (u * s i)⁻¹ * (u * s j)
      have hs : s i ≠ 0 := right_ne_zero_of_mul hU.1
      have hu0 : u ≠ 0 := left_ne_zero_of_mul hU.1
      field_simp
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ha'
    have hl : φ ⟨_, hw⟩ ≠ 0 := fun h0 => hj (by rw [key j, h0, zero_mul]; rfl)
    exact ⟨Units.mk0 _ hl, funext fun j => by simp [key j]⟩

end Arithmetic.SmoothCurve.NodalFamilyLemmas
