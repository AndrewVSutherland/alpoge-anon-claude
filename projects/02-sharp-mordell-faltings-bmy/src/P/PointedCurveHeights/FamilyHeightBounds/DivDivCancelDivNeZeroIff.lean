import P.PointedCurveHeights.FamilyHeightBounds.RestrictAtlas

namespace Arithmetic.SmoothCurve.FamilyHeightBounds
open CategoryTheory AlgebraicGeometry NodalFamilyLemmas NodalFamily Filter

namespace filterUpwardsMemNhds
variable {X : Scheme.{0}} [IsIntegral X] {y : X} {f g : X.functionField}

theorem evalLePow (h : IsUnitAt y f) (h' : IsUnitAt y g) : IsUnitAt y (f / g) :=
  ⟨div_ne_zero h.1 h'.1, by rw [div_eq_mul_inv]; exact mul_mem h.2.1 h'.2.2,
    by rw [inv_div, div_eq_mul_inv]; exact mul_mem h'.2.1 h.2.2⟩

theorem mul (h : IsUnitAt y f) (h' : IsUnitAt y g) : IsUnitAt y (f * g) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

end filterUpwardsMemNhds
open filterUpwardsMemNhds

theorem filterUpwardsMemNhds : ArithmeticSmoothCurveCondition_32 := by
  intro b Φ
  have l := b.restrictInProof_2 Φ.X
  have co : ArithmeticConeCondition Φ.f := fun y => by
    obtain ⟨U, h, a, m, -, u⟩ := Φ.equation y
    filter_upwards [U.1.2.mem_nhds m, (l.1 _).2.1.mem_nhds (u y m)] with z hz e
    have := evalLePow (u z hz) e
    rwa [div_div_div_cancel_left' _ _ (div_ne_zero_iff.1 (u y m).1).1] at this
  refine ⟨co, fun y => ?_, fun y => ?_⟩
  · filter_upwards [co y, (b.restrictInProof_4 Φ.toNodalFamily y).2.1] with z e e'
    have := evalLePow e' e
    rwa [div_div_div_comm] at this
  obtain ⟨U, h, a, m, k, u⟩ := Φ.equation y
  obtain ⟨n, n'⟩ := div_ne_zero_iff.1 (u y m).1
  obtain ⟨r, r'⟩ := l.2.2 U h a y m
  refine ⟨?_, ?_⟩
  · have := mul_mem r (u y m).2.2
    rwa [← div_eq_mul_inv, div_div_cancel₀ n] at this
  · have s : y ∈ Set.range Φ.z ↔ y ∉ Φ.X.basicOpen a := by
      rw [← Φ.z.isClosedEmbedding.isClosed_range.closure_eq, ← Φ.z.support_ker, SetLike.mem_coe,
        Scheme.IdealSheafData.mem_support_iff_of_mem m, k, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton]
      rfl
    rw [s, not_not, ← r']
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := mul (u y m) e
      rwa [div_mul_cancel₀ _ n'] at this
    · have := evalLePow e (u y m)
      rwa [div_div_cancel₀ n] at this

end Arithmetic.SmoothCurve.FamilyHeightBounds
