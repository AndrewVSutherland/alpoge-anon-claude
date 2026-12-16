module
public import P.ThetaIntegralModels.JacobianMinorPatches.ArithmeticAbelianHeightsCondition2

public section

namespace Arithmetic.AbelianHeights.MinorPatches

theorem injectiveDen : ArithmeticAbelianHeightsCondition_259 := by
  intro hloc R K _ _ _ g F i
  have := (hloc R K F.injective (F.den i) (F.den_ne_zero i)).1
  have htop : (1 : localizationAwayMap K (F.den i)) ∈
      Ideal.map (algebraMap R (localizationAwayMap K (F.den i))) (Ideal.span (Set.range F.minor)) := by
    have hMatrixGt : algebraMap R (localizationAwayMap K (F.den i)) ∘ F.minor = (F.denCoord i).minor :=
      funext fun E ↦ (F.hDenCoordEqAlgebraMap i E).symm
    rw [Ideal.map_span, ← Set.range_comp, hMatrixGt, (F.denCoord i).hIdealEqTop]
    exact Submodule.mem_top
  obtain ⟨⟨⟨a, ha⟩, ⟨_, m, rfl⟩⟩, hm⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (F.den i)) _).mp htop
  rw [one_mul] at hm
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (F.den i)) hm
  refine ⟨n + m, ?_⟩
  rw [pow_add, hn]
  exact Ideal.mul_mem_left _ _ ha

end Arithmetic.AbelianHeights.MinorPatches
