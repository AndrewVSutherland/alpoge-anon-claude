module
public import P.EffectiveHeightBounds.WittMinpolySplitting.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

theorem dependentEqn_5 : ArithmeticAbelianHeightsCondition_403 := by
  intro hvan hexpImpl hdegImpl ι _ _ V
  obtain ⟨T, p₁, hT⟩ := hexpImpl ι V.dependent V.eqn V.Δ
  obtain ⟨C, p₂, hC⟩ := hdegImpl ι V.dependent V.eqn
  refine ⟨T, C + T * V.Δ.totalDegree, max p₁ p₂, fun p _ hp K _ _ f hf => ?_⟩
  have hmem := hT p (lt_of_le_of_lt (le_max_left _ _) hp) K f (hvan ι V K f hf)
  obtain ⟨c, hFinrankIntermediateField, hc⟩ := hC p (lt_of_le_of_lt (le_max_right _ _) hp) K _ hmem
  refine ⟨c, fun i => ?_, hc⟩
  have h1 : (map (Int.castRingHom K) V.Δ ^ T * f).totalDegree ≤
      T * V.Δ.totalDegree + f.totalDegree := by
    refine (totalDegree_mul _ _).trans (Nat.add_le_add_right ?_ _)
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
    exact Finset.sup_mono (support_map_subset _ _)
  have := hFinrankIntermediateField i
  omega

end Arithmetic.AbelianHeights
