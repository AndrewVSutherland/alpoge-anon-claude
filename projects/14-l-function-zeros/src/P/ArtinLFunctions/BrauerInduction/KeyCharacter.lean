module

public import P.ArtinLFunctions.BrauerInduction.SubgroupConditionCharacter
public import P.ArtinLFunctions.BrauerInduction.CharacterIdentity2
public import P.ArtinLFunctions.BrauerInduction.RangeEqTop

@[expose] public section

namespace ArtinLSeries

open scoped Classical

open Module


theorem keyCharacter : FiniteDimensionalRepresentation_5 := by
  intro G _ _ V _ _ _ ρ
  obtain ⟨ι, _, H, a, hq, h1⟩ := sumEqOne_5 G
  have key : ∀ g, ρ.character g =
      ∑ i ∈ Finset.univ, (a i : ℂ) * subtypeToMonoidHom (H i) (fun h => ρ.character (h : G)) g := by
    intro g
    calc ρ.character g = ρ.character g * ∑ i, (a i : ℂ) * artinLSeries_3 (H i) 1 g := by
          rw [h1 g, mul_one]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← characterIdentity]
          ring
  have hc : SubgroupCondition_5 ρ.character := by
    have : SubgroupCondition_5 (fun g =>
        ∑ i ∈ Finset.univ, (a i : ℂ) * subtypeToMonoidHom (H i) (fun h => ρ.character (h : G)) g) := by
      refine SubgroupCondition_5.subgroupConditionGtSum _ _ fun i _ => SubgroupCondition_5.castMatrix_2 _ (SubgroupCondition_5.subtypeToMonoidHom (H i) ?_)
      exact subgroupConditionCharacter (hq i) (ρ.comp (H i).subtype)
    convert this using 1
    funext g
    exact key g
  exact hc

end ArtinLSeries
