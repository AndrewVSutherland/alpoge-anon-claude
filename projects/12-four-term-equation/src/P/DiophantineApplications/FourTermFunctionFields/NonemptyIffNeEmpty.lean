import P.DiophantineApplications.FourTermFunctionFields.Lam

noncomputable section

namespace Arithmetic.LevelSeven

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv

theorem nonemptyIffNeEmpty : PermConditionValConditionCondition := by
  intro hP hL hA hT h0 h1 K F _ _ _ _ _ D u hs hu B hB C
  obtain ⟨⟨I, hI⟩, hdivImpl⟩ := hP K F D u hs hu B hB C
  have hI0 : I = ∅ := by
    by_contra hNeInProof
    obtain ⟨σ, x, hm, hlt, aMemB⟩ :=
      hL K F D u hs hu B hB C I (Set.nonempty_iff_ne_empty.2 hNeInProof) hI
    rcases aMemB with rfl | rfl
    · exact hA K F D u hs hu B hB C hI σ x hm hlt
    · exact hT K F D u hs hu B hB C σ x hI hm hlt
  subst hI0
  refine ⟨hI, ?_⟩
  rcases hdivImpl with hd | hq
  · have hPowEqLeSelfPow_33 : IsHomogeneousEvalCondition_2 (fun _ => 7) := by
      refine ⟨fun _ => ⟨3, rfl⟩, ?_, fun σ => Or.inl ?_⟩
      · simp
        norm_num
      · simp [Nat.lcm_self]
        norm_num
    by_cases hz : ∃ x, ¬ NonnegativeMaxNonnegativeCondition D (C.S x).finsuppStrictBound u
    · exact absurd hd (h0 K F D u hs hu B hB C hI hz _ hPowEqLeSelfPow_33)
    · push Not at hz
      exact absurd hd (h1 K F D u hs hu B hB C hI hz _ hPowEqLeSelfPow_33)
  · exact hq

end Arithmetic.LevelSeven
