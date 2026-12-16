module
public import P.ThetaIntegralModels.UniformCechExactness.ArithmeticAbelianHeightsCondition

@[expose] public section

universe u

namespace Arithmetic.AbelianHeights.UniformCechExactness

open RankTwistDiffVertexData

private lemma arithmeticAbelianHeights_199 {ι B : Type*} [CommRing B] (J : Finset ι) :
    RenamingDisjointCondition J (0 : addMonoidAlgebra_2 ι B) := by
  simp [RenamingDisjointCondition]

private lemma arithmeticAbelianHeights_192 {ι B : Type*} [Fintype ι] [CommRing B] (m : ℤ) :
    CoeffSupportCondition_2 m (0 : addMonoidAlgebra_2 ι B) := by
  simp [CoeffSupportCondition_2]

theorem hliftCard : ArithmeticAbelianHeightsCondition_299.{u} := by
  intro hvImpl ι B _ _ _ C j n m e he hhom
  classical
  have hlift := fun J => hvImpl ι B C j J m (e J) (he.renamingZIdentity J) (hhom J)
  refine ⟨fun J => if J.card = n then (hlift J).choose else 0, ⟨fun J hJImpl => ?_, fun J l => ?_⟩,
    fun J l => ?_, funext fun J => ?_⟩
  · by_contra h
    exact hJImpl (by simp [h])
  · split_ifs
    · exact (hlift J).choose_spec.1 l
    · exact arithmeticAbelianHeights_199 J
  · dsimp only
    split_ifs
    · exact (hlift J).choose_spec.2.1 l
    · exact arithmeticAbelianHeights_192 _
  · by_cases h : J.card = n
    · simp only [rankInProof_2, h, reduceIte]
      exact (hlift J).choose_spec.2.2
    · have he0 : e J = 0 := by
        by_contra h0
        exact h (he.card_eq J h0)
      simp [rankInProof_2, h, he0]

end Arithmetic.AbelianHeights.UniformCechExactness
