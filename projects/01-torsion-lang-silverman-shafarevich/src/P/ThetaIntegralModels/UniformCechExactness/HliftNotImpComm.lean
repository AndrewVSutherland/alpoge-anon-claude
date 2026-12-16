module
public import P.ThetaIntegralModels.UniformCechExactness.ArithmeticAbelianHeightsCondition

public section

universe u

namespace Arithmetic.AbelianHeights.UniformCechExactness

open RankTwistDiffVertexData

private theorem vEqDiff (hloc : RankDiffCondition.{u})
    (hlift : RankDiffCondition_2.{u})
    {ι B : Type u} [Fintype ι] [LinearOrder ι] [CommRing B] {C : RankTwistDiffVertexData ι B} {j : ℕ}
    {d₀ : ℤ} (hC : C.IteratedPreimageDiffCondition j d₀) {n : ℕ} {m : ℤ}
    {w : Finset ι → Fin (C.rank (j + 1)) → addMonoidAlgebra_2 ι B} (hn : 1 ≤ n) (hw : CardEqCardRenamingZIdentityVertex n w)
    (derivationInProof_133 : VertexCondition (C.rankInProof (j + 1) m) w) (hw0 : C.rankInProof_2 j w = 0)
    (J : Finset ι) :
    ∃ v : Fin (C.rank (j + 2)) → addMonoidAlgebra_2 ι B, (J.card ≠ n → v = 0) ∧
      (∀ l, RenamingDisjointCondition J (v l)) ∧ (∀ l, CoeffSupportCondition_2 (C.rankInProof (j + 2) m l) (v l)) ∧
      ((C.diff (j + 1)).map (mvPolynomialInProof_123 ι B)).mulVec v = w J := by
  by_cases hJImpl : J.card = n
  · obtain ⟨v, hSubmoduleIdentity_5, hvImpl⟩ := hloc ι B C j d₀ hC J (Finset.card_pos.1 (by omega)) m (w J)
      (hw.renamingZIdentity J) (derivationInProof_133 J) (congrFun hw0 J)
    obtain ⟨v', hHvHlift, hHvHlift_2, hv'⟩ := hlift ι B C (j + 1) J m v hSubmoduleIdentity_5 (hvImpl ▸ derivationInProof_133 J)
    exact ⟨v', fun h => absurd hJImpl h, hHvHlift, hHvHlift_2, hv'.trans hvImpl⟩
  · have hwJ : w J = 0 := not_imp_comm.1 (hw.card_eq J) hJImpl
    refine ⟨0, fun _ => rfl, fun l => ?_, fun l => ?_, by simp [hwJ]⟩ <;>
      simp [RenamingDisjointCondition, CoeffSupportCondition_2]

theorem hliftNotImpComm : ArithmeticAbelianHeightsCondition_288 := by
  intro hloc hlift ι B _ _ _ C j d₀ hC n m w hn hw derivationInProof_133 hw0
  choose v hv0Impl hSubmoduleIdentity_5 hDegIdentity_2 hvImpl using vEqDiff hloc hlift hC hn hw derivationInProof_133 hw0
  exact ⟨v, ⟨fun J hJImpl => not_imp_comm.1 (hv0Impl J) hJImpl, hSubmoduleIdentity_5⟩, hDegIdentity_2, funext hvImpl⟩

end Arithmetic.AbelianHeights.UniformCechExactness
