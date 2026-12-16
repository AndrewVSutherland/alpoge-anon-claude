module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.ConstEqAeval
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AevalConditionStrictBound

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Module MvPolynomial Arithmetic.V.EffectiveForm


open GCondition in
theorem gCondition_10 : GCondition := by
  intro hAC hIS G G' hJImpl hT hRS hFPImpl hSW conjInProof S g θ hS K₀ _ _ _ _ Z finiteIndexInProof_14 ζ T₀ hZImpl hZu Ω C _ _ _ _ _ _ _ _ _ _ _ _ _ P o ξ Γ
  classical
  obtain ⟨q, hqb, hAevalNeZero_7, htrImpl⟩ :=
    aevalConditionStrictBound hAC hIS hJImpl hT hRS hFPImpl hSW S g θ hS K₀ Z finiteIndexInProof_14 ζ T₀ hZImpl hZu Ω C P o ξ Γ
  have hidImpl : id ≤ G := fun x => bBound_2 hJImpl.1 x
  have hg3 : g ≤ G^[3] g := Function.monotone_iterate_of_id_le hidImpl (Nat.zero_le 3) g
  obtain ⟨N, s, spanUniv_3, hN, hs, hcov⟩ :=
    conjInProof S (G^[3] g) θ (monoHp hg3 hS) K₀ Z finiteIndexInProof_14 ζ T₀ (monoInProof_20 hg3 hZImpl) hZu q hqb hAevalNeZero_7
  have h4 : G (G^[3] g) = G^[4] g := (Function.iterate_succ_apply' G 3 g).symm
  let J : Finset (Fin N) := Finset.univ.filter fun j =>
    ∀ τ, ∃ x, (P - S.const Ω (S.arithmeticActionImpl τ (s j))).SrcCompatAevalIffTgtData x ∧ x finiteIndexInProof_14 = 1 ∧ aeval x q ≠ 0
  have hJt := fun j : J => htrImpl (s j) (spanUniv_3 j) (hs j).1 (fun l => h4 ▸ (hs j).2 l) (Finset.mem_filter.1 j.2).2
  choose n o' y hn hAddSubgroupDistinct hy hyS hyDImpl hyO using hJt
  let e := J.equivFin
  refine ⟨J.card, fun i => n (e.symm i), fun i => o' (e.symm i), fun i => y (e.symm i), ?_,
    fun i => ⟨hn _, hAddSubgroupDistinct _, hy _, hyS _, hyDImpl _⟩, fun O hE hValuationIdentity_10 => ?_⟩
  · exact (Finset.card_le_univ J).trans ((Fintype.card_fin N).le.trans (hN.trans (h4 ▸ powBoundInProof_38 hJImpl (by have := powBoundInProof_507 hJImpl.1 g; omega))))
  · obtain ⟨j, hj⟩ := constEqAeval S P ξ Γ.hasImpl O hE hValuationIdentity_10 s finiteIndexInProof_14 q hcov
    have hjJImpl : j ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun τ => by
      obtain ⟨x, h1, h2, h3, -⟩ := hj τ
      exact ⟨x, h1, h2, h3⟩⟩
    refine ⟨e ⟨j, hjJImpl⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact hyO ⟨j, hjJImpl⟩ O hE hj

end Corollaries.LogCotangent
