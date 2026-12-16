module
public import P.EffectiveVojtaInequality.UltrafilterFrames.StrictLimit

@[expose] public section

noncomputable section
namespace Arithmetic.V.SpaceAnalyticAtCondition

variable {M : Type} [Field M] [CharZero M] {O : ValuationSubring M}

theorem StrictDerivationCondition.trans {K₀ K₁ K₂ : IntermediateField ℚ M} (h₀₁ : StrictDerivationCondition O K₀ K₁) (h₁₂ : StrictDerivationCondition O K₁ K₂)
    (hle : K₀ ≤ K₁) : StrictDerivationCondition O K₀ K₂ := by
  intro Ξ powerSeriesCoeff_13
  obtain ⟨fixInProof_5, hStrict_2, h₁⟩ := h₁₂ Ξ powerSeriesCoeff_13
  obtain ⟨finiteSet_2, hInlConditionDistinct, h₀⟩ := h₀₁ fixInProof_5 hStrict_2
  refine ⟨finiteSet_2, hInlConditionDistinct, fun strict D hD => ?_⟩
  obtain ⟨D₁, hPowBound_73, hb₁⟩ := h₀ strict D hD
  obtain ⟨D₂, hPowBound_75, hb₂⟩ := h₁ strict D₁ hb₁
  exact ⟨D₂, fun x hx => (hPowBound_75 x (hle hx)).trans (hPowBound_73 x hx), hb₂⟩

def intermediateFieldInProof_56 (K : IntermediateField ℚ M) : IntermediateField ℚ M :=
  (algebraicClosure K M).restrictScalars ℚ

theorem intermediateFieldIffIsAlgebraic_3 {K : IntermediateField ℚ M} {x : M} : x ∈ intermediateFieldInProof_56 K ↔ IsAlgebraic K x := by
  rw [intermediateFieldInProof_56, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

theorem kLeIntermediateField (K : IntermediateField ℚ M) : K ≤ intermediateFieldInProof_56 K := fun x hx =>
  intermediateFieldIffIsAlgebraic_3.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : K))

theorem isAlgClosedIntermediateField [IsAlgClosed M] (K : IntermediateField ℚ M) : IsAlgClosed (intermediateFieldInProof_56 K) :=
  (IsAlgClosure.isAlgClosed (R := K) : IsAlgClosed (algebraicClosure K M))

theorem intermediateFieldInProof_87 [IsAlgClosed M] (alg : CharZeroIsAlgClosedCondition_13) (algebraicClosureInProof_19 : ∀ q : ℚ, (q : M) ∈ O)
    (K : IntermediateField ℚ M) : StrictDerivationCondition O K (intermediateFieldInProof_56 K) := by
  classical
  intro Ξ powerSeriesCoeff_13
  choose! finiteSet_2 hInlConditionDistinct h using fun x (hx : x ∈ Ξ) => alg M O algebraicClosureInProof_19 K x (intermediateFieldIffIsAlgebraic_3.1 (powerSeriesCoeff_13 x hx))
  refine ⟨Ξ.biUnion finiteSet_2, fun g hg => ?_, fun strict D hD => ⟨D, fun _ _ => rfl, fun x hx =>
    h x hx strict D fun g hg => hD g (Finset.mem_biUnion.2 ⟨x, hx, hg⟩)⟩⟩
  obtain ⟨x, hx, hg⟩ := Finset.mem_biUnion.1 hg
  exact hInlConditionDistinct x hx g hg

theorem algSimple : ArithmeticCondition_415 := by
  intro alg simple M _ _ _ O algebraicClosureInProof_19 K₀
  classical
  have key : ∀ s : Finset M, ∃ L : IntermediateField ℚ M,
      K₀ ≤ L ∧ IsAlgClosed L ∧ (∀ x ∈ s, x ∈ L) ∧ StrictDerivationCondition O K₀ L := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · exact ⟨intermediateFieldInProof_56 K₀, kLeIntermediateField K₀, isAlgClosedIntermediateField K₀, by simp,
        intermediateFieldInProof_87 alg algebraicClosureInProof_19 K₀⟩
    · intro x s _ ih
      obtain ⟨L, hKL, hL, hs, fIdentity⟩ := ih
      have hCardinalIdentity_2 : L ≤ L ⊔ IntermediateField.adjoin ℚ {x} := le_sup_left
      have hx : x ∈ L ⊔ IntermediateField.adjoin ℚ {x} :=
        (le_sup_right : IntermediateField.adjoin ℚ {x} ≤ L ⊔ _) (IntermediateField.mem_adjoin_simple_self ℚ x)
      refine ⟨intermediateFieldInProof_56 (L ⊔ IntermediateField.adjoin ℚ {x}),
        hKL.trans (hCardinalIdentity_2.trans (kLeIntermediateField _)), isAlgClosedIntermediateField _, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact kLeIntermediateField _ hx
        · exact kLeIntermediateField _ (hCardinalIdentity_2 (hs y hy))
      · exact (fIdentity.trans (simple M O L hL x) hKL).trans (intermediateFieldInProof_87 alg algebraicClosureInProof_19 _) (hKL.trans hCardinalIdentity_2)
  intro Ξ _
  obtain ⟨L, -, -, hs, fIdentity⟩ := key Ξ
  exact fIdentity Ξ hs

end Arithmetic.V.SpaceAnalyticAtCondition
