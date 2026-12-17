import P.ArithmeticVariants.GrowthSteps.ClsPrimesCondition

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_4
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open Arithmetic.RelativeForm (EtalePointTangentFrames heightImpl MatrixCardCondition_2 SubMatrixLowRelEqCases)
open AbcStatement (ht)
open Fintype (card)
open Arithmetic.Variants.Toolkit.ParameterDependence.NumberFieldCardCondition_3 Arithmetic.Variants.Toolkit.ParameterDependence.NumberFieldCardCondition_3.UniformlyEncardCondition_2

private theorem quotOfSize_24 {τ τ' K : Type} [CommRing K] {g : ℕ} {w : τ → K} (f : τ' → τ) {v : K}
    (h : QuotOfSize g (w ∘ f) v) : QuotOfSize g w v := by
  obtain ⟨p, q, hp, hq, hNeInProof, heq⟩ := h
  refine ⟨rename f p, rename f q, MvPolynomialBoundedDegreeCondition.boundedDegreeRename hp f, MvPolynomialBoundedDegreeCondition.boundedDegreeRename hq f, ?_, ?_⟩
  · rwa [aeval_rename]
  · rwa [aeval_rename, aeval_rename]

theorem hstepHcoord (h₁ : CharZeroElimCondition) (h₂ : NumberFieldMatrixCondition_34) : NumberFieldMatrixCondition_47 := by
  intro a G G' hstepImpl F γ σ _ _ _ _ _ r g 𝓛 c₀ x V A ha isIntegralInProof_181 ρ hρ 𝒮 c t ϑ Λ₀ Λ htx hLogLeZ hRestrictScalarsEqBy hΛ hc hreg hcoord hq hstepHcoord_2
    z' hz' hspanImpl hzHspan_2
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hsize := cardLePow hstepImpl g (card γ) (card σ) r 𝓛.s hLogLeZ.1 hs ha
  refine ⟨γ ⊕ (Fin (card σ) × γ), inferInstance, Sum.elim c fun p => z' p.1 p.2, card σ,
    fun b l => x l * 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (z' b) 0) l, ?_, ?_, le_rfl, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact hsize.2
  · rintro (k | ⟨b, k⟩)
    · exact hc k
    · exact (hz' b k).trans hΛ
  · intro b l
    set w : (γ ⊕ Fin (card σ) × γ) ⊕ (σ ⊕ Fin r) → F := Sum.elim (Sum.elim c fun p => z' p.1 p.2) x with hw
    have hφ : w ∘ Sum.elim (fun k => .inl (.inl k)) (fun j => .inr (.inl (𝓛.e j))) = Sum.elim c t := by
      funext k
      rcases k with k | j
      · rfl
      · simp [hw, htx]
    have hValuePos_4 : QuotOfSize (G g) w ϑ := by
      refine quotOfSize_24 (Sum.map Sum.inl id) ?_
      convert hq using 2
      funext k
      rcases k with k | j <;> rfl
    have hm := h₁ F γ σ _ 𝓛.s r 𝒮 c t ϑ (z' b) l w (G g) _ hφ (fun k => .inl (.inr (b, k))) rfl (.inr l)
      hLogLeZ.2.1 hLogLeZ.2.2.1 (hLogLeZ.2.2.2.1 l) hValuePos_4 hreg
    exact quotOfSize hsize.1 hm
  · refine h₂ F γ σ r 𝓛 c₀ x V A isIntegralInProof_181 ρ hρ 𝒮 c t ϑ htx hcoord hstepHcoord_2 z' Λ (hRestrictScalarsEqBy.trans hΛ) hspanImpl fun b => ?_
    refine ⟨(hzHspan_2 b).1, fun I v hI hvImpl l => ⟨((hzHspan_2 b).2 I v hI hvImpl l).1, fun w hw => ?_⟩⟩
    exact (((hzHspan_2 b).2 I v hI hvImpl l).2 w hw).trans (Real.exp_le_exp.mpr hΛ)

end Arithmetic.Variants.PointsImpl.HeightTransferCondition_4
