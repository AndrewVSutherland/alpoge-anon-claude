import P.ArithmeticVariants.GrowthSteps.ClsPrimesCondition

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_4
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open Fintype (card)

namespace HeightTransferNumberFieldCondition

theorem exceptionalInProof_11 {F Ω ι : Type} [Field F] [Field Ω] [Algebra F Ω] {e : ℕ} {t : ι → F}
    (h : Exceptional e (algebraMap F Ω ∘ t)) : Exceptional e t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, (algebraMap F Ω).injective ?_⟩
  rw [map_zero, ← aeval_algebraMap_apply]
  exact hz

theorem renameIffInl {γ β ι κ Ω : Type} [Field Ω] (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ ⊕ β → Ω) :
    PolynomialElimination.AevalElimCondition (fun i => rename (Sum.map Sum.inl id) (Y i)) c ↔ PolynomialElimination.AevalElimCondition Y (c ∘ Sum.inl) := by
  unfold PolynomialElimination.AevalElimCondition
  simp only [aeval_rename, Sum.elim_comp_map, Function.comp_id]

end HeightTransferNumberFieldCondition

open HeightTransferNumberFieldCondition in
theorem hstepHadmissible_2 : HeightTransferNumberFieldCondition := by
  intro hT a G G' hstepImpl hAevalNeZero_5 hadmissible F γ σ ι κ _ _ _ _ _ _ _ s r g e 𝒮 ρ c ϑ x Y ha hLogLeZ hvalImpl hreg hcoord hι hYbEqLam hW
  have hG : ∀ b, b + 2 ≤ G b := Arithmetic.Variants.Toolkit.ParameterDependence.NumberFieldCardCondition_3.addBound_4 hstepImpl.1
  have h2 : G (G g) ≤ G (G (G g)) := (Nat.le_add_right _ 2).trans (hG _)
  obtain ⟨κ', _, V', hHVHadmissible, hV'⟩ := hadmissible γ σ s r (G g) 𝒮 ρ e ha hLogLeZ
  have measurableInProof_42 : card (γ ⊕ Bool) ≤ G (G (G g)) := by
    have := hLogLeZ.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG (G g)
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ κ' (G (G (G g))) (G (G (G g))) V'
    (fun i => rename (Sum.map Sum.inl id) (Y i)) measurableInProof_42 hι
    (fun i => MvPolynomialBoundedDegreeCondition.boundedDegree h2 (hHVHadmissible i))
    (fun i => MvPolynomialBoundedDegreeCondition.boundedDegreeRename (hYbEqLam i) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, hIdealEqBy_3, hcoImpl⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, germInProof_16, hw⟩ := hAevalNeZero_5 γ σ Ω s r (G g) 𝒮 ρ e (c' ∘ Sum.inl) (t' ∘ e) (c' (.inr true))
        ha hLogLeZ hvalid hIdealEqBy_3 (by rw [hcoImpl]; exact hind)
      exact (renameIffInl Y c').2 (hW Ω (c' ∘ Sum.inl) z q t₀ germInProof_16 hw))
  obtain ⟨y₀, hy₀⟩ := (hV' F (x ∘ Sum.inl) c ϑ).2 ⟨hvalImpl, hreg, by
    show 𝒮.coordImpl c (fun i => x (.inl (e i))) ϑ ∘ Sum.inl = x ∘ Sum.inl
    rw [hcoord]⟩
  suffices h : ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra F Ω],
      Exceptional (2 ^ G' g) (x ∘ Sum.inl) ∨ PolynomialElimination.AevalElimCondition Y (algebraMap F Ω ∘ c) from
    h (AlgebraicClosure F)
  intro Ω _ _ _ _
  have hzeroImpl : ∀ i, aeval (Sum.elim (algebraMap F Ω ∘ (x ∘ Sum.inl))
      (algebraMap F Ω ∘ Sum.elim c fun b => cond b ϑ y₀)) (V' i) = 0 := by
    intro i
    rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]
  rcases hT' Ω _ _ hzeroImpl with hexc | aevalElim_16
  · have hF := exceptionalInProof_11 hexc
    have hle := Arithmetic.Variants.Toolkit.ParameterDependence.NumberFieldCardCondition_3.powBoundInProof_506 hstepImpl g
    exact Or.inl (Arithmetic.Variants.Toolkit.ParameterDependence.NumberFieldCardCondition_3.exceptionalInProof hle hF)
  · have hY := (renameIffInl Y _).1 aevalElim_16
    rw [Function.comp_assoc, Sum.elim_comp_inl] at hY
    exact Or.inr hY

end Arithmetic.Variants.PointsImpl.HeightTransferCondition_4
