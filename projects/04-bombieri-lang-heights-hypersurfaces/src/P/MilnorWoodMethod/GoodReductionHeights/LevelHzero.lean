import P.MilnorWoodMethod.GoodReductionHeights.Target
import P.MilnorWoodMethod.GoodReductionHeights.SystemValuation

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Arithmetic.MilnorWood.Cone

private lemma sumIdentity_581 {Y X : Type} (π : Y → X) (S : Set X) (d : ℕ)
    (hd : ∀ x ∈ S, (π ⁻¹' {x}).encard = d) (g : X → ℝ≥0∞) :
    ∑' z : π ⁻¹' S, g (π z) = d * ∑' x : S, g x := by
  let f : π ⁻¹' S → S := fun z => ⟨π z, z.2⟩
  rw [← (Equiv.sigmaFiberEquiv f).tsum_eq, ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  have hg : ∀ z : {z // f z = x}, g (π z.1) = g x := fun z => by
    rw [show π z.1 = x.1 from congrArg Subtype.val z.2]
  simp only [Equiv.sigmaFiberEquiv_apply]
  rw [tsum_congr hg, ENNReal.tsum_const]
  congr 1
  have e : {z // f z = x} ≃ π ⁻¹' {x.1} :=
    { toFun := fun z => ⟨z.1.1, congrArg Subtype.val z.2⟩
      invFun := fun w => ⟨⟨w.1, show π w.1 ∈ S by rw [show π w.1 = x.1 from w.2]; exact x.2⟩,
        Subtype.ext (show π w.1 = x.1 from w.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [ENat.card_congr e, ← Set.encard, hd x.1 x.2]
  simp

theorem levelHzero : SubalgebraConditionCondition_9 := by
  intro h n X _ U A κ Λ _ hA f hf
  obtain ⟨hpos, hcov, hmapImpl, -⟩ := h.level X A 0
  obtain ⟨t2SpaceInProof_4, hzeroImpl, hENNRealGt⟩ := hf
  have hc := (hcov n U).2
  have hπ := hmapImpl.continuous
  have hpullImpl : f ∘ A.proj 0 ∈ (U.pull (A.proj 0)).countableLeIntermediateField (Λ ∘ A.proj 0) := by
    refine ⟨fun O σ hσ => ?_, fun z hz => hzeroImpl _ hz, ?_⟩
    · exact t2SpaceInProof_4 O (A.proj 0 ∘ σ) ⟨hσ.1, hπ.comp_continuousOn hσ.2.1, fun ξ hξ => hσ.2.2 ξ hξ⟩
    · have hm : ∫⁻ ξ, ∑' x : U.detLogIff ξ, ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ x)) < ⊤ := hENNRealGt
      have key : ∀ ξ, ∑' z : A.proj 0 ⁻¹' U.detLogIff ξ,
          ‖f (A.proj 0 z)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ (A.proj 0 z))) =
            ((A.N 0).index : ℝ≥0∞) * ∑' x : U.detLogIff ξ, ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ x)) :=
        fun ξ => sumIdentity_581 (A.proj 0) (U.detLogIff ξ) _ (fun x hx => hc x hx.1)
          (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ x)))
      show ∫⁻ ξ, ∑' z : A.proj 0 ⁻¹' U.detLogIff ξ,
        ‖f (A.proj 0 z)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ (A.proj 0 z))) < ⊤
      rw [lintegral_congr key, lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
      exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hm
  obtain ⟨-, -, C, hC⟩ := hA 0 hpullImpl
  refine ⟨t2SpaceInProof_4, hzeroImpl, C, fun x hx => ?_⟩
  obtain ⟨z, hz⟩ : (A.proj 0 ⁻¹' {x}).Nonempty := by
    rw [← Set.encard_pos, hc x hx]
    exact_mod_cast hpos
  have hz' : A.proj 0 z = x := hz
  simpa [hz'] using hC z (show A.proj 0 z ∈ U.Ω from hz' ▸ hx)

end Arithmetic.MilnorWood.Cone
