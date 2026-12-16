module
public import P.ThetaNullHeights.SizedThetaPresentations.ConeLift
public import P.ThetaNullHeights.GradedReductionModels.PrimrecCone
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open Arithmetic.V.EffectiveForm

theorem powBoundInProof_1317 (g : ℕ) : arithmeticAbelianHeights_2 g ≤ (g + 2) ^ 2 := by
  unfold arithmeticAbelianHeights_2
  have h := Nat.div_le_self (g * (g + 1)) 2
  nlinarith

theorem addBound_712 {G : ℕ → ℕ} (hG : ValuationCondition G) (g M : ℕ) : arithmeticAbelianHeights_2 g ≤ G (g + M) := by
  refine (powBoundInProof_1317 g).trans ((Nat.pow_le_pow_left (by omega : g + 2 ≤ g + M + 2) 2).trans ?_)
  exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)

theorem hstInProof {𝒞 : Cone} {s s' : ℕ} (hs : s ≤ s') (h : 𝒞.CardEqnCondition s) : 𝒞.CardEqnCondition s' := by
  obtain ⟨rangeEqTop, q, hI, hc, submoduleSpanInProof_54, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, hConeMemRange⟩ := h
  have hz : ((s : ℤ)) ≤ s' := by exact_mod_cast hs
  refine ⟨rangeEqTop, q, hI, hc.trans hs, fun G hG => ⟨(submoduleSpanInProof_54 G hG).1.trans hs, fun a => ((submoduleSpanInProof_54 G hG).2 a).trans hz⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hs, fun k => ⟨((hq y).2.2.2 k).1.trans hs,
      fun a => (((hq y).2.2.2 k).2 a).trans hz⟩⟩, hθ.trans hs, hη.trans hs, hΦ.trans hs, hA.trans hs,
    fun y => (hwt y).trans hs, hk.trans hs, fun f => ⟨(hW f).1.trans hs, fun a => ((hW f).2 a).trans hz⟩,
    fun α => ⟨(hΔ α).1.trans hs, fun a => ((hΔ α).2 a).trans hz⟩,
    fun α i => ⟨(hConeMemRange α i).1.trans hs, fun a => ((hConeMemRange α i).2 a).trans hz⟩⟩

theorem hGGHpres : LiftConeConditionCondition_4 := by
  intro computableInProof_145 M₁ M₂ G G' hGG' hL hR hfunImpl hpres hcone hsecImpl g hg
  have filterInProof_55 : ValuationCondition G := hGG'.1
  refine ⟨Nat.mul_pos (hL g hg).1 (hR g).1, fun M hM hdvd => ?_⟩
  have hlev : ArithmeticAbelianHeightsCondition_13 g M := (hL g hg).2 M hM ((Dvd.intro _ rfl).trans hdvd)
  have hrel : MatrixSiegelCondition_26 g M (G (g + M)) := (hR g).2 M hM ((Dvd.intro_left _ rfl).trans hdvd)
  have h0 : g + M ≤ G (g + M) := (ValuationCondition.valuationStrictBound_2 filterInProof_55 _).le
  have hAevalIdentity_14 := hfunImpl g M (G (g + M)) hlev h0 hrel
  obtain ⟨P, hP⟩ := hpres g M (G (G (g + M))) hlev (h0.trans (ValuationCondition.valuationStrictBound_2 filterInProof_55 _).le) hAevalIdentity_14
  obtain ⟨T, hT⟩ := hcone g M _ P hlev hP
  obtain ⟨b, hb, hS⟩ := hsecImpl g M _ T hlev hT
  obtain ⟨𝒞, hθ, hsize, hS'⟩ := computableInProof_145 g M _ T _ b (G^[5] (g + M)) hT (ValuationCondition.valuationStrictBound_2 filterInProof_55 _).le hS
  have hPowEqHsize : 𝒞.CardEqnCondition (2 ^ (G^[4] (g + M) + arithmeticAbelianHeights_2 g)) := hsize
  have hB : ∀ {i x : ℕ}, x ≤ G^[i] (g + M) → i ≤ 99 → x ≤ G' (g + M) := fun hx hi => hGG'.le hx hi
  have hf : arithmeticAbelianHeights_2 g ≤ G^[4] (g + M) := filterInProof_55.up (i := 1) (addBound_712 filterInProof_55 g M) (by norm_num)
  have hsum : G^[4] (g + M) + arithmeticAbelianHeights_2 g ≤ G^[5] (g + M) := filterInProof_55.add_memInProof le_rfl hf
  have hpowImpl : 2 ^ (G^[4] (g + M) + arithmeticAbelianHeights_2 g) ≤ G^[6] (g + M) := filterInProof_55.powLeExp hsum
  have hsq : 2 ^ (G^[4] (g + M) + arithmeticAbelianHeights_2 g) * 2 ^ (G^[4] (g + M) + arithmeticAbelianHeights_2 g) ≤ G^[7] (g + M) :=
    filterInProof_55.mulLeMax hpowImpl hpowImpl
  have hb' : b ≤ G' (g + M) := hB (i := 5) hb (by norm_num)
  have hp : G^[5] (g + M) ≤ G' (g + M) := hB le_rfl (by norm_num)
  have hc := hB hsq (by norm_num)
  refine ⟨𝒞, hθ, hstInProof (hB hpowImpl (by norm_num)) hPowEqHsize, ?_⟩
  refine Arithmetic.AbelianHeights.ExplicitInequalitiesImpl.hpTransLt (fun _ => ?_) (Arithmetic.AbelianHeights.ExplicitInequalitiesImpl.coneConditionMax 𝒞 g _ b (G' (g + M)) _ _
    hS' (Arithmetic.AbelianHeights.ExplicitInequalitiesImpl.sumLeCardNsmulMulLeMulRight hPowEqHsize) hb' (.inr (.inr (Arithmetic.AbelianHeights.ExplicitInequalitiesImpl.gLtMul (by omega)))))
  unfold Arithmetic.AbelianHeights.ExplicitInequalitiesImpl.maxInProof_11
  omega

end Arithmetic.AbelianHeights.SizedThetaPresentations
