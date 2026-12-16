module
public import P.VarietiesOverNumberFields.PlacesAndVarieties.SumLeFinrank
public import P.VarietiesOverNumberFields.PlacesAndVarieties.PowLeLog

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties
open AbcStatement NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl

open Arithmetic.ExplicitHeights.LiftLangCondition in
private theorem finrankFinrankPos_45 (hPL : NumberFieldPlaceCondition) {G G' : ℕ → ℕ} (hL : Lift G G') (hS : SizeCalculus.ModelCondition G)
    (hC : CharZeroAlgebraicIndependent G) (hF : mvPolynomialMatrix.PairCardCondition_2 G) : ArithmeticCondition_139 G' := by
  intro g P T hP hD F _ _ z hz
  have hG := hL.1
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  obtain ⟨hcard, hg1, hdle, h7, hLeAddLeftIdentity_3, hfin⟩ := LiftLangConditionCondition.powLeLog_3 hL g (finrank ℚ F) hd
  obtain ⟨hfinite, hNcardEqBy⟩ := LiftLangConditionCondition.framesLePow hG hC hP
  let : Fintype (LiftLangConditionCondition.frames g P T) := hfinite.fintype
  have hgg : g ≤ G^[2] (g + finrank ℚ F) := by have := hG.valuationStrictBound_2 (g + 1); omega
  have hcardB : Fintype.card (LiftLangConditionCondition.frames g P T) ≤ G^[2] (g + finrank ℚ F) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hNcardEqBy.trans hcard
  obtain ⟨𝒢, h𝒢, hmainImpl⟩ := hF (G^[2] (g + finrank ℚ F)) P T (LiftLangConditionCondition.frames g P T) (fun β => β.1)
    (boundedDegree_9 hgg hP) hD hcardB
    (fun β i => quotOfSize hg1 (LiftLangConditionCondition.quotOfSize_9 hS hP (β.2.1 i))) (fun β => β.2.2)
  have leMaxRight : AlgOfSizeCondition (G' (g + finrank ℚ F)) (P.x ∘ T) z := hz
  rcases hmainImpl F z hdle (fun f hf => leMaxRight f (algOfSize hLeAddLeftIdentity_3 (h𝒢.2 f hf))) with hE | hR
  · exact Or.inl (exceptionalInProof hLeAddLeftIdentity_3 hE)
  · refine Or.inr fun ℓ hℓ h => ?_
    have hKeyIdentity_5 : AlgOfSizeCondition (G^[7] (g + 1)) (P.x ∘ T) z := fun f hf => leMaxRight f (algOfSize h7 hf)
    have key := LiftLangConditionCondition.sumLeFinrank hPL hG hS hC hP hD z hKeyIdentity_5 _ (fun a b => hR a b) ℓ hℓ h
    have hH := logHeight_nonneg (fun i => z.val (P.x i))
    have hdivImpl : 1 / ((G^[2] (g + finrank ℚ F) : ℕ) + 1 : ℝ) ≤ 1 / ((g : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hgg 1)
    have hmul := mul_le_mul_of_nonneg_right hdivImpl hH
    change ∑ᶠ w, ℓ w ≤ 1 / (g + 1) * logHeight (fun i => z.val (P.x i)) + (Real.log |(discr F : ℝ)| + G' (g + finrank ℚ F))
    linarith

open Arithmetic.ExplicitHeights.LiftLangCondition in
private theorem hcardFinrank_2 (hPL : NumberFieldPlaceCondition) {G G' : ℕ → ℕ} (hL : Lift G G') (hS : SizeCalculus.ModelCondition G)
    (hC : CharZeroAlgebraicIndependent G) (hF : HeightBounds.PairCardCondition G) : ArithmeticCondition_187 G' := by
  intro g P T hP hD F _ _ z hz
  have hG := hL.1
  obtain ⟨hcard, hg1, h7, hLeAddLeftIdentity_3, hfin⟩ := LiftLangConditionCondition.powLeLog_2 hL g (finrank ℚ F)
  obtain ⟨hfinite, hNcardEqBy⟩ := LiftLangConditionCondition.framesLePow hG hC hP
  let : Fintype (LiftLangConditionCondition.frames g P T) := hfinite.fintype
  have hgg : g ≤ G^[2] (g + 1) := by have := hG.valuationStrictBound_2 (g + 1); omega
  have hcardB : Fintype.card (LiftLangConditionCondition.frames g P T) ≤ G^[2] (g + 1) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hNcardEqBy.trans hcard
  obtain ⟨𝒢, h𝒢, hmainImpl⟩ := hF (G^[2] (g + 1)) P T (LiftLangConditionCondition.frames g P T) (fun β => β.1)
    (boundedDegree_9 hgg hP) hD hcardB
    (fun β i => quotOfSize hg1 (LiftLangConditionCondition.quotOfSize_9 hS hP (β.2.1 i))) (fun β => β.2.2)
  have leMaxRight : AlgOfSizeCondition (G' g) (P.x ∘ T) z := hz
  rcases hmainImpl F z (fun f hf => leMaxRight f (algOfSize hLeAddLeftIdentity_3 (h𝒢.2 f hf))) with hE | hR
  · exact Or.inl (exceptionalInProof hLeAddLeftIdentity_3 hE)
  · refine Or.inr fun ℓ hℓ h => ?_
    have hKeyIdentity_5 : AlgOfSizeCondition (G^[7] (g + 1)) (P.x ∘ T) z := fun f hf => leMaxRight f (algOfSize h7 hf)
    have key := LiftLangConditionCondition.sumLeFinrank hPL hG hS hC hP hD z hKeyIdentity_5 _ (fun a b => hR a b) ℓ hℓ h
    have hH := logHeight_nonneg (fun i => z.val (P.x i))
    have hdivImpl : 1 / ((G^[2] (g + 1) : ℕ) + 1 : ℝ) ≤ 1 / ((g : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hgg 1)
    have hmul := mul_le_mul_of_nonneg_right hdivImpl hH
    have hL0Impl := logNonneg F
    have differentiableOnEqExp : 0 ≤ Real.log (g.factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero g))
    have h1 := mul_le_mul_of_nonneg_right hfin (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have h2 : 0 ≤ 2 * (finrank ℚ F : ℝ) * Real.log (g.factorial : ℝ) * Real.log |(discr F : ℝ)| := by positivity
    change ∑ᶠ w, ℓ w ≤ 1 / (g + 1) * logHeight (fun i => z.val (P.x i)) +
      G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
    nlinarith

theorem hcardFinrank : LiftLangConditionCondition := fun hPL _ _ hL hS hC =>
  ⟨finrankFinrankPos_45 hPL hL hS hC, hcardFinrank_2 hPL hL hS hC⟩

end Arithmetic.CompleteVarieties
