module
public import P.BombieriLangHeights.IdealSheafHeights.ExplicitInequalities
public import P.BombieriLangHeights.ExplicitHeights.Hframe
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.CharZeroIntermediateFieldCondition_4
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open Arithmetic.ExplicitHeights Arithmetic.ExplicitHeights.PairConditionValuationCondition

namespace EffectiveCaseTorsionCondition

variable {G L G' : ℕ → ℕ}

theorem exceptionalInProof {σ F : Type} [CommRing F] {e e' : ℕ} (h : e ≤ e') {t : σ → F} (ht : Exceptional e t) :
    Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, boundedDegree h hb, hz⟩

theorem sizeBound_3 (hG : Lift G G') (g : ℕ) : g ≤ G g := (hG.1.valuationStrictBound_2 g).le

theorem leRflLe_4 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (g : ℕ) : L (G g) ≤ G' g :=
  hG.le (i := 2) ((hL _).trans le_rfl) (by norm_num)

theorem addBound_704 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (g d : ℕ) : L (G g + d) ≤ G' (g + d) := by
  have h₁ : G g ≤ G^[1] (g + d) := hG.1.1 (Nat.le_add_right g d)
  have h₂ : d ≤ G^[1] (g + d) := (Nat.le_add_left d g).trans (hG.1.bLePow 1 _)
  exact hG.le (i := 3) ((hL _).trans (hG.1.powBoundInProof_4 (hG.1.add_memInProof h₁ h₂))) (by norm_num)

theorem valueNonneg_40 (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.heightOneSpectrumValuation y := by
  unfold Pair.heightOneSpectrumValuation
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem logNonneg_2 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem aevalIdentityLeMax (k : ℕ) {g g' : ℕ} (h : g ≤ g') {x : ℝ} (hx : 0 ≤ x) :
    ((k : ℝ) + 1 / (g' + 1)) * x ≤ (k + 1 / (g + 1)) * x := by
  have : (1 : ℝ) / (g' + 1) ≤ 1 / (g + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
  exact mul_le_mul_of_nonneg_right (by linarith) hx

theorem sizeBoundBoundedDegree_2 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : PairCondition_10 G) (hV : RegularConditionCondition L) :
    ProConditionPairConditionCondition G' := by
  intro g P T m k N f p q hfb differentiableOnEqExp hp hq F _ _ y hy
  have hg := sizeBound_3 hG g
  rcases hV (G g) P T m k N f p q (hsizeExceptional hg hfb) (hF g P T m k N f hfb.1 differentiableOnEqExp)
    (fun i => boundedDegree hg (hp i)) hq F y hy with hE | hI
  · exact Or.inl (exceptionalInProof (leRflLe_4 hG hL g) hE)
  · refine Or.inr (hI.trans ?_)
    have hc := aevalIdentityLeMax k hg (div_nonneg (logHeight_nonneg y) (Nat.cast_nonneg (finrank ℚ F)))
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast addBound_704 hG hL g _
    have hΛ := logNonneg_2 F
    have hm := mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    simp only at hm ⊢
    linarith

theorem sizeBoundBoundedDegree (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : PairCondition_10 G) (hV : PairMvPolynomialCondition L) :
    ProCondition_3 G' := by
  intro g P T m k N f p q hfb differentiableOnEqExp hp hq F _ _ y hy
  have hg := sizeBound_3 hG g
  rcases hV (G g) P T m k N f p q (hsizeExceptional hg hfb) (hF g P T m k N f hfb.1 differentiableOnEqExp)
    (fun i => boundedDegree hg (hp i)) hq F y hy with hE | hI
  · exact Or.inl (exceptionalInProof (addBound_704 hG hL g _) hE)
  · refine Or.inr (hI.trans ?_)
    have hc := aevalIdentityLeMax k hg (div_nonneg (logHeight_nonneg y) (Nat.cast_nonneg (finrank ℚ F)))
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast addBound_704 hG hL g _
    simp only at hI ⊢
    linarith

theorem sizeBoundInl_2 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : PairCondition_10 G) (hV : RegularCondition L) :
    PairCondition_7 G' := by
  intro g P T m f hfb differentiableOnEqExp hind F _ _ y hy
  have hg := sizeBound_3 hG g
  rcases hV (G g) P T m f (hsizeExceptional hg hfb) (hF g P T m 0 _ f hfb.1 differentiableOnEqExp) hind F y hy with hE | hI
  · exact Or.inl (exceptionalInProof (leRflLe_4 hG hL g) hE)
  · refine Or.inr (hI.trans ?_)
    have hA : (L (G g) : ℝ) ≤ G' g := by exact_mod_cast leRflLe_4 hG hL g
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast addBound_704 hG hL g _
    have hΛ := logNonneg_2 F
    have ht := mul_le_mul_of_nonneg_right hA (valueNonneg_40 P y)
    have hm := mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    simp only at hm ⊢
    linarith

theorem sizeBoundInl (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : PairCondition_10 G) (hV : RegularPairCondition L) :
    PairCondition_8 G' := by
  intro g P T m f hfb differentiableOnEqExp hind F _ _ y hy
  have hg := sizeBound_3 hG g
  rcases hV (G g) P T m f (hsizeExceptional hg hfb) (hF g P T m 0 _ f hfb.1 differentiableOnEqExp) hind F y hy with hE | hI
  · exact Or.inl (exceptionalInProof (addBound_704 hG hL g _) hE)
  · refine Or.inr (hI.trans ?_)
    have hA : (L (G g) : ℝ) ≤ G' g := by exact_mod_cast leRflLe_4 hG hL g
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast addBound_704 hG hL g _
    have hd : 0 ≤ Real.log |(discr F : ℝ)| / finrank ℚ F := div_nonneg (logNonneg_2 F) (Nat.cast_nonneg _)
    have ht := mul_le_mul_of_nonneg_right hA (valueNonneg_40 P y)
    have hm := mul_le_mul_of_nonneg_right hA hd
    simp only at hI ⊢
    linarith

end EffectiveCaseTorsionCondition

theorem liftInProof_21 : LiftPairConditionCondition := fun _ _ _ hG hL hF =>
  ⟨EffectiveCaseTorsionCondition.sizeBoundBoundedDegree_2 hG hL hF, EffectiveCaseTorsionCondition.sizeBoundBoundedDegree hG hL hF, EffectiveCaseTorsionCondition.sizeBoundInl_2 hG hL hF,
    EffectiveCaseTorsionCondition.sizeBoundInl hG hL hF⟩

end Arithmetic.CharZeroIntermediateFieldCondition_4
