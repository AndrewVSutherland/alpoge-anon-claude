module
public import P.BombieriLangHeights.ExplicitHeights.LiftLangConditionConditionFrames
public import P.VojtaSharpForm.GermDepthBounds.SumLeInl

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.LiftLangConditionCondition
open AbcStatement NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

theorem sumLeFinrank (hPL : NumberFieldPlaceCondition) (hG : ValuationCondition G) (hS : SizeCalculus.ModelCondition G) (hC : CharZeroAlgebraicIndependent G)
    (hP : AlgebraicIndependentAlgOfSize g P T) (hD : HeightBounds.ArithmeticEffectiveFormCondition P T) {F : Type} [Field F] [NumberField F] (z : PointImpl P.K F)
    (hz : AlgOfSizeCondition (G^[7] (g + 1)) (P.x ∘ T) z) (R : ℝ)
    (hR : ∀ (a : InfinitePlace F → frames g P T) (b : FinitePlace F → frames g P T),
      infinitePlaceMult (fun u : frames g P T => z.val (P.matrixDet u)) (fun u i => z.val ((u : Fin P.n → P.K) i)) a b ≤ R)
    (ℓ : Place F → ℝ) (hℓ : ℓ.support.Finite)
    (h : ∀ w : Place F, ∃ u : Fin P.n → P.K, (∀ i, AlgOfSize g (P.x ∘ T) (u i)) ∧ P.matrixDet u ≠ 0 ∧
      ℓ w ≤ Real.log (w.norm (z.val (P.matrixDet u))) - normNormFinrank w (z.val ∘ u) + Real.log (w.bound (factorial g))) :
    ∑ᶠ w, ℓ w ≤ R + 2 * finrank ℚ F * Real.log (g.factorial : ℝ) := by
  have : Finite (frames g P T) := (framesLePow hG hC hP).1.to_subtype
  choose c hc using h
  let c' : Place F → frames g P T := fun w => ⟨c w, (hc w).1, (hc w).2.1⟩
  have hvalImpl := fun β : frames g P T => matrixDetNeZero_6 hG hS hP hD β.2 z hz
  have key := sumLeInl hPL (fun u : frames g P T => z.val (P.matrixDet u))
    (fun u i => z.val ((u : Fin P.n → P.K) i)) (fun β => (hvalImpl β).2) (fun β i => (hvalImpl β).1 i) c'
    (factorial g) ℓ hℓ (fun w => (hc w).2.2)
  have hsum := hR (fun v => c' (.inl v)) (fun v => c' (.inr v))
  have hcast : (((factorial g : ℕ+) : ℕ) : ℝ) = (g.factorial : ℝ) := rfl
  rw [hcast] at key
  linarith

end Arithmetic.CompleteVarieties.LiftLangConditionCondition
