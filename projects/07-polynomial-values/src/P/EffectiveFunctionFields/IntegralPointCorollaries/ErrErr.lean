module
public import P.EffectiveFunctionFields.IntegralPointCorollaries.LiftCondition

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData Corollaries.Curves

private lemma corollariesIntegral_5 {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    {N N' : ℕ} {T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))} (h : OverValuationCondition_2 N' T) (hN : N ≤ N') : OverValuationCondition_2 N T :=
  fun H hH hd => h H hH (hd.trans hN)

private lemma corollariesIntegral_10 {Z σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    [NumberField F] {z : Z → F} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {E E' : ℝ} (h : ValuationAevalCondition z x v E)
    (hE : E ≤ E') : ValuationAevalCondition z x v E' :=
  fun a b ha hb => (h a b ha hb).trans hE

private lemma logNonneg (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

private lemma errInProof_9 {N N' : ℕ → ℕ} {Q : ℕ → ℕ → Prop} {err err' : ℕ → ℕ → ℝ → ℝ}
    (h : MvPolynomialTotalDegreeCondition_19 N Q err) (hN : ∀ g, N g ≤ N' g)
    (he : ∀ g (F : Type) [Field F] [NumberField F], Q g (finrank ℚ F) →
      err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) ≤ err' g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) :
    MvPolynomialTotalDegreeCondition_19 N' Q err' := by
  intro g Z σ ν _ _ _ _ _ ρ hc hρ F _ _ hQ z T hT hD
  obtain ⟨p, hp, hs⟩ := h g Z σ ν ρ hc hρ F hQ z T hT (corollariesIntegral_5 hD (hN g))
  exact ⟨p, hp, corollariesIntegral_10 hs (by linarith [he g F hQ])⟩

theorem errMulLeMulOfNonnegRight {G G' : ℕ → ℕ} (h : CorollariesCondition_4 G) (hG : ∀ b, G b ≤ G' b) : CorollariesCondition_4 G' := by
  refine errInProof_9 h hG fun g F _ _ _ => ?_
  have hL := logNonneg F
  have hc : (G (g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by exact_mod_cast hG _
  exact mul_le_mul_of_nonneg_right hc (by linarith)

theorem errInProof_7 {G G' : ℕ → ℕ} (h : CorollariesCondition_5 G) (hG : ∀ b, G b ≤ G' b) :
    CorollariesCondition_5 G' := by
  refine errInProof_9 h hG fun g F _ _ _ => ?_
  have hc : (G g : ℝ) ≤ G' g := by exact_mod_cast hG g
  linarith

end Corollaries.Integral
