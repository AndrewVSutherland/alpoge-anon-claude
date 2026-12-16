module
public import P.BombieriLangHeights.IdealSheafHeights.ExplicitInequalities
public import P.BombieriLangHeights.IdealSheafHeights.DimEqZero
public import P.BombieriLangHeights.IdealSheafHeights.MatrixDetDistinct
public import P.BombieriLangHeights.IdealSheafHeights.MatrixDetMemO2

@[expose] public section

noncomputable section
namespace Arithmetic.CharZeroIntermediateFieldCondition_4
open AbcStatement MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open Arithmetic.ExplicitHeights Arithmetic.ExplicitHeights.PairRegularCondition

namespace TagMatrixIccData

theorem valuationBound_46 (P : Pair) {t : ℕ} (u : Fin t → P.K) (ι : Fin (2 * (P.M + 1) ^ 2) → Fin t)
    (hι : ∀ l, u (ι l) = equivRefl_5 P l) (O : ValuationSubring P.K) (b : Fin (P.M + 1)) :
    ∃ I : Fin P.n → Fin t, P.matrixDet (u ∘ I) ≠ 0 ∧
      ∀ J : Fin P.n → Fin t,
        O.valuation (P.matrixDet (u ∘ J)) ≤ O.valuation (P.matrixDet (u ∘ I)) := by
  obtain ⟨σ, hσ⟩ := matrixNeZero_22 P b
  have : Nonempty (Fin t) := ⟨ι 0⟩
  obtain ⟨I, hI⟩ := Finite.exists_max fun J : Fin P.n → Fin t => O.valuation (P.matrixDet (u ∘ J))
  refine ⟨I, fun h => ?_, hI⟩
  have h₁ := hI fun i => ι (equivRefl_3 P.M (0, b, σ i))
  rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
  have hu : (u ∘ fun i => ι (equivRefl_3 P.M (0, b, σ i))) = fun i => P.x (σ i) / P.x b := by
    funext i
    simp [hι, equivReflIdentity_6]
  rw [hu, Pair.matrixDet] at h₁
  have h₂ : (Matrix.of fun i j => P.aevalEqPolynomial j (P.x (σ i) / P.x b) / (P.x (σ i) / P.x b)) =
      Matrix.of fun i j => (P.x (σ i) / P.x b)⁻¹ * P.aevalEqPolynomial j (P.x (σ i) / P.x b) := by
    ext i j
    simp [div_eq_inv_mul]
  have h₃ := Matrix.det_mul_column (fun i => (P.x (σ i) / P.x b)⁻¹)
    (Matrix.of fun i j => P.aevalEqPolynomial j (P.x (σ i) / P.x b))
  simp only [Matrix.of_apply] at h₃
  rw [h₂, h₃] at h₁
  refine hσ ((mul_eq_zero.1 h₁).resolve_left ?_)
  exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (div_ne_zero (P.x_ne _) (P.x_ne _))

end TagMatrixIccData

theorem bGtAlg : LiftPairConditionCondition_3 := by
  intro _ _ G G' hL bGt hcardToFinset alg unit g P T m k N f hP hf
  obtain ⟨t, ht, u, hu, ⟨ι, hι⟩, hlist⟩ := TagMatrixIccData.dimEqZero hL bGt hcardToFinset hP
  refine ⟨t, ht, u, hu, fun O b hQ hx => ?_⟩
  by_cases hD : ∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1
  · obtain ⟨j, hj⟩ := hD
    obtain ⟨I, h₀, hf', hunit⟩ := TagMatrixIccData.matrixDetDistinct P u ι hι f hf O b hQ hx hj
    exact ⟨I, h₀, hf', fun _ => hunit⟩
  obtain ⟨I, h₀, hmax⟩ := TagMatrixIccData.valuationBound_46 P u ι hι O b
  obtain ⟨q, hq⟩ := aevalEqMvPolynomial P O b hQ hx
  refine ⟨I, h₀, fun i => ?_, fun h => absurd h hD⟩
  have hbound : ∀ i a, AlgOfSize (G (G (G g))) (P.x ∘ T) a →
      TagMatrixIccData.derivationInProof_17 P (u ∘ I) i a / a ∈ O := by
    intro i a ha
    obtain ⟨l, rfl⟩ := hlist a ha
    have h := TagMatrixIccData.matrixDetEqDerivation P (u ∘ I) h₀ i (u l)
    rw [← Function.comp_update] at h
    rw [← O.valuation_le_one_iff, eq_div_of_mul_eq h₀ h.symm, map_div₀]
    exact div_le_one_of_le₀ (hmax _) zero_le
  obtain ⟨t', c, w, hc, hw, heq⟩ := hf i b q
  rw [← div_div, heq, TagMatrixIccData.sumIdentity_220]
  refine sum_mem fun a _ =>
    mul_mem (yMemO_2 P O b hQ hx q hq (hc a)) (prod_mem fun e _ => ?_)
  exact TagMatrixIccData.matrixDetMemO_2 hL.1 bGt alg unit hP O b hQ hx q hq _ h₀ hbound
    (w a e) (hw a e)

end Arithmetic.CharZeroIntermediateFieldCondition_4
