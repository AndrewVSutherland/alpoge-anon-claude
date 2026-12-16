module
public import P.ArithmeticVariants.EtaleCoordinateSystems.LiftConditionCondition
import P.EffectiveVojtaInequality.UltrafilterFrames.FinsetSumDerivationApply2

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.StrictDerivationTheory

open Arithmetic.V Arithmetic.V.SpaceAnalyticAtCondition Arithmetic.V.EffectiveLogDerivatives

private def derivationDualNumber {M : Type} [Field M] [CharZero M] {s : ℕ} (D : Fin s → Derivation ℚ M M) (τ : Fin s → M)
    (b : Fin s) : Derivation ℚ M M :=
  ∑ a, ((Matrix.of fun a i => D a (τ i) / τ i).adjugate b a / matrixDet_2 D τ) • D a

private theorem arithmeticVariantsEq {M : Type} [Field M] [CharZero M] {s : ℕ} (D : Fin s → Derivation ℚ M M)
    (τ : Fin s → M) (b : Fin s) (f : M) : derivationDualNumber D τ b f / f = matrixDetUpdate D τ b f :=
  matrixEqMatrixDet D τ b f

private theorem strictIff {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) {s : ℕ}
    (D : Fin s → Derivation ℚ M M) (τ : Fin s → M) (b : Fin s) (f : M) :
    ValuationStrictCondition_2 O strict (matrixDetUpdate D τ b f) f ↔ ValuationStrictCondition O strict (derivationDualNumber D τ b) f := by
  unfold ValuationStrictCondition_2 ValuationStrictCondition
  rw [arithmeticVariantsEq]

theorem hsizeSize : DimConditionCondition_3 := by
  intro G hG E _ O g s γ _ c D τ b hq hc _ strict hf x hx hxs
  have h := hG E O g γ c hq hc strict (derivationDualNumber D τ b)
    (fun f hf' hfsImpl => (strictIff O strict D τ b f).1 (hf f hf' hfsImpl)) x hx hxs
  exact (strictIff O strict D τ b x).2 h

end Arithmetic.Variants.LogDerivativeLemmas.StrictDerivationTheory
