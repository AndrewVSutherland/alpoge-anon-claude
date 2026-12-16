module
public import P.SerreUniformityBounds.ModularFormValueBounds.CorollariesCondition
public import P.SerreUniformityBounds.ModularFormValueBounds.HTypeHcompat
public import P.SerreUniformityBounds.ModularFormValueBounds.ArithmeticVariants
public import P.SerreUniformityBounds.ModularFormValueBounds.NeZeroOut2
public import P.SerreUniformityBounds.ModularFormValueBounds.PBoundLeTrans
public import P.SerreUniformityBounds.ModularFormValueBounds.HunitConj
public import P.SerreUniformityBounds.ModularFormValueBounds.EtaBound
public import P.SerreUniformityBounds.ModularFormValueBounds.ModularGroupThreeLeFourMulImSqOf
public import P.SerreUniformityBounds.ModularFormValueBounds.ModularFormGamma
public import P.SerreUniformityBounds.ModularFormValueBounds.IsAlgebraicCardinalMkLeMax
public import P.SerreUniformityBounds.ModularFormValueBounds.DenomModularForm

@[expose] public section

namespace Corollaries

open AbcStatement Arithmetic.Variants.ModularFormHeights
open scoped MatrixGroups

private lemma mulEqA_10 {p : ℕ} (a : Fin 2 → ZMod p) : ![a 0, 1 * a 1] = a := by
  ext i
  fin_cases i <;> simp

theorem outPrimeHprim : ArithmeticConditionCondition_81 := by
  intro symplecticGroupInProof_18 hIV naturalInProof_50 coeApply F _ _ W p n s k _ κ ρ ι τ μ e f ζ H x hΔ hp hT hS hW hmodImpl he hf hζ hσ hH
    hx
  classical
  have modelCondition_11 : NumberFieldWeierstrassCurveCondition_102 :=
    hTypeHcompat arithmeticVariants_23 zMod_167 neZeroOut_8
      pBoundLeTrans outPrime_25 isAlgebraicCardinalMkLeMax hunitConj
      etaBound modularGroupThreeLeFourMulImSqOf
  have hprim : IsPrimitiveRoot ζ p := NumberFieldWeierstrassCurveCondition_46.isPrimitiveRoot_6 ι ζ hζ
  refine modelCondition_11 symplecticGroupInProof_18 hIV naturalInProof_50 coeApply F W p n s k κ ρ H ι τ μ f ζ hΔ hp hT hS hW hmodImpl hf hζ ?_ ?_
  · intro σ hDim
    obtain ⟨t, g, ht, hact, hvalImpl⟩ := hσ σ
    obtain rfl : t = 1 := NumberFieldWeierstrassCurveCondition_46.tEqOne hprim (by rw [← ht, hDim])
    refine ⟨g, hH σ g fun a => ?_, hvalImpl⟩
    rw [hact a, mulEqA_10]
  · intro h0
    apply hx
    have h1 : zMod_80 ρ H (expInProof_4 κ τ) =
        zMod_56 ρ (Finset.univ.filter (· ∈ H)) (expInProof_4 κ τ) := rfl
    rw [h1, h0]
    rfl

end Corollaries
