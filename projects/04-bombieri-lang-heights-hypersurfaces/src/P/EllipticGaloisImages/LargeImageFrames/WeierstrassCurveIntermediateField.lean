module
public import P.EllipticGaloisImages.LargeImageFrames.Frame

@[expose] public section

namespace Corollaries.LargeModPImage

open Corollaries AbcStatement NumberField Module Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [CharZero F]

abbrev intermediateFieldInProof_78 (W : WeierstrassCurve F) : IntermediateField ℚ F :=
  IntermediateField.adjoin ℚ {jInv W}

noncomputable def weierstrassCurveIntermediateField (W : WeierstrassCurve F) : WeierstrassCurve (intermediateFieldInProof_78 W) :=
  WeierstrassCurve.ofJNe0Or1728 ⟨jInv W, IntermediateField.mem_adjoin_simple_self ℚ (jInv W)⟩

private noncomputable abbrev intermediateFieldInProof_109 (W : WeierstrassCurve F) : intermediateFieldInProof_78 W :=
  ⟨jInv W, IntermediateField.mem_adjoin_simple_self ℚ (jInv W)⟩

private lemma intermediateFieldNeZero_10 {W : WeierstrassCurve F} (hMulLeAdd : jInv W ≠ 0) : intermediateFieldInProof_109 W ≠ 0 := by
  intro h
  exact hMulLeAdd (congrArg Subtype.val h)

private lemma intermediateFieldNeZero_11 {W : WeierstrassCurve F} (hj₁ : jInv W ≠ 1728) :
    intermediateFieldInProof_109 W - 1728 ≠ 0 := by
  intro h
  apply hj₁
  have h' := congrArg (algebraMap (intermediateFieldInProof_78 W) F) h
  rwa [map_sub, map_ofNat, map_zero, sub_eq_zero] at h'

private lemma jInvEqIntermediateField {W : WeierstrassCurve F} (hMulLeAdd : jInv W ≠ 0) (hj₁ : jInv W ≠ 1728) :
    jInv (weierstrassCurveIntermediateField W) = intermediateFieldInProof_109 W := by
  have h₀ := intermediateFieldNeZero_10 hMulLeAdd
  have h₁ := intermediateFieldNeZero_11 hj₁
  rw [jInv, weierstrassCurveIntermediateField, WeierstrassCurve.ofJNe0Or1728_c₄, WeierstrassCurve.ofJNe0Or1728_Δ]
  field_simp

theorem valueNeZero_231 {W : WeierstrassCurve F} (hMulLeAdd : jInv W ≠ 0) (hj₁ : jInv W ≠ 1728) :
    (weierstrassCurveIntermediateField W).Δ ≠ 0 := by
  rw [weierstrassCurveIntermediateField, WeierstrassCurve.ofJNe0Or1728_Δ]
  exact mul_ne_zero (pow_ne_zero _ (intermediateFieldNeZero_10 hMulLeAdd)) (pow_ne_zero _ (intermediateFieldNeZero_11 hj₁))

theorem algebraMapEqJInv {W : WeierstrassCurve F} (hMulLeAdd : jInv W ≠ 0) (hj₁ : jInv W ≠ 1728) :
    algebraMap (intermediateFieldInProof_78 W) F (jInv (weierstrassCurveIntermediateField W)) = jInv W := by
  rw [jInvEqIntermediateField hMulLeAdd hj₁]
  rfl

theorem intermediateFieldIdentity_33 {W : WeierstrassCurve F} (hMulLeAdd : jInv W ≠ 0) (hj₁ : jInv W ≠ 1728) :
    IntermediateField.adjoin ℚ {jInv (weierstrassCurveIntermediateField W)} = (⊤ : IntermediateField ℚ (intermediateFieldInProof_78 W)) := by
  apply IntermediateField.map_injective (intermediateFieldInProof_78 W).val
  rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
    IntermediateField.fieldRange_val]
  have h : (intermediateFieldInProof_78 W).val (jInv (weierstrassCurveIntermediateField W)) = jInv W := algebraMapEqJInv hMulLeAdd hj₁
  rw [h]

theorem finrankBound_52 [NumberField F] (W : WeierstrassCurve F) :
    finrank ℚ (intermediateFieldInProof_78 W) ≤ finrank ℚ F :=
  Submodule.finrank_le (intermediateFieldInProof_78 W).toSubalgebra.toSubmodule

end Corollaries.LargeModPImage
