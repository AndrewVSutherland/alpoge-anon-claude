module
public import P.SmallPlaneModels.AdmissibleFamilies.ExistsSize
public import P.SmallPlaneModels.AdmissibleFamilies.ComputableArithmetic
public import P.SmallPlaneModels.AdmissibleFamilies.HasPlaneModelMono
public import P.SmallPlaneModels.AdmissibleFamilies.HasPlaneModelMono2
import all P.SmallPlaneModels.AdmissibleFamilies.HasPlaneModelMono2

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement
open Arithmetic.V.EffectiveForm

namespace Arithmetic.CurveReduction

private theorem logLePow_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (g d : ℕ) :
    jump^[4] G (g + d) * G^[30] (g + d) * ((laInProof g).factorial + 1) ≤ jump^[6] G (g + d) := by
  have hH := hG.valuationConditionEffectiveForm 5
  have h1 : jump^[4] G (g + d) ≤ (jump^[5] G)^[1] (g + d) := by
    rw [Function.iterate_one]
    exact hG.xLeEffectiveForm_2 (k := 4) (le_refl _) (by norm_num)
  have h2 : G^[30] (g + d) ≤ (jump^[5] G)^[1] (g + d) := by
    have h0 : G^[30] (g + d) ≤ jump G (g + d) := hG.xLeEffectiveForm (n := 30) (by norm_num) (le_refl _)
    rw [Function.iterate_one]
    exact hG.xLeEffectiveForm_2 (k := 1) (h0.trans_eq (by rw [Function.iterate_one])) (by norm_num)
  have h3 := hH.succLeCastSucc (hH.factorialLeExp (powBoundInProof_242 hH (hH.lamInProof_2 0 (Nat.le_add_right g d))))
  exact hG.xLeEffectiveForm_3 (by norm_num) (hH.mulLeMax (hH.up (hH.mulLeMax h1 h2) (by norm_num)) h3)

theorem jumpInProof_29 {G : ℕ → ℕ} (hG : ValuationCondition G) (h : SizeCondition_3 G) {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    NumberFieldFinrankCondition_104 g d (jump^[6] G (g + d) : ℕ) := by
  intro F _ _ hd K L _ _ _ _ _ _ _ _ _ _ hgen S hS
  obtain ⟨S', hMaxIdentity_7, hCardDistinct, hsize⟩ := asIdealLeLog (laInProof g) S
  obtain ⟨x, hx, r, J, e, he⟩ :=
    existsTranscendentalAlgebraicClosure hg F hd K L hgen S' fun l hl => hS l fun h => hl (hMaxIdentity_7 h)
  obtain ⟨e', heImpl⟩ := h.existsSize (X := BaseRedAlgebraMapOnFunData.mk F K L hd hgen x hx S' r) (i := 0) hG hg
    (Nat.le_add_right g d) (Nat.le_add_left d g) hCardDistinct ⟨J, e, he⟩
  have hpmImpl : HasPlaneModel F K (8 * g - 8)
      ((jump^[4] G (g + d) : ℕ) * max 1 ((G^[30] (g + d) : ℕ) * conductorSize F S')) :=
    heImpl.toSpanEqSubmoduleSpanReductionData.jumpMax hG hg (Nat.le_add_right g d) (Nat.le_add_left d g)
  refine hpmImpl.mono ?_
  have h1 := oneBound_74 S'
  have h2 := oneBound_74 S
  have hC : (1 : ℝ) ≤ (G^[30] (g + d) : ℕ) := by exact_mod_cast hG.logBound_2 (i := 29)
  have differentiableOnEqExp : 1 + Real.log (laInProof g).factorial ≤ (((laInProof g).factorial + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) (laInProof g).factorial)]
  rw [max_eq_right (one_le_mul_of_one_le_of_one_le hC h1)]
  calc ((jump^[4] G (g + d) : ℕ) : ℝ) * ((G^[30] (g + d) : ℕ) * conductorSize F S')
      ≤ (jump^[4] G (g + d) : ℕ) * ((G^[30] (g + d) : ℕ) *
          ((((laInProof g).factorial + 1 : ℕ) : ℝ) * conductorSize F S)) := by
        gcongr
        exact hsize.trans (mul_le_mul_of_nonneg_right differentiableOnEqExp (by linarith))
    _ = ((jump^[4] G (g + d) * G^[30] (g + d) * ((laInProof g).factorial + 1) : ℕ) : ℝ) * conductorSize F S := by
        push_cast
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (logLePow_2 hG g d)) (by linarith)

end Arithmetic.CurveReduction
