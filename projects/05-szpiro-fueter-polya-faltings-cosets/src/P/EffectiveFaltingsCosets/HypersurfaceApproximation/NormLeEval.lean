module
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_6
open Arithmetic.V.EffectiveForm

theorem normLeEval {G G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') (g d : ℕ) :
    g ≤ G g ∧ G g ≤ G^[3] g ∧ G^[3] g ≤ G^[4] g ∧ G (G^[3] g) ≤ G^[4] g ∧ g + 1 ≤ G^[4] g ∧
      (g + 1) * (g + 1) ≤ G^[3] g + 1 ∧ 1 + 2 * G^[5] g ≤ G^[6] g ∧ g + 1 ≤ G^[6] g ∧
      (g + 2) * G^[4] g ≤ G' g ∧ g * G^[7] g ≤ G' g ∧
      (g + 1) * (G^[4] g * G g * d + G (G^[3] g + d)) ≤ G' (g + d) ∧ g * G (G^[6] g + d) ≤ G' (g + d) := by
  have h : ValuationCondition G := hJImpl.1
  have hL : Lift G G' := ClosedConditionDimCondition.lift (i := 0) hJImpl
  have hmono : ∀ i, G^[i] g ≤ G^[i] (g + d) := fun i => h.powLeSize le_rfl (by omega)
  have ltTransPolynomialIdentityLt : G^[3] g ≤ G^[4] g := h.powLeSize (by norm_num) le_rfl
  refine ⟨(h.valuationStrictBound_2 g).le, h.powLeSize (i := 1) (by norm_num) le_rfl, ltTransPolynomialIdentityLt, h.powBoundInProof_4 le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := h.addLeMax 4 g; omega
  · have h1 : g + 1 ≤ G^[1] g := by have := h.addLeMax 1 g; omega
    have := h.up (h.mulLeMax h1 h1) (show 2 ≤ 3 by norm_num); omega
  · have h6Impl : (G^[5] g + 1) ^ 2 ≤ G^[5 + 1] g := h.powBoundInProof_33 (by omega) (by omega)
    have : 1 + 2 * G^[5] g ≤ (G^[5] g + 1) ^ 2 := by nlinarith
    exact this.trans h6Impl
  · have := h.addLeMax 6 g; omega
  · have h2 : g + 2 ≤ G^[4] g := by have := h.addLeMax 4 g; omega
    exact hL.le (h.mulLeMax h2 le_rfl) (by norm_num)
  · exact hL.le (h.mulLeMax (h.bLePow 7 g) le_rfl) (by norm_num)
  · have hA : G^[4] g ≤ G^[4] (g + d) := hmono 4
    have hB : G g ≤ G^[4] (g + d) := (hmono 1).trans (h.powLeSize (by norm_num) le_rfl)
    have hd : ∀ i, d ≤ G^[i] (g + d) := fun i => le_trans (by omega) (h.bLePow i (g + d))
    have hAB : G^[4] g * G g ≤ G^[5] (g + d) := h.mulLeMax hA hB
    have hDependsOnIdentity_4 : G^[4] g * G g * d ≤ G^[6] (g + d) := h.mulLeMax hAB (hd 5)
    have hS : G^[3] g + d ≤ G^[4] (g + d) := h.add_memInProof (hmono 3) (hd 3)
    have hBallMembership_3 : G (G^[3] g + d) ≤ G^[6] (g + d) := h.up (h.powBoundInProof_4 hS) (by norm_num)
    have hsum : G^[4] g * G g * d + G (G^[3] g + d) ≤ G^[7] (g + d) := h.add_memInProof hDependsOnIdentity_4 hBallMembership_3
    have hg : g + 1 ≤ G^[7] (g + d) := by have := h.addLeMax 7 (g + d); omega
    exact hL.le (h.mulLeMax hg hsum) (by norm_num)
  · have hd : d ≤ G^[6] (g + d) := le_trans (by omega) (h.bLePow 6 (g + d))
    have hS : G^[6] g + d ≤ G^[7] (g + d) := h.add_memInProof (hmono 6) hd
    have hBallMembership_3 : G (G^[6] g + d) ≤ G^[8] (g + d) := h.powBoundInProof_4 hS
    have hg : g ≤ G^[8] (g + d) := le_trans (by omega) (h.bLePow 8 (g + d))
    exact hL.le (h.mulLeMax hg hBallMembership_3) (by norm_num)

end Corollaries.LogCotangent.GCondition_6
