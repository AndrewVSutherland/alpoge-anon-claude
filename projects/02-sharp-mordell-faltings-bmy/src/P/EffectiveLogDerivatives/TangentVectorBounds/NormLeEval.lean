import P.EffectiveLogDerivatives.TangentVectorBounds.Chart2
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

noncomputable section

namespace Arithmetic.TangentVectorBounds.IsHomogeneousAbsoluteValueTheory

open Arithmetic.V.EffectiveForm

theorem normLeEval {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    1 ≤ G g ∧ g + 1 ≤ (g + 1) ^ 5 * G g ∧ (g + 1) ^ 3 ≤ (g + 1) ^ 5 * G g ∧
      G ((g + 1) ^ 5 * G g) + 1 ≤ G' g ∧ g * g * G ((g + 1) ^ 5 * G g) ≤ G' g := by
  have h := hL.1
  have hG1Impl : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (h.2 g)
  have depInProof_131 : g + 1 ≤ (g + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  have dualCondition_5 : (g + 1) ^ 3 ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hm : (g + 1) ^ 5 ≤ (g + 1) ^ 5 * G g := Nat.le_mul_of_pos_right _ hG1Impl
  have h1 : g + 1 ≤ G^[2] g := by have := h.addLeMax 2 g; omega
  have h5 : 5 ≤ G^[2] g := le_trans (by norm_num) (h.powBoundInProof_7 g)
  have hPBound : (g + 1) ^ 5 ≤ G^[3] g := h.derivIdealSheafIterate_pow_le h1 h5
  have hFInProof : G g ≤ G^[3] g := h.powLeSize (i := 1) (by norm_num) le_rfl
  have hg' : (g + 1) ^ 5 * G g ≤ G^[4] g := h.mulLeMax hPBound hFInProof
  have hPowEqPowBound : G ((g + 1) ^ 5 * G g) ≤ G^[5] g := h.powBoundInProof_4 hg'
  have h1Impl : 1 ≤ G^[5] g := by have := h.addLeMax 5 g; omega
  have haddImpl : G ((g + 1) ^ 5 * G g) + 1 ≤ G^[6] g := h.add_memInProof hPowEqPowBound h1Impl
  have hgg : g ≤ G^[6] g := h.bLePow 6 g
  have hPowIdentity_433 : g * g ≤ G^[7] g := h.mulLeMax hgg hgg
  have coefficientNormInProof_5 : G ((g + 1) ^ 5 * G g) ≤ G^[7] g := h.up hPowEqPowBound (by norm_num)
  have hfin : g * g * G ((g + 1) ^ 5 * G g) ≤ G^[8] g := h.mulLeMax hPowIdentity_433 coefficientNormInProof_5
  exact ⟨hG1Impl, depInProof_131.trans hm, dualCondition_5.trans hm, (h.up haddImpl (by norm_num : 6 ≤ 99)).trans (hL.2 g),
    (h.up hfin (by norm_num : 8 ≤ 99)).trans (hL.2 g)⟩

end Arithmetic.TangentVectorBounds.IsHomogeneousAbsoluteValueTheory
