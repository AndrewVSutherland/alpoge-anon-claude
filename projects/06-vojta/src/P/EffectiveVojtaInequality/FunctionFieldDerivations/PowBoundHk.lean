import P.EffectiveVojtaInequality.FunctionFieldDerivations.ExplicitInequalitiesCondition
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

noncomputable section
namespace Arithmetic.Variants.BelowCondition
open Arithmetic.AllDegreesForm.UniformVojtaSteps

namespace ExplicitInequalitiesCondition_2

theorem powBoundInProof_1710 {G : ℕ → ℕ} (hG : Arithmetic.V.EffectiveForm.ValuationCondition G) (g : ℕ) : 16 * (g + 4) ^ 4 ≤ G^[6] g := by
  have hb : g + 4 ≤ G^[4] g := hG.addLeMax 4 g
  have hp : (g + 4) ^ 4 ≤ G^[5] g := hG.derivIdealSheafIterate_pow_le hb (by omega)
  have hc : 16 ≤ G^[5] g := hG.up (i := 2) ((by norm_num : 16 ≤ 1000).trans (hG.powBoundInProof_7 g)) (by norm_num)
  exact hG.mulLeMax hc hp

theorem logLePow_2 (N k a a' κ E g : ℕ) (h : N + k + a + a' + κ + E ≤ g) :
    (E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k ≤ 16 * (g + 4) ^ 4 := by
  have h1 : (E + 1) * (N + 1) * (κ + 1) * (a' + 1) ≤ (g + 4) * (g + 4) * (g + 4) * (g + 4) := by
    gcongr <;> omega
  have h2 : g + 4 ≤ (g + 4) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h3 : (g + 4) * (g + 4) * (g + 4) * (g + 4) = (g + 4) ^ 4 := by ring
  omega

theorem degreeLeTotalDegree (N k a a' κ E Γ g : ℕ) (h : N + k + a + a' + κ + E + Γ ≤ g) :
    16 * (a + a' + κ + E + k + N + Γ + 4) ^ 3 ≤ 16 * (g + 4) ^ 4 := by
  have h1 : (a + a' + κ + E + k + N + Γ + 4) ^ 3 ≤ (g + 4) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : (g + 4) ^ 3 ≤ (g + 4) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

end ExplicitInequalitiesCondition_2

open ExplicitInequalitiesCondition_2 in
theorem powBoundHk : ExplicitInequalitiesCondition_2 := by
  intro h hGGIndepHspanHsize G G' hL N n k a a' κ E hn
  refine ⟨(E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k,
    hL.le ((logLePow_2 N k a a' κ E _ (by omega)).trans (powBoundInProof_1710 hL.1 _)) (by norm_num),
    fun Γ k' hk' => h hGGIndepHspanHsize N n k a a' κ E hn Γ k' ?_⟩
  exact (degreeLeTotalDegree N k a a' κ E Γ _ (by omega)).trans
    ((hL.le (powBoundInProof_1710 hL.1 _) (by norm_num)).trans hk')

end Arithmetic.Variants.BelowCondition
