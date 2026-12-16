module
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

namespace Corollaries.LogCotangent.GPointConditionCondition_4
open Arithmetic.V.EffectiveForm

theorem powBoundInProof_413 {G G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') (g : ℕ) :
    g * (16 * g ^ 3) ≤ G' g ∧ 2 ^ (g * (16 * g ^ 3) + g * (1 + 16 * g ^ 3 * (16 * g ^ 3))) ≤ G' g := by
  obtain ⟨-, -, -, hmono, hHmonoArithmetic, h9Impl, -, -, hlev, -⟩ := iterateSuccPos G hJImpl.1
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have hc : ∀ {m : ℕ}, m ≤ 10 ^ 9 → m ≤ G^[3] g := fun hm => hm.trans (h9Impl g)
  have h0 : g ≤ G^[3] g := up (i := 0) le_rfl (by norm_num)
  have h4 : g ^ 3 ≤ G^[4] g := (hHmonoArithmetic 3 g g 3 h0 (hc (by norm_num))).2.2.1
  have h5 : 16 * g ^ 3 ≤ G^[5] g := (hHmonoArithmetic 4 g 16 (g ^ 3) (up (hc (by norm_num)) (by norm_num)) h4).2.1
  have h6Impl := hHmonoArithmetic 5 g g (16 * g ^ 3) (up h0 (by norm_num)) h5
  have hMulLeOne_2 := hHmonoArithmetic 5 g (16 * g ^ 3) (16 * g ^ 3) h5 h5
  have h7 := hHmonoArithmetic 6 g 1 (16 * g ^ 3 * (16 * g ^ 3)) (up (hc (by norm_num)) (by norm_num)) hMulLeOne_2.2.1
  have h8Impl := hHmonoArithmetic 7 g g (1 + 16 * g ^ 3 * (16 * g ^ 3)) (up h0 (by norm_num)) h7.1
  have hLeIffValLeVal := hHmonoArithmetic 8 g (g * (16 * g ^ 3)) (g * (1 + 16 * g ^ 3 * (16 * g ^ 3))) (up h6Impl.2.1 (by norm_num)) h8Impl.2.1
  have h10Impl := (hHmonoArithmetic 9 g _ _ hLeIffValLeVal.1 hLeIffValLeVal.1).2.2.2.1
  have hJ' : G^[99] g ≤ G' g := (hlev 1 (by norm_num) g).trans (by simpa using hJImpl.2 g)
  exact ⟨(up h6Impl.2.1 (by norm_num)).trans hJ', (up h10Impl (by norm_num)).trans hJ'⟩

end Corollaries.LogCotangent.GPointConditionCondition_4
