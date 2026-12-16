module
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_9
open Arithmetic.V.EffectiveForm

private theorem powBoundInProof_38 {G G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') {c b b' : ℕ} (hc : c ≤ 99) (hb : b ≤ b') :
    G^[c] b ≤ G' b' := by
  obtain ⟨filterInProof_55, hj⟩ := hJImpl
  obtain ⟨-, -, -, hmono, -, -, -, -, hHmonoArithmetic_2, -⟩ := Arithmetic.V.EffectiveForm.iterateSuccPos G filterInProof_55
  calc G^[c] b ≤ G^[99 ^ 1] b' := hmono _ _ _ _ (by simpa using hc) hb
    _ ≤ jump G b' := hHmonoArithmetic_2 1 (by norm_num) b'
    _ ≤ G' b' := by simpa using hj b'

theorem gBound_3 {G G' G'' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') (hJ' : ClosedConditionDimCondition 1 G' G'') {g m g₁ d : ℕ}
    (hg₁ : g₁ ≤ (g + 2) ^ (g + 6)) (hm : G^[30] m ≤ G' g₁) : G m ≤ G'' g ∧ G (m + d) ≤ G'' (g + d) := by
  have hG := hJImpl.1
  have hG' := hJ'.1
  have hpowImpl : (g + 2) ^ (g + 6) ≤ G^[4] g := by
    have a3 : g + 6 ≤ G^[3] g := hG.add_memInProof (hG.bLePow 2 g) (le_trans (by norm_num) (hG.powBoundInProof_7 g))
    exact hG.derivIdealSheafIterate_pow_le (le_trans (by omega) a3) a3
  have hFderivIdentity_6 : G' g₁ ≤ G'^[2] g :=
    hG'.1 (hg₁.trans (hpowImpl.trans (powBoundInProof_38 hJImpl (by norm_num) le_rfl)))
  have monicInProof_33 : G m ≤ G^[30] m := hG.powLeSize (i := 1) (by norm_num) le_rfl
  constructor
  · calc G m ≤ G^[30] m := monicInProof_33
      _ ≤ G' g₁ := hm
      _ ≤ G'^[2] g := hFderivIdentity_6
      _ ≤ G'' g := powBoundInProof_38 hJ' (by norm_num) le_rfl
  · have hm' : m ≤ G'^[2] (g + d) :=
      ((hG.bLePow 30 m).trans (hm.trans hFderivIdentity_6)).trans (hG'.powLeSize le_rfl (by omega))
    have hd : d ≤ G'^[2] (g + d) := le_trans (by omega) (hG'.bLePow 2 (g + d))
    have hs : m + d ≤ G'^[3] (g + d) := hG'.add_memInProof hm' hd
    calc G (m + d) ≤ G' (m + d) := powBoundInProof_38 (c := 1) hJImpl (by norm_num) le_rfl
      _ ≤ G' (G'^[3] (g + d)) := hG'.1 hs
      _ = G'^[4] (g + d) := (Function.iterate_succ_apply' G' 3 _).symm
      _ ≤ G'' (g + d) := powBoundInProof_38 hJ' (by norm_num) le_rfl

theorem powBoundInProof_741 {a p r g n : ℕ} (h : a + r + p ≤ g) (hn : n ≤ (a + p * ((r + 1) * (r + 1))) * (g + 1) ^ (r + 1)) :
    n + g + (g + 2) ^ (g + 2) ≤ (g + 2) ^ (g + 6) := by
  have hr : r + 1 ≤ g + 1 := by omega
  have h₁ : a + p * ((r + 1) * (r + 1)) ≤ (g + 2) ^ 3 := by
    have : p * ((r + 1) * (r + 1)) ≤ g * ((g + 1) * (g + 1)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hr hr)
    nlinarith
  have h₂ : (g + 1) ^ (r + 1) ≤ (g + 2) ^ (g + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hr)
  have hX : n ≤ (g + 2) ^ (g + 4) :=
    hn.trans ((Nat.mul_le_mul h₁ h₂).trans (le_of_eq (by rw [← pow_add]; ring_nf)))
  have hg : g ≤ (g + 2) ^ (g + 4) := le_trans (by omega) (Nat.le_self_pow (by omega) (g + 2))
  have hY : (g + 2) ^ (g + 2) ≤ (g + 2) ^ (g + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have hZImpl : (g + 2) ^ (g + 6) = (g + 2) ^ 2 * (g + 2) ^ (g + 4) := by rw [← pow_add]; ring_nf
  have h₄ : 4 ≤ (g + 2) ^ 2 := by nlinarith
  rw [hZImpl]
  nlinarith

end Corollaries.LogCotangent.GCondition_9
