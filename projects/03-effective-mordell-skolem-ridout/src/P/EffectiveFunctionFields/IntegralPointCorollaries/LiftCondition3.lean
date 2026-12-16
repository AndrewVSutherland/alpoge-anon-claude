module
public import P.EffectiveFunctionFields.IntegralPointCorollaries.LiftCondition
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.IntegralPointCorollaries.AddSubCancelMaxBound

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData Corollaries.Curves

private lemma logBound_5 {G G' : ℕ → ℕ} (hGG' : Lift G G') (m : ℕ) (hm : 2 ≤ m) :
    4 * m * m * (m + m).factorial * (m + 1) ^ (m + m) + (m + m) ≤ G' (m + 1) := by
  obtain ⟨-, -, -, hmono, hHmonoArithmetic, -⟩ := iterateSuccPos G hGG'.1
  set n := m + 1
  have h0 : n ≤ G^[0] n := le_rfl
  have h1 : n ≤ G^[1] n := hmono 0 1 n n (by omega) le_rfl
  have h2 : n ≤ G^[2] n := hmono 0 2 n n (by omega) le_rfl
  have h1a : n + n ≤ G^[1] n := (hHmonoArithmetic 0 n n n h0 h0).1
  have lamInProof_88 : 2 ^ n ≤ G^[1] n := (hHmonoArithmetic 0 n n n h0 h0).2.2.2.1
  have h2aImpl : 2 ^ n * n ≤ G^[2] n := (hHmonoArithmetic 1 n _ _ lamInProof_88 h1).2.1
  have h3a : 2 ^ n * n * n ≤ G^[3] n := (hHmonoArithmetic 2 n _ _ h2aImpl h2).2.1
  have h2f : (n + n).factorial ≤ G^[2] n := (hHmonoArithmetic 1 n _ _ h1a h1a).2.2.2.2.1
  have lamInProof_86 : 2 ^ n * n * n * (n + n).factorial ≤ G^[4] n :=
    (hHmonoArithmetic 3 n _ _ h3a (h2f.trans (hmono 2 3 n n (by omega) le_rfl))).2.1
  have h2p : n ^ (n + n) ≤ G^[2] n := (hHmonoArithmetic 1 n _ _ h1 h1a).2.2.1
  have lamInProof_94 : 2 ^ n * n * n * (n + n).factorial * n ^ (n + n) ≤ G^[5] n :=
    (hHmonoArithmetic 4 n _ _ lamInProof_86 (h2p.trans (hmono 2 4 n n (by omega) le_rfl))).2.1
  have mvPowerSeries_50 : 2 ^ n * n * n * (n + n).factorial * n ^ (n + n) + (n + n) ≤ G^[6] n :=
    (hHmonoArithmetic 5 n _ _ lamInProof_94 (h1a.trans (hmono 1 5 n n (by omega) le_rfl))).1
  have h4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hf : (m + m).factorial ≤ (n + n).factorial := Nat.factorial_le (by omega)
  have hp : (m + 1) ^ (m + m) ≤ n ^ (n + n) := Nat.pow_le_pow_right (by omega) (by omega)
  calc 4 * m * m * (m + m).factorial * (m + 1) ^ (m + m) + (m + m)
      ≤ 2 ^ n * n * n * (n + n).factorial * n ^ (n + n) + (n + n) := by
        gcongr <;> omega
    _ ≤ G^[6] n := mvPowerSeries_50
    _ ≤ G^[99] n := hmono 6 99 n n (by omega) le_rfl
    _ ≤ G' n := hGG'.2 n

theorem liftCondition_103 : LiftCondition_233 := by
  intro G G' hGG' n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  intro φ H hsq hH
  exact maxBound_33 m (by omega) _ (logBound_5 hGG' m (by omega)) φ H hsq hH

end Corollaries.Integral
