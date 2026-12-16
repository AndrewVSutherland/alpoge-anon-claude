module
public import P.SzpiroConjecture.MinimalDiscriminants.CorollariesCondition
public import P.SzpiroConjecture.MinimalDiscriminants.HComp2
public import P.SzpiroConjecture.MinimalDiscriminants.GcdGcdPosOfNeZeroLeft
public import P.SzpiroConjecture.MinimalDiscriminants.OnePosFindGreatest
public import P.SzpiroConjecture.MinimalDiscriminants.CRelationKey
public import P.SzpiroConjecture.MinimalDiscriminants.SubNeZeroOneLeIffNeZero
public import P.SzpiroConjecture.SzpiroFromAbc.EqZeroOrPosDivisorsZero

@[expose] public section

namespace Corollaries

open AbcStatement Real

private theorem naturalInequalityAt_2 {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    (h : NaturalInequalityAt ε K) : WeierstrassCurveIsGloballyMinimal_4 ε K :=
  onePosFindGreatest ε K hε hε' hK cRelationKey
    (subNeZeroOneLeIffNeZero ε K hε hε' hK (gcdGcdPosOfNeZeroLeft ε K h))

private theorem sizeRootBound_2 {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K) {a b : ℕ}
    (hab : a ≤ b) :
    sizeRoot ε K a ≤ sizeRoot ε K b := by
  have he : 0 ≤ 1 / (2 * (1 - 5 * ε)) := by
    have : 0 < 2 * (1 - 5 * ε) := by linarith
    positivity
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have pointsInProof_13 : (0 : ℝ) ≤ 36 * (a : ℝ) := by positivity
  unfold sizeRoot
  gcongr

private theorem sizeRootPos {ε K : ℝ} (hK : 1 ≤ K) {a : ℕ} (ha : 1 ≤ a) :
    0 < sizeRoot ε K a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have : 0 < K * (36 * (a : ℝ)) ^ (1 + ε) :=
    mul_pos (by linarith) (rpow_pos_of_pos (by positivity) _)
  unfold sizeRoot
  positivity

private theorem sizeRootEqPow {ε K : ℝ} (hε' : ε < 1 / 5) (hK : 1 ≤ K) (a : ℕ) :
    sizeRoot ε K a ^ 12 = 6 ^ 12 * (K * (36 * (a : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := by
  have hX : 0 ≤ K * (36 * (a : ℝ)) ^ (1 + ε) :=
    mul_nonneg (by linarith) (rpow_nonneg (by positivity) _)
  have hNeInProof : (1 - 5 * ε) ≠ 0 := by linarith
  rw [sizeRoot, mul_pow, ← rpow_natCast (_ ^ _), ← rpow_mul hX]
  congr 2
  push_cast
  field_simp
  ring

private theorem logIdentity_209 {ε K : ℝ} (hK : 1 ≤ K) {a : ℕ} (ha : 1 ≤ a) :
    log (sizeRoot ε K a) =
      log 6 + (log K + (1 + ε) * log (36 * (a : ℝ))) / (2 * (1 - 5 * ε)) := by
  have ha' : (0 : ℝ) < 36 * a := by
    have : (0 : ℝ) < a := by exact_mod_cast ha
    positivity
  have hK0 : 0 < K := by linarith
  have hX : 0 < K * (36 * (a : ℝ)) ^ (1 + ε) := mul_pos hK0 (rpow_pos_of_pos ha' _)
  rw [sizeRoot, log_mul (by norm_num) (rpow_pos_of_pos hX _).ne', log_rpow hX,
    log_mul hK0.ne' (rpow_pos_of_pos ha' _).ne', log_rpow ha']
  ring

theorem leOfDvdPosOfDvdOfPos : CorollariesCondition_335 := by
  intro hT hD ε K hε hε' hK naturalInequalityAt_7 W hΔ hminImpl N hN
  obtain ⟨hN1, hdvd⟩ := hT W hΔ hminImpl
  rw [← hN] at hN1 hdvd
  have hNormEqLtOfLeOfLt : corollariesInProof_3 W ≤ N := Nat.le_of_dvd (by omega) hdvd
  have ht1Impl : 1 ≤ corollariesInProof_3 W := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hmono := sizeRootBound_2 hε hε' hK hNormEqLtOfLeOfLt
  have hS0 : 0 ≤ sizeRoot ε K (corollariesInProof_3 W) := (sizeRootPos hK ht1Impl).le
  have hLogLeZ : ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤
      sizeRoot ε K N ^ 12 := by
    refine ((naturalInequalityAt_2 hε hε' hK naturalInequalityAt_7) W hΔ hminImpl).trans ?_
    rw [← sizeRootEqPow hε' hK]
    exact pow_le_pow_left₀ hS0 hmono 12
  refine ⟨hLogLeZ, ?_, ?_⟩
  · refine (corollariesInProof_113 ε K hε hε' hK naturalInequalityAt_7 W hΔ hminImpl).trans ?_
    rw [← logIdentity_209 hK ht1Impl]
    exact log_le_log (sizeRootPos hK ht1Impl) hmono
  · intro k hk
    have hCsubN : 0 ≤ sizeRoot ε K N := hS0.trans hmono
    have hMvPolynomialLeNorm : (W.Δ.natAbs : ℝ) ≤ sizeRoot ε K N ^ 12 := by
      refine le_trans ?_ hLogLeZ
      rw [Nat.cast_natAbs]
      push_cast
      have h0 : (0 : ℝ) ≤ |(W.Δ : ℝ)| := abs_nonneg _
      exact le_trans (by linarith) (le_max_right _ _)
    calc (tamagawaProduct W : ℝ) ≤ (W.Δ.natAbs.divisors.card : ℝ) := by
          exact_mod_cast (hD W hΔ hminImpl).2
      _ ≤ ((2 * k) ^ 2 ^ k : ℕ) * (W.Δ.natAbs : ℝ) ^ (1 / (k : ℝ)) :=
          eqZeroOrPosDivisorsZero k _ hk
      _ ≤ ((2 * k) ^ 2 ^ k : ℕ) * (sizeRoot ε K N ^ 12) ^ (1 / (k : ℝ)) := by
          gcongr
      _ = (2 * k) ^ 2 ^ k * sizeRoot ε K N ^ (12 / k : ℝ) := by
          rw [← rpow_natCast (sizeRoot ε K N), ← rpow_mul hCsubN]
          push_cast
          ring_nf

end Corollaries
