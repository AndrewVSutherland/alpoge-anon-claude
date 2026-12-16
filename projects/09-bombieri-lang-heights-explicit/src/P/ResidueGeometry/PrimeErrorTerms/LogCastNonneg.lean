import P.ResidueGeometry.PrimeErrorTerms.PrimesErr

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PairMemDomUpperData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction ArithmeticProofFramework.PrimePowerModules.SideWindowsTheory

theorem logCastNonneg : ContainsSpecialLinearLogCondition := by
  classical
  intro A d c₀ n b C J hA hB matrixNeZero
  have ht : (20 : ℝ) ≤ Real.log J := by
    have := hB.hLe_6.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have addBound_7 : 3 ≤ Real.log J := by linarith
  have hJImpl : (20 : ℝ) ≤ J := hB.powBoundInProof_9
  have hb2 : 2 ≤ b := le_trans (by norm_num) hB.hBBound
  obtain ⟨hη, existsCongr⟩ := valueNonneg_19 addBound_7
  have h0 : (1 : ℝ) / 2 ≤ 1 / 2 := le_rfl
  have h1 : (1 : ℝ) / 2 < 1 := by norm_num
  have small : 3 * subringMembership J < 1 - 1 / 2 := by
    have e1 : subringMembership J ≤ 1 / 400 := by
      rw [subringMembership, inv_pow]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hL : 0 < Real.log J ^ b := by positivity
  set Λ : Finset ℝ := cardFactorialLinearIndependent (1 / 2) (subringMembership J) (Real.log J ^ b) with hΛ
  have mem := memImagePosMem h0 h1 hη existsCongr hL
  have pos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := matrixNeZero Λ (fun l hl => ⟨(mem l hl).1,
    le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (hlMemImageMem h0 hη existsCongr hL)
  have low : 27 ≤ Real.log J ^ b := by
    have : Real.log J ^ 2 ≤ Real.log J ^ b := pow_le_pow_right₀ (by linarith) hb2
    nlinarith
  have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
    have p1 : Real.log J ^ b ≤ Real.log J ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) (by omega)
    have p2 := hB.hPowLeJ
    have p3Impl : J ^ 2 ≤ J ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  choose ζ' comapSubmodule_3 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    existsLam (hKN P h.1 h.2).2 hη.le (nonemptyIffNeEmptyEmpty h0 h1 hη existsCongr hL small)
      (lowIooSubsetIooSubset h0 h1 hη existsCongr low (high.trans h.1)) (cardBound_21 h0 h1 hη existsCongr) (lam := leCeilPrimes b J)
      fun l hl => (mem l hl).2.trans logBound_17
  let ζ : ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then tendstoGtElimDistinct (𝒥 P h.1 h.2) else fun _ _ => 0
  let adjoinRange_26 : ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0
  have logInProof_11 : PrimesResLargeErrData d b C J Λ ζ := ⟨addBound_7, fun l hl => ⟨pos l hl, (mem l hl).2⟩,
    (cardBound_16 h0 h1 hη existsCongr).trans_eq ?_, 𝒥, fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩
  rotate_left
  · rw [subringMembership, inv_pow, div_inv_eq_mul]
  · have hh : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := ⟨h, h'⟩
    funext σ _
    exact dif_pos hh
  have hPowBound_146 : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
      PrimeNeZeroLamSideData (subringMembership J) Λ (leCeilPrimes b J) (adjoinRange_26 P) (ζ P) := by
    intro P h h'
    have hh : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := ⟨h, h'⟩
    exact (comapSubmodule_3 P hh).congr (by funext σ _; exact dif_pos hh) (by funext σ _; exact dif_pos hh)
  exact ⟨⟨b, C, c₀, J, hA, hB, ζ, adjoinRange_26, logInProof_11, hPowBound_146⟩, rfl, rfl, rfl, rfl⟩

end Arithmetic.E.PairMemDomUpperData
