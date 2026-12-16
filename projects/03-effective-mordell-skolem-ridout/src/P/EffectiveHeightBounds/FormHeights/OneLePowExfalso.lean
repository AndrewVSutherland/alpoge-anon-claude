module
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth
public import P.EffectiveHeightBounds.FormHeights.Kappa40

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

theorem inlInrLog_3 {A : ℕ → ℕ → ℕ → ℕ} (hN : ManyTermAbcWith A) (hU : NumberFieldFinitePlaceCondition_21)
    (h1 : NumberFieldFormHeightCondition_4) (hB : NumberFieldFormHeightCondition) (hunitInProof_7 : NumberFieldFinitePlaceCondition_8) : ComputableCondition_23 (arithmeticRoth_46 A) := by
  intro n d K _ _ hd T a x hx hsum hValuationLeOne
  obtain ⟨hA0Impl, hAD⟩ := hB.1 K n a
  obtain ⟨_, _, inlInr, _⟩ := hunitInProof_7 K n 0 (fun _ => 0) T
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [formHeightLog] at hAD; linarith
  have hd1Impl : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hcast : (arithmeticRoth_46 A n d : ℝ) =
      (A n d 0 : ℝ) + ((n.choose 2 : ℝ) + 1) * (2 * n + 1) + n + 1 := by
    simp only [arithmeticRoth_46]; push_cast; ring
  rw [hcast]
  have hCastNonnegIdentity_46 : (0 : ℝ) ≤ A n d 0 := Nat.cast_nonneg _
  have hb0Impl : (0 : ℝ) ≤ n.choose 2 := Nat.cast_nonneg _
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  match n, a, x, hx, hsum, hValuationLeOne, hA0Impl, hAD, hcast, hCastNonnegIdentity_46, hb0Impl, hn0Impl with
  | 0, a, x, _, hsum, _, _, _, _, _, _, _ => simp at hsum
  | 1, a, x, _, hsum, _, hA0Impl, _, _, hCastNonnegIdentity_46, hb0Impl, hn0Impl =>
    have honeImpl := h1 K a x (by simpa using hsum)
    have hpos : 0 ≤ formHeight a + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T) := by positivity
    have hcoefImpl : (1 : ℝ) ≤ (A 1 d 0 : ℝ) + ((Nat.choose 1 2 : ℕ) + 1) * (2 * ((1 : ℕ) : ℝ) + 1) + ((1 : ℕ) : ℝ) + 1 := by
      push_cast; nlinarith
    have := mul_le_mul_of_nonneg_right hcoefImpl (by positivity : (0 : ℝ) ≤ 1 + formHeight a + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T))
    nlinarith
  | m + 2, a, x, hx, hsum, hValuationLeOne, hA0Impl, _, _, hCastNonnegIdentity_46, hb0Impl, hn0Impl =>
    obtain ⟨hHcast_5, hN1, hLamIdentity_2⟩ := hU K (m + 2) T a x hx hsum hValuationLeOne
    have hs : ∑ i, consInProof_6 a x i = 0 := by
      rw [Fin.sum_univ_succ]; simp only [consInProof_6, Fin.cons_zero, Fin.cons_succ]; rw [hsum]; ring
    have key := hN (m + 2) d 0 (by omega) K hd (consInProof_6 a x) hs hHcast_5
    simp only [Nat.cast_zero, zero_add, div_one] at key
    have hLogEqDivLeSelf : Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ) ≤ Real.log (idealAbsNorm T) := div_le_self inlInr hd1Impl
    have hc0 : (0 : ℝ) ≤ (((m + 2).choose 2 : ℕ) : ℝ) + 1 := by positivity
    have hM0Impl : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : logRadical (consInProof_6 a x) ≤ Real.log (idealAbsNorm T) + 2 * ((m + 2 : ℕ) : ℝ) * formHeight a := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hc0
    have hCsubN : Real.log (idealAbsNorm T) + 2 * ((m + 2 : ℕ) : ℝ) * formHeight a ≤ (2 * ((m + 2 : ℕ) : ℝ) + 1) *
        (1 + formHeight a + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T)) := by
      nlinarith [mul_nonneg hM0Impl hD0, mul_nonneg hM0Impl inlInr]
    have i1Impl := mul_le_mul_of_nonneg_left hCsubN hc0
    have i2Impl : (A (m + 2) d 0 : ℝ) * (1 + Real.log |(discr K : ℝ)|) ≤
        (A (m + 2) d 0 : ℝ) * (1 + formHeight a + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T)) :=
      mul_le_mul_of_nonneg_left (by linarith) hCastNonnegIdentity_46
    have i3Impl : ((m + 2 : ℕ) : ℝ) * formHeight a ≤
        ((m + 2 : ℕ) : ℝ) * (1 + formHeight a + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T)) :=
      mul_le_mul_of_nonneg_left (by linarith) hM0Impl
    have hS0 : 0 ≤ 1 + formHeight a + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T) := by linarith
    linarith

theorem oneLePowExfalso {A : ℕ → ℕ → ℕ → ℕ} (hN : ManyTermAbcWith A) (hZImpl : UnivGcdCondition_7)
    (h2 : UnivGcdCondition_6) : ComputableCondition_20 (arithmeticRoth_49 A) := by
  intro n a hsum hgcd hValuationLeOne i
  have hIdealMembershipEqDiscr : ∀ m : ℕ, (1 : ℝ) ≤ 2 * (primeFactorsInProof m : ℝ) → (1 : ℝ) ≤ (2 * (primeFactorsInProof m : ℝ)) ^ arithmeticRoth_49 A n :=
    fun m h => one_le_pow₀ h
  match n, a, hsum, hgcd, hValuationLeOne, i with
  | 0, a, hsum, hgcd, _, _ =>
    exfalso
    have h0 : a 0 = 0 := by simpa using hsum
    have : Finset.univ.gcd a = 0 := Finset.gcd_eq_zero_iff.mpr (by intro j _; fin_cases j; exact h0)
    rw [this] at hgcd; exact zero_ne_one hgcd
  | 1, a, hsum, hgcd, hValuationLeOne, i =>
    have hNeInProof : ∀ j, a j ≠ 0 := by
      intro j hj
      have := hValuationLeOne {j} (Finset.singleton_nonempty j) (by
        intro h; have := congrArg Finset.card h; simp at this)
      simp [hj] at this
    obtain ⟨_, hR, _⟩ := hZImpl 1 a hgcd hNeInProof
    have h01Impl : a 0 + a 1 = 0 := by simpa [Fin.sum_univ_two] using hsum
    have hi := h2.1 a h01Impl hgcd i
    have : |(a i : ℝ)| = 1 := by exact_mod_cast hi
    rw [this]
    exact hIdealMembershipEqDiscr _ (by linarith)
  | m + 2, a, hsum, hgcd, hValuationLeOne, i =>
    have hNeInProof : ∀ j, a j ≠ 0 := by
      intro j hj
      have := hValuationLeOne {j} (Finset.singleton_nonempty j) (by
        intro h; have := congrArg Finset.card h; simp at this)
      simp [hj] at this
    obtain ⟨hH, hU, hR, hle⟩ := hZImpl (m + 2) a hgcd hNeInProof
    have hNatDegreeEqBy_3 : ∑ j, (a j : ℚ) = 0 := by exact_mod_cast hsum
    have hUnivConditionEqBy : NoVanishingSubsum (fun j => (a j : ℚ)) := by
      intro I hI hSupportMonomialIdentity h
      apply hValuationLeOne I hI hSupportMonomialIdentity
      simp only at h
      exact_mod_cast h
    have key := hN (m + 2) 1 0 (by omega) ℚ (Module.finrank_self ℚ) (fun j => (a j : ℚ)) hNatDegreeEqBy_3 hUnivConditionEqBy
    rw [hH, h2.2] at key
    push_cast at key
    have hai : (1 : ℝ) ≤ |(a i : ℝ)| := by exact_mod_cast Int.one_le_abs (hNeInProof i)
    have hLogIdentity_3 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hNatAbsIdentity_3 : (0 : ℝ) < primeFactorsInProof (∏ j, (a j).natAbs) := by linarith
    have hLogEqLogNonneg_89 : 0 ≤ Real.log (primeFactorsInProof (∏ j, (a j).natAbs) : ℝ) := Real.log_nonneg hR
    rw [← Real.log_le_log_iff (by linarith) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) (by linarith)]
    have hLogEqLogLeLog_28 : Real.log |(a i : ℝ)| ≤ Real.log (arithmeticRoth_4 a) := Real.log_le_log (by linarith) (hle i)
    have hA0Impl : (0 : ℝ) ≤ A (m + 2) 1 0 := Nat.cast_nonneg _
    have hcast : ((arithmeticRoth_49 A (m + 2) : ℕ) : ℝ) =
        2 * (A (m + 2) 1 0 : ℝ) + (((m + 2).choose 2 : ℕ) : ℝ) + 1 := by
      simp only [arithmeticRoth_49]; push_cast; ring
    rw [hcast]
    have hb0Impl : (0 : ℝ) ≤ (((m + 2).choose 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at hb0Impl ⊢
    have hU' := mul_le_mul_of_nonneg_left hU (by positivity : (0 : ℝ) ≤ ((m + 2 : ℕ).choose 2 : ℝ) + 1)
    push_cast at hU'
    nlinarith [mul_nonneg hA0Impl hLogEqLogNonneg_89, mul_nonneg hb0Impl hLogEqLogNonneg_89, mul_le_mul_of_nonneg_left hLogIdentity_3 hA0Impl]

end Arithmetic.Roth.Subspace
