import P.CurvesOverFunctionFields.ChernInequality.ASubmodule

noncomputable section

namespace Arithmetic.Parshin.PowBoundAddBoundLamSqLeData

open Module

namespace cardBound

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]
  (Z : NumberFieldLogHeightCondition K W N)

lemma stepCondition (r : ℚ) (D D' : N) : Z.B (r • D) D' = (r : ℝ) * Z.B D D' := by
  simp [Rat.smul_def]

lemma mulIdentity_363 (r : ℚ) (D D' : N) : Z.B D (r • D') = (r : ℝ) * Z.B D D' := by
  simp [Rat.smul_def]

lemma mulEqSub_20 (hZImpl : Z.ModelCondition) (Q l : Submodule K W) (hQ : finrank K Q = 2) (hl : l ≤ Q)
    (hl1Impl : finrank K l = 1) :
    2 * Z.B (Z.c l - (1 / 2 : ℚ) • Z.c Q) (Z.c l - (1 / 2 : ℚ) • Z.c Q) =
      Z.ch Q - Z.B (Z.c Q) (Z.c Q) / 2 := by
  have h1 := hZImpl.step ⊥ l bot_le (by simp [finrankLeMinpoly, hl1Impl])
  have h2 := hZImpl.step l Q hl (by simp [finrankLeMinpoly, hl1Impl, hQ]; norm_num)
  rw [hZImpl.bot.1, hZImpl.bot.2, sub_zero, sub_zero] at h1
  have hs := hZImpl.symm (Z.c l) (Z.c Q)
  simp only [map_sub, LinearMap.sub_apply, stepCondition, mulIdentity_363] at h2 ⊢
  push_cast
  linarith

lemma supportEqHeight (Q : Submodule K W) (m : ℕ) (hm : 0 < m) (l : Fin m → Submodule K W) :
    (m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q =
      ∑ i, (m : ℚ)⁻¹ • (Z.c (l i) - (1 / 2 : ℚ) • Z.c Q) := by
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast hm.ne')]
  simp

end cardBound

theorem cardBound : CardConditionDistConditionCondition := by
  intro hI K W N _ _ _ _ _ Z hZImpl Q a hQ
  obtain ⟨_, _, _, hsum⟩ := hI K W N Z hZImpl
  have hh : 0 < Z.B Z.H Z.H := hZImpl.mNePolynomial.1
  set h := Z.B Z.H Z.H with isLocalInProof
  set T := Z.B Z.H (Z.c ⊤) - Z.B Z.H (Z.c Q) / 2 with hT
  set y := (Z.ch Q - Z.B (Z.c Q) (Z.c Q) / 2) / 2 with hy
  set s := Real.sqrt |h * y| with hs
  set R := 2 * |a| + 2 * max T 0 + s with hR
  clear_value R s y T h
  refine ⟨R ^ 2 / h + |T| + |a| + 1, by positivity, ?_⟩
  intro X hX hHLeAdd m hm l hl E hE hNInProof_4
  set Y : Fin m → N := fun i => Z.c (l i) - (1 / 2 : ℚ) • Z.c Q with hAlgebraMapEqAeval
  clear_value Y
  have ecInProof_3 : ∀ i, Z.B (Y i) (Y i) = y := fun i => by
    have := cardBound.mulEqSub_20 Z hZImpl Q (l i) hQ (hl i).1 (hl i).2
    simp only [hAlgebraMapEqAeval, hy]; linarith
  have hAevalEqZero_4 : ∀ i, Z.B Z.H (Y i) ≤ T := fun i => by
    have := hZImpl.pos (l i)
    simp only [hAlgebraMapEqAeval, hT, map_sub, cardBound.mulIdentity_363]; push_cast; linarith
  set D : Fin (m + 1) → N := Fin.cons X (fun i => (m : ℚ)⁻¹ • Y i) with hD
  clear_value D
  have hWittVectorGt : E = ∑ j, D j := by
    rw [Fin.sum_univ_succ, hE, add_comm _ X, cardBound.supportEqHeight Z Q m hm l]
    simp [hD, hAlgebraMapEqAeval]
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = (((m : ℚ)⁻¹ : ℚ) : ℝ) := ⟨_, rfl⟩
  have ht0Impl : 0 ≤ t := by rw [htdef]; positivity
  have htm : t * m = 1 := by
    rw [htdef]; push_cast; exact inv_mul_cancel₀ (by exact_mod_cast hm.ne')
  set S := ∑ i, Z.B Z.H (Y i) with hSdef
  clear_value S
  have familyInProof_3 : Z.B Z.H E = Z.B Z.H X + t * S := by
    rw [hWittVectorGt, map_sum, Fin.sum_univ_succ]
    simp only [hD, Fin.cons_zero, Fin.cons_succ, cardBound.mulIdentity_363, hSdef, Finset.mul_sum, htdef]
  have hFinIdentity_2 : 0 ≤ Z.B Z.H E := (hZImpl.finInProof_2 E hNInProof_4).2
  have hOneStrictBound_4 : |Z.B Z.H X| ≤ |a| := hHLeAdd.trans (le_abs_self a)
  have hST : S ≤ m * T := by
    calc S ≤ ∑ _i : Fin m, T := hSdef ▸ Finset.sum_le_sum fun i _ => hAevalEqZero_4 i
      _ = m * T := by simp
  set b : Fin (m + 1) → ℝ := Fin.cons |a| (fun i => t * (|Z.B Z.H (Y i)| + s)) with hb
  clear_value b
  have hs2Impl : s ^ 2 = |h * y| := hs ▸ Real.sq_sqrt (abs_nonneg _)
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have algebraMapInProof_157 : ∀ j, 0 ≤ b j ∧ q Z (D j) ≤ b j ^ 2 := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [hb, hD, Fin.cons_zero, q]
      refine ⟨abs_nonneg _, ?_⟩
      have : Z.B Z.H X ^ 2 ≤ |a| ^ 2 := by
        rw [← sq_abs (Z.B Z.H X)]; exact pow_le_pow_left₀ (abs_nonneg _) hOneStrictBound_4 2
      nlinarith
    · simp only [hb, hD, Fin.cons_succ, q, cardBound.stepCondition, cardBound.mulIdentity_363, ecInProof_3]
      rw [← htdef]
      refine ⟨by positivity, ?_⟩
      have h1 := neg_abs_le (h * y)
      have h2 : Z.B Z.H (Y i) ^ 2 = |Z.B Z.H (Y i)| ^ 2 := (sq_abs _).symm
      have h3 : 0 ≤ |Z.B Z.H (Y i)| * s := mul_nonneg (abs_nonneg _) hs0
      have h4 : t ^ 2 * (Z.B Z.H (Y i) ^ 2 - h * y) ≤ t ^ 2 * (|Z.B Z.H (Y i)| + s) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg t)
      nlinarith
  have hq := hsum (m + 1) D b algebraMapInProof_157
  rw [← hWittVectorGt] at hq
  have hExpBound_13 : ∑ j, b j = |a| + t * (∑ i, |Z.B Z.H (Y i)|) + t * m * s := by
    rw [Fin.sum_univ_succ]
    simp [hb, ← Finset.mul_sum, Finset.sum_add_distrib]
    ring
  have habs : ∑ i, |Z.B Z.H (Y i)| ≤ 2 * max T 0 * m - S := by
    calc ∑ i, |Z.B Z.H (Y i)| ≤ ∑ i, (2 * max T 0 - Z.B Z.H (Y i)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := hAevalEqZero_4 i
          rcases abs_cases (Z.B Z.H (Y i)) with ⟨h5, h6Impl⟩ | ⟨h5, h6Impl⟩
          · rw [h5]; have := le_max_left T 0; linarith
          · rw [h5]; have := le_max_right T 0; linarith
      _ = 2 * max T 0 * m - S := by
          rw [Finset.sum_sub_distrib, hSdef]; simp; ring
  have htS : -|a| ≤ t * S := by
    have := neg_abs_le (Z.B Z.H X)
    have := le_abs_self (Z.B Z.H X)
    linarith
  have hb0Impl : 0 ≤ ∑ j, b j := Finset.sum_nonneg fun j _ => (algebraMapInProof_157 j).1
  have finiteIndexInProof_16 : ∑ j, b j ≤ R := by
    rw [hExpBound_13, htm, one_mul, hR]
    have := mul_le_mul_of_nonneg_left habs ht0Impl
    have h7 : t * (2 * max T 0 * m - S) = 2 * max T 0 * (t * m) - t * S := by ring
    rw [htm] at h7
    linarith
  have hCoeffEqPolynomial : q Z E ≤ R ^ 2 := hq.trans (pow_le_pow_left₀ hb0Impl finiteIndexInProof_16 2)
  have hEE : -(R ^ 2 / h) ≤ Z.B E E := by
    have key : -R ^ 2 ≤ h * Z.B E E := by
      simp only [q] at hCoeffEqPolynomial
      nlinarith [sq_nonneg (Z.B Z.H E)]
    rw [← neg_div, div_le_iff₀ hh]
    linarith
  have hR2Impl : 0 ≤ R ^ 2 / h := div_nonneg (sq_nonneg R) hh.le
  have hEqInProof_37 : 0 ≤ |T| + |a| + 1 := by positivity
  refine ⟨by linarith only [hEE, hEqInProof_37], ?_⟩
  have hMulEqBy_217 : t * S ≤ T := by
    have := mul_le_mul_of_nonneg_left hST ht0Impl
    have h8Impl : t * (m * T) = (t * m) * T := by ring
    rw [h8Impl, htm, one_mul] at this; exact this
  rw [familyInProof_3]
  linarith only [le_abs_self T, hOneStrictBound_4, le_abs_self (Z.B Z.H X), hMulEqBy_217, hR2Impl]

end Arithmetic.Parshin.PowBoundAddBoundLamSqLeData
