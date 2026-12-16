import P.CurvesOverFunctionFields.LieDerivativeTraces.Matrix
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Height

open Module

namespace SumRangeSubSingleZeroTheory

theorem maxLeLog_3 (d a : ℕ → ℝ) {k J : ℕ} (hKLeJ : k ≤ J) (h1 : ∀ j < k, d j - d (j + 1) ≤ a j)
    (h2 : ∀ j, d j - d (j + 1) ≤ 0) : d 0 - d J ≤ ∑ j ∈ Finset.range k, a j := by
  have e := Finset.sum_range_sub' d J
  rw [← Finset.sum_range_add_sum_Ico _ hKLeJ] at e
  have hA : ∑ j ∈ Finset.range k, (d j - d (j + 1)) ≤ ∑ j ∈ Finset.range k, a j :=
    Finset.sum_le_sum fun j hj => h1 j (Finset.mem_range.1 hj)
  have hB : ∑ j ∈ Finset.Ico k J, (d j - d (j + 1)) ≤ 0 := Finset.sum_nonpos fun j _ => h2 j
  linarith

theorem rangeEqAdd_23 (n : ℝ) (k : ℕ) : ∑ j ∈ Finset.range k, (n + j) = k * n + k * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem cardLeSup {la isNonarchimedeanFactorial h g : ℝ}
    (H : ∀ m : ℕ, 1 ≤ m → la + ((m : ℝ) + 1) * m / 2 * isNonarchimedeanFactorial ≤ h * (g * m * ((2 * g - 2) * m - 1))) :
    isNonarchimedeanFactorial ≤ 4 * g * (g - 1) * h := by
  by_contra hlt
  rw [not_le] at hlt
  have hδ : 0 < isNonarchimedeanFactorial / 2 - 2 * g * (g - 1) * h := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((|isNonarchimedeanFactorial / 2 + h * g| + |la|) / (isNonarchimedeanFactorial / 2 - 2 * g * (g - 1) * h) + 1)
  have hq : 0 ≤ (|isNonarchimedeanFactorial / 2 + h * g| + |la|) / (isNonarchimedeanFactorial / 2 - 2 * g * (g - 1) * h) := by positivity
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hMinEqMinLeLeft : |isNonarchimedeanFactorial / 2 + h * g| + |la| < m * (isNonarchimedeanFactorial / 2 - 2 * g * (g - 1) * h) := by
    have := (div_lt_iff₀ hδ).1 (by linarith : (|isNonarchimedeanFactorial / 2 + h * g| + |la|) / (isNonarchimedeanFactorial / 2 - 2 * g * (g - 1) * h) < m)
    linarith
  have key := H m (by exact_mod_cast hm1)
  have h1 : -(m * (isNonarchimedeanFactorial / 2 + h * g)) ≤ m * |isNonarchimedeanFactorial / 2 + h * g| := by
    nlinarith [neg_le_abs (isNonarchimedeanFactorial / 2 + h * g)]
  have h2 : |la| ≤ m * |la| := by nlinarith [abs_nonneg la]
  have h3 : m * (|isNonarchimedeanFactorial / 2 + h * g| + |la|) < m * (m * (isNonarchimedeanFactorial / 2 - 2 * g * (g - 1) * h)) :=
    mul_lt_mul_of_pos_left hMinEqMinLeLeft (by linarith)
  nlinarith [neg_le_abs la]

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] {t : Ω}

theorem finsuppEqGenus (X : Frame Ω F) (hK : FrameGenusCondition_3) (n j : ℤ) (x : PlaceImpl Ω F) :
    (n • X.K + -Finsupp.single x j).asIdealEqP = n * (2 * genusImpl Ω F - 2) - j := by
  rw [EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.mapNegEq, EqnLocallyOpensToBaseData.minpolyLeNatDegree, hK Ω F X]
  simp [EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum_single_index]
  ring

theorem finsuppDistinct (extInProof_5 : CardInjectiveSupportMonomialPrimes) (X : Frame Ω F) (x : PlaceImpl Ω F) (n : ℤ) (j : ℕ)
    (hj : 2 * (genusImpl Ω F : ℤ) ≤ n * (2 * genusImpl Ω F - 2) - j) :
    X.R n (-Finsupp.single x ((j : ℤ) + 1)) ≠ X.R n (-Finsupp.single x (j : ℤ)) := by
  intro heq
  have h := extInProof_5.ratFunc_14 Ω F (n • X.K + -Finsupp.single x (j : ℤ)) x
    (by rw [finsuppEqGenus X extInProof_5.ratFunc_7]; exact hj)
  have e : n • X.K + -Finsupp.single x (j : ℤ) - Finsupp.single x 1 =
      n • X.K + -Finsupp.single x ((j : ℤ) + 1) := by
    rw [Finsupp.single_add]; abel
  rw [e] at h
  change pImpl Ω _ = pImpl Ω _ at heq
  rw [heq] at h
  omega

theorem finsuppEqZero_8 (extInProof_5 : CardInjectiveSupportMonomialPrimes) (familyInProof_4 : SubmoduleIntegralIdentityCondition) (hB : ElimInrCondition L t) (C : MvPolynomialDenCondition L F t) {n : ℤ}
    (gam_3 : SubmoduleSpanCondition_2 (C.ν n) (C.X.R n 0)) (x : PlaceImpl Ω F) (J : ℕ)
    (hJImpl : n * (2 * genusImpl Ω F - 2) < J) : ringHomEqSupport C n (Finsupp.single x (J : ℤ)) = 0 := by
  have h0 : C.X.R n (-Finsupp.single x (J : ℤ)) = ⊥ := by
    show pImpl Ω (n • C.X.K + -Finsupp.single x (J : ℤ)) = ⊥
    exact extInProof_5.arithmeticCondition_5 Ω F _ (by rw [finsuppEqGenus C.X extInProof_5.ratFunc_7]; linarith)
  unfold ringHomEqSupport
  rw [h0]
  exact (familyInProof_4 L Ω t hB F (C.ν n) (C.X.R n 0) 0 gam_3).1

end SumRangeSubSingleZeroTheory

open SumRangeSubSingleZeroTheory in
theorem isSaturatedGam : MatrixSchemeConditionCondition := by
  intro extInProof_5 isSaturated isSaturated_14 familyInProof_4 hSU L Ω F _ _ _ _ _ _ t hB hg C x h hx hh
  apply cardLeSup (la := C.la)
  intro m hm
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = m + 1 := ⟨_, rfl⟩
  have hn2 : (2 : ℤ) ≤ n := by omega
  have gam_3 := (isSaturated L Ω F t hB hg C n hn2).1
  have hHeightIdentity_2 := (isSaturated_14 L Ω F t hB hg C).2.2 n hn2
  have hg1 : (2 : ℤ) ≤ genusImpl Ω F := by exact_mod_cast hg
  have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = 2 * ((genusImpl Ω F : ℤ) - 1) * m - 1 :=
    ⟨_, Int.toNat_of_nonneg (by nlinarith)⟩
  have hstepImpl : ∀ j : ℕ, C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) ≠ C.X.R n (-Finsupp.single x (j : ℤ)) →
      ringHomEqSupport C n (Finsupp.single x (j : ℤ)) - ringHomEqSupport C n (Finsupp.single x ((j : ℤ) + 1)) ≤ ((n : ℝ) + j) * h :=
    fun j hj => hSU L Ω F t hB hg C x h hx n hn2 j hj
  have dirInProof_10 := maxLeLog_3 (fun j : ℕ => ringHomEqSupport C n (Finsupp.single x (j : ℤ))) (fun j => ((n : ℝ) + j) * h)
    (k := k) (J := k + 2 * genusImpl Ω F) (by omega)
    (fun j hj => by
      have hj' : (j : ℤ) + 1 ≤ k := by exact_mod_cast hj
      simpa using hstepImpl j (finsuppDistinct extInProof_5 C.X x n j (by rw [hn]; nlinarith)))
    (fun j => by
      by_cases he : C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) = C.X.R n (-Finsupp.single x (j : ℤ))
      · simp only [ringHomEqSupport, Nat.cast_add, Nat.cast_one, he, sub_self, le_refl]
      · have hnj : (0 : ℝ) ≤ (n : ℝ) + j := by
          have : (0 : ℝ) ≤ n := by exact_mod_cast (by omega : (0 : ℤ) ≤ n)
          positivity
        simpa using (hstepImpl j he).trans (mul_nonpos_of_nonneg_of_nonpos hnj hh))
  have hfarImpl := finsuppEqZero_8 extInProof_5 familyInProof_4 hB C gam_3 x (k + 2 * genusImpl Ω F) (by push_cast; rw [hn]; nlinarith)
  simp only [Nat.cast_zero, Finsupp.single_zero] at dirInProof_10
  rw [hfarImpl, ← Finset.sum_mul, rangeEqAdd_23] at dirInProof_10
  have hzeroImpl : ringHomEqSupport C n 0 = integralIdentity_2 (C.ν n) (C.X.R n 0) := by simp [ringHomEqSupport]
  rw [hzeroImpl, hHeightIdentity_2] at dirInProof_10
  have hnR : (n : ℝ) = m + 1 := by rw [hn]; push_cast; ring
  have hValueEqZero_15 : (k : ℝ) = 2 * ((genusImpl Ω F : ℝ) - 1) * m - 1 := by exact_mod_cast hk
  rw [hnR, hValueEqZero_15] at dirInProof_10
  nlinarith [dirInProof_10]

end Arithmetic.FunctionFieldCurves.Height
