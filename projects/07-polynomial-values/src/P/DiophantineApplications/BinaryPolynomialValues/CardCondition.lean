module
public import P.DiophantineApplications.BinaryPolynomialValues.ElimEqMatrix

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial
open scoped Polynomial

theorem cardCondition_11 : ArithmeticDeductionCondition_12 := by
  intro orderInProof_33 hDy hSub conjInProof_3 cardCondition sizesInProof_7 f a htop ha hm
  obtain ⟨H, C0, hH, hC0Impl, pderivInProof_11⟩ := orderInProof_33 f (1 / 60) (by norm_num)
  obtain ⟨κ, c1, e1, hκ, hLtInProof_12, hc1, he1, hTotalDegreeEqConst⟩ := conjInProof_3 f (2 / 3) 4 a htop (by norm_num) ha
  obtain ⟨cs, r, g, hcs, hr, hg, hfv⟩ := cardCondition f a htop ha hm
  obtain ⟨C2Impl, submoduleMatrix_8⟩ := hSub 2 (by norm_num)
  rw [hm] at hTotalDegreeEqConst
  have e1' : ((2 / 3 : ℚ) : ℝ) = 2 / 3 := by norm_num
  have e2' : ((4 : ℚ) : ℝ) - ((2 : ℕ) : ℝ) * (2 / 3 : ℝ) = 8 / 3 := by norm_num
  have e3' : ((4 : ℚ) : ℝ) - ((2 : ℕ) : ℝ) = 2 := by norm_num
  simp only [e1'] at hTotalDegreeEqConst
  simp only [e2', e3'] at hTotalDegreeEqConst
  have coefficientNormInProof : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (8 / 3 : ℝ) ≤ |aeval ![u, v] ((pderiv 0)^[2] f)| := fun u v h hvImpl => (hTotalDegreeEqConst u v h hvImpl).1
  have hT2Impl : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (2 : ℝ) ≤ |aeval ![u, v] ((pderiv 1)^[2] f)| := fun u v h hvImpl => (hTotalDegreeEqConst u v h hvImpl).2
  simp only [Nat.cast_ofNat] at submoduleMatrix_8
  have hByIdentity_720 : 0 ≤ C2Impl := by
    have h := submoduleMatrix_8 0 1 0 1 0 ∅ one_pos le_rfl (fun t ht => absurd (ht.1.trans ht.2) (by norm_num))
      (by simp)
    rw [zero_div, Real.zero_rpow (by norm_num), add_zero, mul_one] at h
    simpa using h
  have hmem : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ TopIdentitySignIdentityCondition (2 / 3) a κ c1 ↔
      (|(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤ κ * (z.2 : ℝ) ^ (2 / 3 : ℝ) ∧ c1 < z.2) := by
    intro z
    simp only [TopIdentitySignIdentityCondition, Set.mem_ofPred_eq, Rat.cast_intCast, e1']
  set vAddRingChar : ℝ := min (min (a / 2) (1 / (2 * (a + κ)))) (1 / 2)
  have hLtMinIdentity_11 : 0 < vAddRingChar := lt_min (lt_min (by linarith) (by positivity)) (by norm_num)
  obtain ⟨padicIntDistinct, ContainsSpecialLinearPtsCondition, algebraMapInProof_149, hW⟩ := sizesInProof_7 g r vAddRingChar hr hLtMinIdentity_11 hg
  obtain ⟨Cb, sizesInProof_6⟩ : ∃ Cb : ℝ, ∀ N B : ℝ, 1 ≤ N → 1 ≤ B → ∀ T : Finset (ℤ × ℤ),
      (∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ TopIdentitySignIdentityCondition (2 / 3) a κ c1 ∧ val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N ∧
        B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B) → (T.card : ℝ) ≤ Cb * N ^ (10 / 11 : ℝ) :=
    ⟨_, fun N B hN hB T hT => SliceMulRpowTheory.elimEqMatrix hC0Impl hκ hLtInProof_12 hc1 he1 hByIdentity_720 hcs algebraMapInProof_149
      (le_trans (min_le_left _ _) (min_le_left _ _)) (le_trans (min_le_left _ _) (min_le_right _ _))
      (min_le_right _ _) pderivInProof_11 coefficientNormInProof hT2Impl submoduleMatrix_8 hfv hW hN hB T
      (fun z hz => ⟨(hmem z).1 (hT z hz).1, (hT z hz).2⟩)⟩
  obtain ⟨CsImpl, hCs⟩ : ∃ CsImpl : ℝ, ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ TopIdentitySignIdentityCondition (2 / 3) a κ c1 →
      val H z ≠ 0 → (z.2 : ℝ) ≤ CsImpl * (1 + |(val f z : ℝ)|) ^ (2 : ℝ) := by
    refine ⟨(4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1) ^ (30 / 19 : ℝ), fun z hz cardFinset => ?_⟩
    rw [hmem] at hz
    have hlb := SliceMulRpowTheory.logHeightLePow hκ hLtInProof_12 hc1 pderivInProof_11 coefficientNormInProof z hz.1 hz.2 cardFinset
    have hv0Impl : (0 : ℝ) < z.2 := by linarith [hz.2]
    have hf1 : 0 ≤ |(val f z : ℝ)| := abs_nonneg _
    have hIntermediateFieldIdentity_16 : 0 ≤ 4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) := by positivity
    have hb : (z.2 : ℝ) ^ (19 / 30 : ℝ) ≤
        4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1 * (1 + |(val f z : ℝ)|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ he1]
      linarith only [hlb, hIntermediateFieldIdentity_16]
    calc (z.2 : ℝ) = ((z.2 : ℝ) ^ (19 / 30 : ℝ)) ^ (30 / 19 : ℝ) := by
          rw [← Real.rpow_mul hv0Impl.le]; norm_num
      _ ≤ (4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1 * (1 + |(val f z : ℝ)|)) ^ (30 / 19 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hb (by norm_num)
      _ = (4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1) ^ (30 / 19 : ℝ) *
          (1 + |(val f z : ℝ)|) ^ (30 / 19 : ℝ) := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity)
  refine ⟨κ, c1, hκ, by linarith, ?_⟩
  apply hDy f H _ (1 / 11) (max CsImpl Cb) 2 hH (by norm_num)
  · intro z hz
    have h2 : c1 < ((z.2 : ℚ) : ℝ) := hz.2
    have h3 : (1 : ℝ) < ((z.2 : ℚ) : ℝ) := by linarith
    exact_mod_cast h3.le
  · intro z hz cardFinset
    exact (hCs z hz cardFinset).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro N B hN hB T hT
    rw [show (1 : ℝ) - 1 / 11 = 10 / 11 by norm_num]
    exact (sizesInProof_6 N B hN hB T hT).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Arithmetic.Deduction.BinaryValues
