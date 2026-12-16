import P.CurvesOverFunctionFields.ChernInequality.ASubmodule

noncomputable section

namespace Arithmetic.Parshin.PowBoundAddBoundLamSqLeData

open Module

namespace finsuppEqAdd

variable {N : Type} [AddCommGroup N] [Module ℚ N]

theorem stepCondition (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (q : ℚ) (u v : N) : B (q • u) v = (q : ℝ) * B u v := by
  rw [map_smul, LinearMap.smul_apply, Rat.smul_def]

theorem mulIdentity_363 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (q : ℚ) (u v : N) : B u (q • v) = (q : ℝ) * B u v := by
  rw [map_smul, Rat.smul_def]

theorem isPullbackSpec_2 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (hs : ∀ u v, B u v = B v u) (P c D : N) :
    B ((1 / 2 : ℚ) • P + c - (1 / 2 : ℚ) • D) ((1 / 2 : ℚ) • P + c - (1 / 2 : ℚ) • D) =
      B P P / 4 + B P c - B P D / 2 + B c c - B c D + B D D / 4 := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, stepCondition, mulIdentity_363]
  rw [hs c P, hs D P, hs D c]
  push_cast
  ring

end finsuppEqAdd

theorem finsuppEqAdd : CardCarrierCondition_3 := by
  intro hI hS K W N _ _ _ _ _ Z hZImpl Q hQ hD hTotalDegreeEqBy
  obtain ⟨he, hidx, hcone, -⟩ := hI K W N Z hZImpl
  obtain ⟨C, hC, hSp⟩ := hS K W N Z hZImpl Q (Z.B Z.H (Z.c Q)) hQ
  have hh : 0 < Z.B Z.H Z.H := hZImpl.mNePolynomial.1
  by_contra hContradiction_2
  have hcon := not_le.mp hContradiction_2
  have hix : ∀ P, Z.B Z.H Z.H * Z.B P P ≤ Z.B Z.H P ^ 2 := fun P => by
    simpa using hidx 0 le_rfl P
  have hByIdentity_691 : 0 < Z.B Z.H (Z.c Q) := by
    rcases hTotalDegreeEqBy.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have := hix (Z.c Q)
      rw [← h1] at this
      linarith only [this, mul_pos hh hD]
  have hadm : ∀ P, Z.EffectiveFormImpl (Z.c Q - P) →
      Z.B Z.H P ≤ Z.B Z.H (Z.c Q) := fun P hP => by
    have := (hZImpl.finInProof_2 _ hP).2
    simp only [map_sub] at this
    linarith
  obtain ⟨S, hSd⟩ : ∃ S : Set ℝ,
      S = {r | ∃ P, Z.EffectiveFormImpl (Z.c Q - P) ∧ 0 ≤ Z.B Z.H P ∧ r = Z.B P P} := ⟨_, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨Z.B Z.H (Z.c Q) ^ 2 / Z.B Z.H Z.H, ?_⟩
    rintro r hr
    rw [hSd] at hr
    obtain ⟨P, hP, algebraMapInProof_158, rfl⟩ := hr
    have h1 := hadm P hP
    have h2 := hix P
    rw [le_div_iff₀ hh]
    linarith only [h2, mul_le_mul h1 h1 algebraMapInProof_158 hByIdentity_691.le]
  have hEffectiveFormIdentity : Z.EffectiveFormImpl (Z.c Q - Z.c Q) := by simpa using hZImpl.zero
  have hDmem : Z.B (Z.c Q) (Z.c Q) ∈ S := by rw [hSd]; exact ⟨Z.c Q, hEffectiveFormIdentity, hTotalDegreeEqBy, rfl⟩
  have hNeInProof : S.Nonempty := ⟨_, hDmem⟩
  have hAbsPosIdentity : 0 < Z.B Z.H Z.H * Z.B (Z.c Q) (Z.c Q) / Z.B Z.H (Z.c Q) :=
    div_pos (mul_pos hh hD) hByIdentity_691
  have hg : 0 < 3 * Z.ch Q - Z.B (Z.c Q) (Z.c Q) := by linarith
  have hcomapImpl : 0 < 3 * (C + 1) := by linarith
  obtain ⟨x, hx0, hxr⟩ := exists_rat_btwn (lt_min (lt_min (div_pos hg hcomapImpl)
    (div_pos (by linarith : 0 < 2 * Z.B (Z.c Q) (Z.c Q)) hcomapImpl)) (div_pos hAbsPosIdentity hC))
  have hx1 : (x : ℝ) * (3 * (C + 1)) ≤ 3 * Z.ch Q - Z.B (Z.c Q) (Z.c Q) :=
    (le_div_iff₀ hcomapImpl).mp (hxr.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hx2 : (x : ℝ) * (3 * (C + 1)) ≤ 2 * Z.B (Z.c Q) (Z.c Q) :=
    (le_div_iff₀ hcomapImpl).mp (hxr.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hx3 : (x : ℝ) * C ≤ Z.B Z.H Z.H * Z.B (Z.c Q) (Z.c Q) / Z.B Z.H (Z.c Q) :=
    (le_div_iff₀ hC).mp (hxr.le.trans (min_le_right _ _))
  have hValueNonneg_37 : (0 : ℚ) < x := by exact_mod_cast hx0
  obtain ⟨P, hP, algebraMapInProof_158, hdInProof, hEffectiveForm⟩ : ∃ P, Z.EffectiveFormImpl (Z.c Q - P) ∧ 0 ≤ Z.B Z.H P ∧
      Z.B (Z.c Q) (Z.c Q) ≤ Z.B P P ∧ sSup S - (x : ℝ) ^ 2 < Z.B P P := by
    have hPowEqPowPos_38 : 0 < (x : ℝ) ^ 2 := pow_pos hx0 2
    obtain ⟨r, hr, hlt⟩ :=
      exists_lt_of_lt_csSup hNeInProof (show sSup S - (x : ℝ) ^ 2 < sSup S by linarith)
    rw [hSd] at hr
    obtain ⟨P0, h0, h1, rfl⟩ := hr
    by_cases hc : Z.B (Z.c Q) (Z.c Q) ≤ Z.B P0 P0
    · exact ⟨P0, h0, h1, hc, hlt⟩
    · exact ⟨Z.c Q, hEffectiveFormIdentity, hTotalDegreeEqBy, le_rfl, by linarith⟩
  have hLtOfLtOfLeIdentity_28 : 0 < Z.B P P := lt_of_lt_of_le hD hdInProof
  have hSSup := hadm P hP
  have hRenameIdentity_2 := hix P
  have hLP : Z.B Z.H Z.H * Z.B (Z.c Q) (Z.c Q) / Z.B Z.H (Z.c Q) ≤ Z.B Z.H P := by
    rw [div_le_iff₀ hByIdentity_691]
    linarith only [hRenameIdentity_2, mul_le_mul_of_nonneg_left hSSup algebraMapInProof_158, mul_le_mul_of_nonneg_left hdInProof hh.le]
  have hfP : 0 < Z.B Z.f P := hcone Z.H P hh he hLtOfLtOfLeIdentity_28 algebraMapInProof_158
  obtain ⟨X, hDerivativeIdentity_3⟩ : ∃ X : N, X = (1 / 6 : ℚ) • P := ⟨_, rfl⟩
  have hfX : 0 < Z.B Z.f X := by
    rw [hDerivativeIdentity_3]; simp only [map_smul, Rat.smul_def]; push_cast; linarith
  have ecInProof_2 : Z.B X X = Z.B P P / 36 := by
    rw [hDerivativeIdentity_3]; simp only [map_smul, LinearMap.smul_apply, Rat.smul_def]; push_cast; ring
  have hHLeAdd : Z.B Z.H X = Z.B Z.H P / 6 := by
    rw [hDerivativeIdentity_3]; simp only [map_smul, Rat.smul_def]; push_cast; ring
  have hdimLe_2 : Z.B P X = Z.B P P / 6 := by
    rw [hDerivativeIdentity_3]; simp only [map_smul, Rat.smul_def]; push_cast; ring
  have hMatrix_3 : Z.B (Z.c Q) (Z.c Q) - 2 * Z.ch Q < 12 * Z.B X X := by rw [ecInProof_2]; linarith
  obtain ⟨m, hm, l, hl, hE⟩ := hZImpl.two Q X hQ hfX hMatrix_3
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨X', hMulEqBy_13, hSSup_3, iBInProof_2, hSSup_2⟩ : ∃ X' : N, Z.B X' X' = Z.B P P / 36 ∧
      |Z.B Z.H X'| ≤ Z.B Z.H (Z.c Q) ∧ Z.B P X' ≤ Z.B P P / 6 ∧
      Z.EffectiveFormImpl ((m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q + X') := by
    rcases hE with hE | hE
    · refine ⟨X, ecInProof_2, ?_, hdimLe_2.le, ?_⟩
      · rw [hHLeAdd, abs_le]; constructor <;> linarith
      · have := hZImpl.smul (m : ℚ)⁻¹ _ (by positivity) hE
        convert this using 1
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hm0, one_smul]
        abel
    · refine ⟨-X, ?_, ?_, ?_, ?_⟩
      · simp only [map_neg, LinearMap.neg_apply, neg_neg]; exact ecInProof_2
      · rw [map_neg, hHLeAdd, abs_neg, abs_le]; constructor <;> linarith
      · rw [map_neg, hdimLe_2]; linarith
      · have := hZImpl.smul (m : ℚ)⁻¹ _ (by positivity) hE
        convert this using 1
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hm0, one_smul]
        abel
  obtain ⟨E, detFinThree_13⟩ : ∃ E : N, E = (m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q + X' :=
    ⟨_, rfl⟩
  rw [← detFinThree_13] at hSSup_2
  obtain ⟨hEE, familyInProof_3⟩ := hSp X' (by rw [hMulEqBy_13]; positivity) hSSup_3 m hm l hl E detFinThree_13 hSSup_2
  have hpreimageSub : Z.B P E = ((m : ℝ))⁻¹ * ∑ i, Z.B P (Z.c (l i)) - Z.B P (Z.c Q) / 2 + Z.B P X' := by
    rw [detFinThree_13]; simp only [map_add, map_sub, map_smul, map_sum, Rat.smul_def]; push_cast; ring
  have hadm' : Z.B (P - (x : ℚ) • E) (P - (x : ℚ) • E) ≤ sSup S := by
    apply le_csSup hbdd
    rw [hSd]
    refine ⟨P - x • E, ?_, ?_, rfl⟩
    · have : Z.c Q - (P - x • E) = (Z.c Q - P) + x • E := by abel
      rw [this]; exact hZImpl.add _ _ hP (hZImpl.smul _ _ hValueNonneg_37.le hSSup_2)
    · simp only [map_sub, map_smul, Rat.smul_def]
      linarith only [mul_le_mul_of_nonneg_left familyInProof_3 hx0.le, hx3, hLP]
  have hexpImpl : Z.B (P - (x : ℚ) • E) (P - (x : ℚ) • E) =
      Z.B P P - 2 * x * Z.B P E + x ^ 2 * Z.B E E := by
    have := hZImpl.symm E P
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Rat.smul_def]
    rw [this]; ring
  have key : 0 < (x : ℝ) * (2 * Z.B P E + x * (C + 1)) := by
    linarith only [hexpImpl, hadm', hEffectiveForm, mul_le_mul_of_nonneg_left hEE (sq_nonneg (x : ℝ))]
  have hAddEqPosOfMulPosRight : 0 < 2 * Z.B P E + x * (C + 1) := pos_of_mul_pos_right key hx0.le
  have hMLeR_2 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsum : ∑ _i : Fin m, (Z.B P (Z.c Q) / 2 - Z.B P P / 6 - x * (C + 1) / 2) <
      ∑ i, Z.B P (Z.c (l i)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ∑ i, Z.B P (Z.c (l i)) = m * ((m : ℝ)⁻¹ * ∑ i, Z.B P (Z.c (l i))) := by
      field_simp
    rw [this]
    have hlt : Z.B P (Z.c Q) / 2 - Z.B P P / 6 - x * (C + 1) / 2 <
        (m : ℝ)⁻¹ * ∑ i, Z.B P (Z.c (l i)) := by
      linarith only [hpreimageSub, hAddEqPosOfMulPosRight, iBInProof_2]
    exact mul_lt_mul_of_pos_left hlt hMLeR_2
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hsum
  obtain ⟨T, argumentInProof⟩ : ∃ T : N, T = (1 / 2 : ℚ) • P + Z.c (l i) - (1 / 2 : ℚ) • Z.c Q := ⟨_, rfl⟩
  have hEffectiveFormEqBy : Z.EffectiveFormImpl (Z.c (l i) - T) := by
    have : Z.c (l i) - T = (1 / 2 : ℚ) • (Z.c Q - P) := by rw [argumentInProof, smul_sub]; abel
    rw [this]; exact hZImpl.smul _ _ (by norm_num) hP
  have h1 := hZImpl.step ⊥ (l i) bot_le (by rw [finrankLeMinpoly, (hl i).2, finrank_bot]; norm_num)
  have h2 := hZImpl.step (l i) Q (hl i).1 (by rw [finrankLeMinpoly, (hl i).2, hQ]; norm_num)
  rw [hZImpl.bot.1, hZImpl.bot.2, sub_zero, sub_zero] at h1
  simp only [map_sub, LinearMap.sub_apply] at h2
  have s3Impl := hZImpl.symm (Z.c Q) (Z.c (l i))
  have hTT : Z.B T T = Z.B P P / 4 + Z.B P (Z.c (l i)) - Z.B P (Z.c Q) / 2 +
      Z.B (Z.c (l i)) (Z.c (l i)) - Z.B (Z.c (l i)) (Z.c Q) + Z.B (Z.c Q) (Z.c Q) / 4 := by
    rw [argumentInProof, finsuppEqAdd.isPullbackSpec_2 Z.B hZImpl.symm]
  have hPdimT : Z.B P T = Z.B P P / 2 + Z.B P (Z.c (l i)) - Z.B P (Z.c Q) / 2 := by
    rw [argumentInProof]; simp only [map_add, map_sub, map_smul, Rat.smul_def]; push_cast; ring
  have hT2Impl : 0 < Z.B T T := by rw [hTT]; linarith only [h1, h2, s3Impl, hi, hdInProof, hx1]
  have hMvPolynomialDistinct_8 : 0 ≤ Z.B P T := by rw [hPdimT]; linarith only [hi, hdInProof, hx2]
  have hAlgebraMapEqAeval_2 : 0 < Z.B Z.f T := hcone P T hLtOfLtOfLeIdentity_28 hfP hT2Impl hMvPolynomialDistinct_8
  have := hZImpl.line (l i) T (hl i).2 hEffectiveFormEqBy hAlgebraMapEqAeval_2
  linarith only [this, hT2Impl]

end Arithmetic.Parshin.PowBoundAddBoundLamSqLeData
