module
public import P.DiophantineApplications.BinaryPolynomialValues.ImageLeAdd

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues.SliceMulRpowTheory
open MvPolynomial
open scoped Polynomial

theorem elimEqMatrix {f H G : BinaryPolynomial} {cs : ℚ} {C0 C2Impl a κ c1 e1 vAddRingChar padicIntDistinct ContainsSpecialLinearPtsCondition N B : ℝ}
    (hC0Impl : 1 ≤ C0) (hκ : 0 < κ) (hLtInProof_12 : κ < a / 2) (hc1 : 1 ≤ c1) (he1 : 0 < e1) (submoduleMatrix_8 : 0 ≤ C2Impl)
    (hcs : cs ≠ 0) (algebraMapInProof_149 : 0 < padicIntDistinct) (hLe_156 : vAddRingChar ≤ a / 2) (hAddBound_46 : vAddRingChar ≤ 1 / (2 * (a + κ)))
    (hLe_152 : vAddRingChar ≤ 1 / 2)
    (pderivInProof_11 : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (C0 * logHeightLeFinrank_2 z ^ (1 / 60 : ℝ)) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i *
        (1 + |(z.1 : ℝ)|) ^ j * |(val f z : ℝ)|)
    (coefficientNormInProof : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (8 / 3 : ℝ) ≤ |aeval ![u, v] ((pderiv 0)^[2] f)|)
    (hT2Impl : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (2 : ℝ) ≤ |aeval ![u, v] ((pderiv 1)^[2] f)|)
    (realInProof_136 : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[2] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
      (T.card : ℝ) ≤ C2Impl * (1 + (N / L) ^ (1 / 2 : ℝ)))
    (hfv : pderiv 1 f = C cs * G)
    (hW : ∀ Y : ℝ, ContainsSpecialLinearPtsCondition ≤ Y → ∀ z : Fin 3 → ℤ × ℤ, (Function.Injective fun i => (z i).1) →
      (∀ i j, ((z i).1 : ℝ) - (z j).1 ≤ padicIntDistinct * Y ^ (1 / 6 : ℝ)) →
      (∀ i, vAddRingChar * Y ≤ (z i).1 ∧ vAddRingChar * (z i).1 ≤ Y ∧ vAddRingChar * Y ^ (3 / 2 : ℝ) ≤ (z i).2 ∧
        vAddRingChar * (z i).2 ≤ Y ^ (3 / 2 : ℝ)) →
      ∃ i, Y ^ (9 / 4 : ℝ) < |(val G (z i) : ℝ)|)
    (hN : 1 ≤ N) (hB : 1 ≤ B) (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, (|(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤
        κ * (z.2 : ℝ) ^ (2 / 3 : ℝ) ∧ c1 < z.2) ∧
      val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N ∧ B ≤ z.2 ∧ z.2 ≤ 2 * B) :
    (T.card : ℝ) ≤ C2Impl * (1 + (1 / e1) ^ (1 / 2 : ℝ)) *
      (2 * (a + κ) * max (max ContainsSpecialLinearPtsCondition 1)
          ((C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) / |(cs : ℝ)|) ^ 8) +
        2 * (2 * (a + κ) / padicIntDistinct + 1) *
          (4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1) ^ (10 / 11 : ℝ)) *
      N ^ (10 / 11 : ℝ) := by
  classical
  set IdealValuationSubringCondition_2 := C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) / |(cs : ℝ)| with hKG
  set maxInProof_134 := max (max ContainsSpecialLinearPtsCondition 1) (IdealValuationSubringCondition_2 ^ 8) with maxInProof_131
  set intermediateFieldInProof_12 := 4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) with hKLeL
  set FractionRingMvPolynomialCarrier := C2Impl * (1 + (1 / e1) ^ (1 / 2 : ℝ)) with hKf
  have ha : 0 < a := by linarith
  have hB0 : 0 ≤ B := by linarith
  have inlInr : 0 ≤ N := by linarith
  set Y := B ^ (2 / 3 : ℝ) with hAlgebraMapEqAeval
  have hHahnSeriesIdentity : 1 ≤ Y := Real.one_le_rpow hB (by norm_num)
  have hY0Impl : 0 < Y := by linarith
  have matrixInProof_88 : B = Y ^ (3 / 2 : ℝ) := by rw [hAlgebraMapEqAeval, ← Real.rpow_mul hB0]; norm_num
  have hSubmoduleDepMembership : Y ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le hB (by norm_num : (2 / 3 : ℝ) ≤ 1)
  clear_value IdealValuationSubringCondition_2 maxInProof_134 intermediateFieldInProof_12 FractionRingMvPolynomialCarrier Y
  have hptImpl : ∀ z ∈ T, a / 2 * Y ≤ z.1 ∧ (z.1 : ℝ) ≤ 2 * (a + κ) * Y := fun z hz =>
    mulLeAdd_22 hκ hLtInProof_12 hHahnSeriesIdentity (hT z hz).1.1 (by rw [← matrixInProof_88]; exact (hT z hz).2.2.2.1)
      (by rw [← matrixInProof_88]; exact (hT z hz).2.2.2.2)
  have hM0Impl : 0 ≤ 2 * (a + κ) * Y := by positivity
  have hU : ((T.image Prod.fst).card : ℝ) ≤ 2 * (a + κ) * Y := by
    apply cardLeAdd_9 _ _ hM0Impl
    intro u hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hu
    have h := hptImpl z hz
    refine ⟨?_, h.2⟩
    have h0 : (0 : ℝ) < z.1 := lt_of_lt_of_le (by positivity) h.1
    have h0Impl : (0 : ℤ) < z.1 := by exact_mod_cast h0
    omega
  have hSLeUniv : ∀ u₀, ((T.filter (fun z => z.1 = u₀)).card : ℝ) ≤
      C2Impl * (1 + (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ)) := fun u₀ =>
    logLeFinrank_12 hκ hLtInProof_12 he1 hB inlInr realInProof_136 hT2Impl T
      (fun z hz => ⟨(hT z hz).1.1, (hT z hz).1.2, (hT z hz).2.2.1, (hT z hz).2.2.2.1⟩) u₀
  have coeffInProof_52 := cardLeImage_2 T _ hSLeUniv
  have hRpowLeRpow : 0 ≤ FractionRingMvPolynomialCarrier := by rw [hKf]; positivity
  have hIntermediateFieldIdentity_16 : 0 ≤ intermediateFieldInProof_12 := by rw [hKLeL]; positivity
  have hNLeP : 1 ≤ N ^ (10 / 11 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have hLeTransIdentity_135 : 1 ≤ maxInProof_134 := by rw [maxInProof_131]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hS0 : 0 ≤ 2 * (2 * (a + κ) / padicIntDistinct + 1) * (intermediateFieldInProof_12 / e1) ^ (10 / 11 : ℝ) := by positivity
  by_cases hA : Y ^ (11 / 10 : ℝ) ≤ N
  · have hTraceIdentity : Y ≤ N ^ (10 / 11 : ℝ) := by
      calc Y = (Y ^ (11 / 10 : ℝ)) ^ (10 / 11 : ℝ) := by rw [← Real.rpow_mul hY0Impl.le]; norm_num
        _ ≤ N ^ (10 / 11 : ℝ) := Real.rpow_le_rpow (by positivity) hA (by norm_num)
    have hsq : (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ) = (1 / e1) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) / B := by
      rw [show N / (e1 * B ^ 2) = (1 / e1) * N / B ^ 2 by field_simp,
        Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) inlInr]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB0]; norm_num
    have hPowIdentity_971 : N ^ (1 / 2 : ℝ) ≤ N ^ (10 / 11 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    have hYB' : Y / B ≤ 1 := div_le_one_of_le₀ hSubmoduleDepMembership hB0
    rw [hsq] at coeffInProof_52
    calc (T.card : ℝ) ≤ _ := coeffInProof_52
      _ ≤ (2 * (a + κ) * Y) * (C2Impl * (1 + (1 / e1) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) / B)) := by
          gcongr
      _ = 2 * (a + κ) * C2Impl * (Y + (1 / e1) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) * (Y / B)) := by ring
      _ ≤ 2 * (a + κ) * C2Impl *
          (N ^ (10 / 11 : ℝ) + (1 / e1) ^ (1 / 2 : ℝ) * N ^ (10 / 11 : ℝ) * 1) := by
          gcongr
      _ = 2 * (a + κ) * FractionRingMvPolynomialCarrier * N ^ (10 / 11 : ℝ) := by rw [hKf]; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith only [mul_le_mul_of_nonneg_left hLeTransIdentity_135 (by positivity : 0 ≤ 2 * (a + κ) * FractionRingMvPolynomialCarrier),
            mul_nonneg hRpowLeRpow hS0]
  · rw [not_le] at hA
    have hNB : N ≤ B ^ 2 := by
      have h1 : Y ^ (11 / 10 : ℝ) ≤ Y ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hHahnSeriesIdentity (by norm_num)
      rw [← matrixInProof_88] at h1
      linarith only [hA, h1, mul_le_mul_of_nonneg_left hB hB0]
    have hq : N / (e1 * B ^ 2) ≤ 1 / e1 := by
      rw [div_le_div_iff₀ (by positivity) he1]
      linarith only [mul_le_mul_of_nonneg_right hNB he1.le]
    have hq' := Real.rpow_le_rpow (by positivity) hq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hPowEqBy_732 : C2Impl * (1 + (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ)) ≤ FractionRingMvPolynomialCarrier := by
      rw [hKf]
      exact mul_le_mul_of_nonneg_left (by linarith) submoduleMatrix_8
    have hCardIdentity_17 : (T.card : ℝ) ≤ ((T.image Prod.fst).card : ℝ) * FractionRingMvPolynomialCarrier :=
      coeffInProof_52.trans (mul_le_mul_of_nonneg_left hPowEqBy_732 (Nat.cast_nonneg _))
    by_cases hbig : maxInProof_134 ≤ Y
    · rcases T.eq_empty_or_nonempty with hTe | ⟨z0, hz0Impl⟩
      · rw [hTe, Finset.card_empty, Nat.cast_zero]
        have h0 : 0 ≤ 2 * (a + κ) * maxInProof_134 := mul_nonneg (by positivity) (by linarith only [hLeTransIdentity_135])
        exact mul_nonneg (mul_nonneg hRpowLeRpow (by linarith only [h0, hS0])) (by positivity)
      have hz := hT z0 hz0Impl
      have hlb := logHeightLePow hκ hLtInProof_12 hc1 pderivInProof_11 coefficientNormInProof z0 hz.1.1 hz.1.2 hz.2.1
      rw [← hKLeL] at hlb
      have hIntermediateFieldEqBy_9 : Y ^ (19 / 20 : ℝ) ≤ intermediateFieldInProof_12 / e1 * N := by
        have h1 : Y ^ (19 / 20 : ℝ) = B ^ (19 / 30 : ℝ) := by
          rw [hAlgebraMapEqAeval, ← Real.rpow_mul hB0]; norm_num
        have h2 : B ^ (19 / 30 : ℝ) ≤ (z0.2 : ℝ) ^ (19 / 30 : ℝ) :=
          Real.rpow_le_rpow hB0 hz.2.2.2.1 (by norm_num)
        have h3 := mul_le_mul_of_nonneg_left hz.2.2.1 hIntermediateFieldIdentity_16
        rw [h1, div_mul_eq_mul_div, le_div_iff₀ he1]
        linarith only [mul_le_mul_of_nonneg_left h2 he1.le, hlb, h3]
      have hIntermediateFieldEqBy_13 : Y ^ (5 / 6 : ℝ) ≤ (intermediateFieldInProof_12 / e1) ^ (10 / 11 : ℝ) * N ^ (10 / 11 : ℝ) := by
        calc Y ^ (5 / 6 : ℝ) ≤ Y ^ (19 / 22 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hHahnSeriesIdentity (by norm_num)
          _ = (Y ^ (19 / 20 : ℝ)) ^ (10 / 11 : ℝ) := by rw [← Real.rpow_mul hY0Impl.le]; norm_num
          _ ≤ (intermediateFieldInProof_12 / e1 * N) ^ (10 / 11 : ℝ) := Real.rpow_le_rpow (by positivity) hIntermediateFieldEqBy_9 (by norm_num)
          _ = _ := Real.mul_rpow (by positivity) inlInr
      have hByIdentity_614 : ContainsSpecialLinearPtsCondition ≤ Y := by
        have : ContainsSpecialLinearPtsCondition ≤ maxInProof_134 := by rw [maxInProof_131]; exact le_trans (le_max_left _ _) (le_max_left _ _)
        linarith
      have hPowEqBy_485 : IdealValuationSubringCondition_2 ^ 8 ≤ Y := by
        have : IdealValuationSubringCondition_2 ^ 8 ≤ maxInProof_134 := by rw [maxInProof_131]; exact le_max_right _ _
        linarith
      have hWp : 0 < padicIntDistinct * Y ^ (1 / 6 : ℝ) := by positivity
      have prodMulDistribHprod : ∀ z ∈ T, vAddRingChar * Y ≤ z.1 ∧ vAddRingChar * z.1 ≤ Y ∧ vAddRingChar * Y ^ (3 / 2 : ℝ) ≤ z.2 ∧
          vAddRingChar * z.2 ≤ Y ^ (3 / 2 : ℝ) := by
        intro z hz
        obtain ⟨hu1, hu2⟩ := hptImpl z hz
        have hv1 := (hT z hz).2.2.2.1
        have hv2Impl := (hT z hz).2.2.2.2
        rw [← matrixInProof_88]
        have hu0 : 0 ≤ (z.1 : ℝ) := le_trans (by positivity) hu1
        have hv0Impl : 0 ≤ (z.2 : ℝ) := by linarith only [hv1, hB0]
        refine ⟨?_, ?_, ?_, ?_⟩
        · linarith only [mul_le_mul_of_nonneg_right hLe_156 hY0Impl.le, hu1]
        · have h1 := mul_le_mul_of_nonneg_right hAddBound_46 hu0
          have h2 : 1 / (2 * (a + κ)) * (z.1 : ℝ) ≤ Y := by
            rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith only [hu2]
          linarith only [h1, h2]
        · linarith only [mul_le_mul_of_nonneg_right hLe_152 hB0, hB0, hv1]
        · linarith only [mul_le_mul_of_nonneg_right hLe_152 hv0Impl, hv2Impl]
      have hIccMembership := imageLeAdd T
        (fun z => vAddRingChar * Y ≤ z.1 ∧ vAddRingChar * z.1 ≤ Y ∧
          vAddRingChar * Y ^ (3 / 2 : ℝ) ≤ z.2 ∧ vAddRingChar * z.2 ≤ Y ^ (3 / 2 : ℝ))
        (fun z => Y ^ (9 / 4 : ℝ) < |(val G z : ℝ)|) (2 * (a + κ) * Y)
        (padicIntDistinct * Y ^ (1 / 6 : ℝ)) hWp hM0Impl
        (fun z hz => ⟨le_trans (by positivity) (hptImpl z hz).1, (hptImpl z hz).2⟩)
        (fun z hz => ⟨prodMulDistribHprod z hz, not_lt.2 (arithmeticDeduction_5 hcs hC0Impl hκ hLtInProof_12 hHahnSeriesIdentity hfv pderivInProof_11 z (hT z hz).1.1
          (hT z hz).2.1 (hT z hz).2.2.1 (by rw [← matrixInProof_88]; exact (hT z hz).2.2.2.1)
          (by rw [← matrixInProof_88]; exact (hT z hz).2.2.2.2) hA.le (by rw [← hKG]; exact hPowEqBy_485))⟩)
        (hW Y hByIdentity_614)
      have hLeTransIdentity_69 : Y ^ (5 / 6 : ℝ) * Y ^ (1 / 6 : ℝ) = Y := by rw [← Real.rpow_add hY0Impl]; norm_num
      have hdivImpl : 2 * (a + κ) * Y / (padicIntDistinct * Y ^ (1 / 6 : ℝ)) =
          2 * (a + κ) / padicIntDistinct * Y ^ (5 / 6 : ℝ) := by
        rw [div_eq_iff hWp.ne']
        calc 2 * (a + κ) * Y = 2 * (a + κ) * (Y ^ (5 / 6 : ℝ) * Y ^ (1 / 6 : ℝ)) := by rw [hLeTransIdentity_69]
          _ = _ := by field_simp
      have hPowEqLeTrans_6 : 1 ≤ Y ^ (5 / 6 : ℝ) := Real.one_le_rpow hHahnSeriesIdentity (by norm_num)
      rw [hdivImpl] at hIccMembership
      have hcnt : ((T.image Prod.fst).card : ℝ) ≤ 2 * (2 * (a + κ) / padicIntDistinct + 1) * Y ^ (5 / 6 : ℝ) := by
        linarith only [hIccMembership, hPowEqLeTrans_6]
      calc (T.card : ℝ) ≤ ((T.image Prod.fst).card : ℝ) * FractionRingMvPolynomialCarrier := hCardIdentity_17
        _ ≤ (2 * (2 * (a + κ) / padicIntDistinct + 1) * Y ^ (5 / 6 : ℝ)) * FractionRingMvPolynomialCarrier := by gcongr
        _ ≤ (2 * (2 * (a + κ) / padicIntDistinct + 1) *
            ((intermediateFieldInProof_12 / e1) ^ (10 / 11 : ℝ) * N ^ (10 / 11 : ℝ))) * FractionRingMvPolynomialCarrier := by
            gcongr
        _ = FractionRingMvPolynomialCarrier * (2 * (2 * (a + κ) / padicIntDistinct + 1) * (intermediateFieldInProof_12 / e1) ^ (10 / 11 : ℝ)) *
            N ^ (10 / 11 : ℝ) := by ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            linarith only [mul_nonneg hRpowLeRpow (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (a + κ))
              (by linarith only [hLeTransIdentity_135] : (0 : ℝ) ≤ maxInProof_134))]
    · rw [not_le] at hbig
      have h1 : 2 * (a + κ) * maxInProof_134 * FractionRingMvPolynomialCarrier ≤
          FractionRingMvPolynomialCarrier * (2 * (a + κ) * maxInProof_134 + 2 * (2 * (a + κ) / padicIntDistinct + 1) * (intermediateFieldInProof_12 / e1) ^ (10 / 11 : ℝ)) := by
        linarith only [mul_nonneg hRpowLeRpow hS0]
      calc (T.card : ℝ) ≤ ((T.image Prod.fst).card : ℝ) * FractionRingMvPolynomialCarrier := hCardIdentity_17
        _ ≤ 2 * (a + κ) * Y * FractionRingMvPolynomialCarrier := by gcongr
        _ ≤ 2 * (a + κ) * maxInProof_134 * FractionRingMvPolynomialCarrier := by gcongr
        _ ≤ _ := h1.trans (le_mul_of_one_le_right (by positivity) hNLeP)

end Arithmetic.Deduction.BinaryValues.SliceMulRpowTheory
