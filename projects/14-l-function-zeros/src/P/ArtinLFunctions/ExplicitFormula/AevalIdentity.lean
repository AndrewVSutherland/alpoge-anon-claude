module

public import P.ArtinLFunctions.ExplicitFormula.FinitePlaceLeLog
public import P.ArtinLFunctions.ExplicitFormula.IicExpEqExp
public import P.ArtinLFunctions.ExplicitFormula.IicExpLeIicRexp
public import P.ArtinLFunctions.ExplicitFormula.CexpBound
public import P.ArtinLFunctions.ExplicitFormula.ExpBound
public import P.ArtinLFunctions.ExplicitFormula.TermIdx
public import P.ArtinLFunctions.ExplicitFormula.BallDetIdentity
public import P.ArtinLFunctions.ExplicitFormula.ENNRealBound5
public import P.ArtinLFunctions.TestFunctionApproximation.SumLeTarget
public import P.ArtinLFunctions.ExplicitFormula.OneLeLog

@[expose] public section

namespace ArtinLSeries

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem MatrixInProof_3.aevalIdentity_278 (D : MatrixInProof_3 sh) (hq : PowerSeriesCondition sh) (hsh : ZeroFreeHalfPlane.PrimeCondition_3 sh)
    (h0 : ∑ σ : G, D.aevalIdentity_4 0 σ = 0) (γ : ℝ) : StarRingEndCondition (D.aevalIdentity_4 γ) := by
  by_contra hγ
  obtain ⟨ψ, hψ, κ, hκ, MvPolynomialTotalDegreeCondition, T1, hT⟩ := D.eNNRealBound_18 h0 hγ
  obtain ⟨C0, hC0Impl, hMinInProof_20⟩ := sumLeTarget hq hsh γ ψ hψ
  obtain ⟨subgroupEquiv_3, hCm⟩ := cexpBound_4 (G := G)
  have hA : 0 ≤ D.coefInProof :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun σ _ => norm_nonneg _
  obtain ⟨ackBound_4, kInProof, hPadicValInt_2⟩ := ackBoundPos hκ D.coefInProof MvPolynomialTotalDegreeCondition hA
  have hSubMemIdeal_2 : 0 < 1 + |γ| := by positivity
  obtain ⟨e2, he2Impl, hAddEqBy_93⟩ :=
    D.cexpLeENNReal (ackBound_4 / (4 * (C0 * (1 + |γ|)) ^ 2)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 4 (1 / e2))
  have hLtOfLeOfLtIdentity_15 : (4 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hltInProof_2 : 4 ≤ m := by exact_mod_cast hLtOfLeOfLtIdentity_15.le
  have hByIdentity_685 : 1 / (m : ℝ) ≤ e2 := by
    have h1 : 1 / e2 < m := lt_of_le_of_lt (le_max_right _ _) hm
    rw [div_lt_iff₀ he2Impl] at h1
    rw [div_le_iff₀ hmpos]
    linarith
  obtain ⟨e1, he1, hAckBound_9⟩ := D.cexpLeENNReal (ackBound_4 / (4 * (C0 * m) ^ 2)) (by positivity)
  have hExpPosIdentity : 0 < min e1 (1 / (4 * (m : ℝ))) := lt_min he1 (by positivity)
  obtain ⟨K0, A', C1, hK⟩ := hMinInProof_20 m (min e1 (1 / (4 * (m : ℝ)))) hltInProof_2 hExpPosIdentity (min_le_right _ _)
  obtain ⟨affineHeightIdeal, hAddIdentity_11⟩ := iicExpLeIicRexp hsh K0
  obtain ⟨ε, hε, hLtInProof_15, δ, hδ, powerSeries, hIndepIffDivisorsImage, hfin⟩ :=
    oneLeLog_29 hκ MvPolynomialTotalDegreeCondition A' C1 ((|affineHeightIdeal| + 1 / (2 * Real.pi) * |subgroupEquiv_3|) * C0)
  obtain ⟨T, hTT, F, colIdentityMemValuationSubring, BinaryPolynomialImpl, hFtImpl, hF0, hMap_2, hdec, hPi, hP1, hP2, logbInProof_3⟩ :=
    hK ε δ (max powerSeries T1) hε hLtInProof_15 hδ
  have hT0Impl : powerSeries ≤ T := le_trans (le_max_left _ _) hTT
  have coefficientNormInProof : T1 ≤ T := le_trans (le_max_right _ _) hTT
  obtain ⟨hLeAntisymmIdentity_2, hbig⟩ := hfin T hT0Impl
  have hLtOfLtOfLeIdentity : 0 < T := by linarith
  have hMulEqBy_43 : 2 * ε * T ≤ T := by
    have h2 : 2 * ε ≤ 1 := by linarith
    calc 2 * ε * T ≤ 1 * T := mul_le_mul_of_nonneg_right h2 hLtOfLtOfLeIdentity.le
      _ = T := one_mul T
  obtain ⟨hint, ⟨δ0, hValueNonneg, hZ0⟩, hZs⟩ := hT T (2 * ε * T) coefficientNormInProof hLeAntisymmIdentity_2 hMulEqBy_43
  set u0 := 2 * ε * T with hu0
  set matrixInProof_20 := logInProof_27 u0 T with hMatrixBound_2
  have hMatrixNonneg_2 : 0 ≤ matrixInProof_20 := by
    rw [hMatrixBound_2]
    unfold logInProof_27
    have : 0 ≤ T / u0 := div_nonneg hLtOfLtOfLeIdentity.le (by linarith)
    exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  set isLocalRingIffValuation := rexpInProof T (expInProof_33 F) * eNNRealLeMetric T (expInProof_33 F) / Fintype.card G with hResultantIdentity
  have hLtMinIdentity_3 : 0 < min (min δ0 (1 / 4)) (1 / (T * (|isLocalRingIffValuation| + 1))) :=
    lt_min (lt_min hValueNonneg (by norm_num)) (by positivity)
  set δ' := min (min δ0 (1 / 4)) (1 / (T * (|isLocalRingIffValuation| + 1))) with liftDerivationOfKerEqSpanCoord
  have hValueNonneg_5 : δ' ≤ δ0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hLeTransIdentity_147 : δ' ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hOneBound_50 : δ' ≤ 1 := by linarith
  have hMulEqBy_119 : δ' * T * |isLocalRingIffValuation| ≤ 1 := by
    have h1 : δ' ≤ 1 / (T * (|isLocalRingIffValuation| + 1)) := min_le_right _ _
    have h2 : δ' * (T * (|isLocalRingIffValuation| + 1)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at h1
    have h3 : 0 ≤ δ' * T := by positivity
    nlinarith [abs_nonneg isLocalRingIffValuation]
  have hE := D.iicExpEqExp hsh hLtOfLtOfLeIdentity hLtMinIdentity_3 hLeTransIdentity_147 hFtImpl
  have primeInProof_32 := hAddIdentity_11 T δ' F hLtOfLtOfLeIdentity hLtMinIdentity_3.le hFtImpl hF0
  have separableInProof_20 := hCm T δ' F hLtOfLtOfLeIdentity hLtMinIdentity_3 hLeTransIdentity_147 hFtImpl
  have hclosedInProof_4 := expBound_137 hLtOfLtOfLeIdentity.le hLtMinIdentity_3.le hFtImpl hF0
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hExpBound_19 : Real.exp (-(δ' * T)) * isLocalRingIffValuation ≤
      (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ') * u))) *
        (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ') * u)) / Fintype.card G := by
    rw [hResultantIdentity, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hclosedInProof_4 hG.le
  have hexpImpl := subLeExp_3 (x := δ' * T) (r := isLocalRingIffValuation) (by positivity) hMulEqBy_119
  have hSumIdentity_65 : 0 ≤ ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 :=
    Finset.sum_nonneg fun τ _ =>
      intervalIntegral.integral_nonneg hLtOfLtOfLeIdentity.le fun u _ => sq_nonneg _
  have hM1 : 0 ≤ C0 * m * matrixInProof_20 := by positivity
  have hMinIdentity_12 := hAckBound_9 (min e1 (1 / (4 * (m : ℝ)))) (C0 * m * matrixInProof_20) T δ' colIdentityMemValuationSubring hExpPosIdentity (min_le_left _ _)
    hM1 hLtMinIdentity_3 hOneBound_50 (fun τ t => hP1 τ t)
  have hM2 : 0 ≤ C0 * (1 + |γ|) * matrixInProof_20 := by positivity
  have hMatrixIdentity_173 := hAddEqBy_93 (1 / (m : ℝ)) (C0 * (1 + |γ|) * matrixInProof_20) T δ' BinaryPolynomialImpl (by positivity) hByIdentity_685 hM2
    hLtMinIdentity_3 hOneBound_50 (fun τ t => ⟨by rw [mul_one_div]; exact (hP2 τ t).1, (hP2 τ t).2⟩)
  have hq1Impl : ackBound_4 / (4 * (C0 * m) ^ 2) * (C0 * m * matrixInProof_20) ^ 2 = ackBound_4 / 4 * matrixInProof_20 ^ 2 := by
    field_simp
  have hq2Impl : ackBound_4 / (4 * (C0 * (1 + |γ|)) ^ 2) * (C0 * (1 + |γ|) * matrixInProof_20) ^ 2 = ackBound_4 / 4 * matrixInProof_20 ^ 2 := by
    field_simp
  rw [hq1Impl] at hMinIdentity_12
  rw [hq2Impl] at hMatrixIdentity_173
  have hZP : D.eNNReal_4 T δ' (colIdentityMemValuationSubring + BinaryPolynomialImpl) ≤
      2 * ENNReal.ofReal (ackBound_4 / 4 * matrixInProof_20 ^ 2) + 2 * ENNReal.ofReal (ackBound_4 / 4 * matrixInProof_20 ^ 2) :=
    le_trans (D.eNNRealBound_21 (fun τ => (hPi τ).1) (fun τ => (hPi τ).2)) (by gcongr)
  have hZF := hZs δ' hLtMinIdentity_3 hOneBound_50
  have hptImpl := hPadicValInt_2 matrixInProof_20 _ _ hZF hZP
  have hne1 : D.eNNReal_4 T δ' (target γ ψ u0 T) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZF
  have hne2 : D.eNNReal_4 T δ' (colIdentityMemValuationSubring + BinaryPolynomialImpl) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [ENNReal.mul_eq_top]) hZP
  have hFeqImpl : F = target γ ψ u0 T + (colIdentityMemValuationSubring + BinaryPolynomialImpl) := by
    funext τ u
    simp only [Pi.add_apply]
    rw [hdec τ u]
    ring
  have hCoefENNRealIdentity := D.coefENNReal (P := colIdentityMemValuationSubring + BinaryPolynomialImpl) hLtMinIdentity_3 hint (fun τ => (hPi τ).1.add (hPi τ).2) hne1 hne2
  rw [← hFeqImpl] at hCoefENNRealIdentity
  have hMatrixEqBy_14 : D.expBoundConjIdentity T δ' F ≤ -(κ * matrixInProof_20 ^ 2) + MvPolynomialTotalDegreeCondition * (matrixInProof_20 + u0) + κ / 4 * matrixInProof_20 ^ 2 := by
    have h1 := (abs_le.mp hCoefENNRealIdentity).2
    have h2 := hZ0 δ' hLtMinIdentity_3 hValueNonneg_5
    linarith
  have hMulNePiNeZero : 0 < 1 / (2 * Real.pi) := by positivity
  have hA1 := mul_le_mul_of_nonneg_left separableInProof_20 hMulNePiNeZero.le
  have hA2 := mul_le_mul_of_nonneg_left hMatrixEqBy_14 hMulNePiNeZero.le
  have hS : affineHeightIdeal * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) +
      1 / (2 * Real.pi) * (subgroupEquiv_3 * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) ≤
      (|affineHeightIdeal| + 1 / (2 * Real.pi) * |subgroupEquiv_3|) * C0 * u0 := by
    have e1 : affineHeightIdeal * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) ≤ |affineHeightIdeal| * (C0 * u0) :=
      le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) hSumIdentity_65)
        (mul_le_mul_of_nonneg_left hMap_2 (abs_nonneg _))
    have e2 : subgroupEquiv_3 * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) ≤ |subgroupEquiv_3| * (C0 * u0) :=
      le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) hSumIdentity_65)
        (mul_le_mul_of_nonneg_left hMap_2 (abs_nonneg _))
    have e3Impl := mul_le_mul_of_nonneg_left e2 hMulNePiNeZero.le
    linarith
  have s1 : isLocalRingIffValuation - 1 + 1 / (2 * Real.pi) * -(subgroupEquiv_3 * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) -
      1 / (2 * Real.pi) * (-(κ * matrixInProof_20 ^ 2) + MvPolynomialTotalDegreeCondition * (matrixInProof_20 + u0) + κ / 4 * matrixInProof_20 ^ 2) ≤
      iicExp sh 0 T δ' (expInProof_33 F) := by
    rw [hE]
    linarith [hExpBound_19, hexpImpl, hA1, hA2]
  have s2 : 1 / (2 * Real.pi) * (3 / 4 * κ) * matrixInProof_20 ^ 2 ≤ 1 + 1 / (2 * Real.pi) * MvPolynomialTotalDegreeCondition * (matrixInProof_20 + u0) +
      (iicRexp sh K0 T (expInProof_33 F) - isLocalRingIffValuation) +
      (affineHeightIdeal * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) +
        1 / (2 * Real.pi) * (subgroupEquiv_3 * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2)) := by
    linarith [s1, primeInProof_32]
  linarith [s2, logbInProof_3, hS, hbig]

end ArtinLSeries
