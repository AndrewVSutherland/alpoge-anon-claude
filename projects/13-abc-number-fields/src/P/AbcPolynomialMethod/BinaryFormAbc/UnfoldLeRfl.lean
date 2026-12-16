import P.NumberFieldHouses.CandidateOrderBounds.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.BinaryFormAbc.MaxCandidateOrderUnfold
import P.AbcPolynomialMethod.BinaryFormAbc.MaxCandidateOrderUnfold2
import P.AbcPolynomialMethod.BinaryFormAbc.HfdefWittVector
import P.AbcPolynomialMethod.BinaryFormAbc.ArithmeticConditionCondition
import P.AbcPolynomialMethod.BinaryFormAbc.RangeCoeffEval
import P.AbcPolynomialMethod.BinaryFormAbc.XPowEqMonomial
import P.AbcPolynomialMethod.BinaryFormAbc.HcoefHleadHcoeffHnorm
import P.AbcPolynomialMethod.BinaryFormAbc.ArithmeticAlg
import P.NumberFieldHouses.CandidateOrderBounds.ComputableRangeCondition
import P.AbcPolynomialMethod.BinaryFormAbc.Factorial
import P.AbcPolynomialMethod.TowerConstants.CardCondition2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.KeepKeepData
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.modularFormCard Arithmetic.BinaryForms AllDegreesForm.BinaryForms

private def inlInProof_13 (q r : ℕ) (h o A J c : ℝ) (x : ArithmeticAllDegreesFormCarrier r) : ℝ :=
  if x = .inl 0 ∨ x = .inl 1 then (h + o) / J
  else if x = .inl 2 then (q * h - A + o) / (r * J)
  else if x = .inl 3 then (A + o) / J else c

private theorem inlIdentity_45 (q r : ℕ) (h o A J c : ℝ) :
    inlInProof_13 q r h o A J c ∘ elimInl r = betaInProof q r h o A J (fun _ => c) := by
  funext x
  rcases x with i | j
  · fin_cases i <;> simp (config := {decide := true}) [inlInProof_13, betaInProof, elimInl]
  · simp [inlInProof_13, betaInProof, elimInl]

private theorem inlBound_5 {r q K : ℕ} (hr : 1 ≤ r) {h o A J : ℝ} {ℓ : ArithmeticAllDegreesFormCarrier r → ℝ}
    (ho : 0 ≤ o)
    (hOLeH : o ≤ h) (hA : 0 ≤ A) (hALeAdd : A ≤ q * h + o) (hJ0Impl : 0 < J) (hJImpl : 8 * ((K + q + 1) * h) ≤ J)
    (ha : ℓ (.inl 0) ≤ h + o) (hb : ℓ (.inl 1) ≤ h + o) (hβ : r * ℓ (.inl 2) ≤ q * h - A + o)
    (hc : ℓ (.inl 3) ≤ A + o) (hallImpl : ∀ x, ℓ x ≤ (K + q + 1) * (h + o)) (x : ArithmeticAllDegreesFormCarrier r) :
    ℓ x ≤ inlInProof_13 q r h o A J ((K + q + 1) * (h + o) / J) x * J ∧
      inlInProof_13 q r h o A J ((K + q + 1) * (h + o) / J) x ≤ 1 / 4 ∧
      0 ≤ inlInProof_13 q r h o A J ((K + q + 1) * (h + o) / J) x := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hh : 0 ≤ h := ho.trans hOLeH
  have coeffInProof_59 : 0 ≤ q * h := mul_nonneg hq hh
  have hLe_64 : 0 ≤ K * h := mul_nonneg hK hh
  have hJ' : 8 * (K * h) + 8 * (q * h) + 8 * h ≤ J := by linarith
  unfold inlInProof_13
  split_ifs with h1 h2 h3
  · refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ hJ0Impl.ne']
      rcases h1 with rfl | rfl <;> assumption
    · rw [div_le_iff₀ hJ0Impl]
      linarith
  · subst h2
    refine ⟨?_, ?_, div_nonneg (by linarith) (by positivity)⟩
    · have e : (q * h - A + o) / (r * J) * J = (q * h - A + o) / r := by field_simp
      rw [e, le_div_iff₀ (by linarith)]
      linarith
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hr') hJ0Impl.le]
  · subst h3
    refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ hJ0Impl.ne']
      exact hc
    · rw [div_le_iff₀ hJ0Impl]
      linarith
  · refine ⟨by rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact hallImpl x, ?_, by positivity⟩
    rw [div_le_iff₀ hJ0Impl]
    have : (K + q + 1) * (h + o) ≤ (K + q + 1) * (2 * h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

theorem unfoldLeRfl {e₀ : ℕ} (he : 1 ≤ e₀) (hcomapEq : NumberFieldMvPolynomialCondition_14) (B : ℕ → ℕ) (s : ℕ)
    (memSupportIffCoeffSum kf : ℕ → ℕ) (q n : ℕ) (hq : 3 ≤ q)
    (hcert : IhCasesCondition q s memSupportIffCoeffSum kf) (hB : NumberFieldCardCondition_4 (fun F _ _ ι κ _ _ => ArithmeticAllDegreesFormCondition_6 F ι κ) e₀
        (memSupportIffCoeffSum (cardMaxCandidateOrder s q n) + 1)
      (max (maxCandidateOrder q n ^ 2 + 11) (memSupportIffCoeffSum (cardMaxCandidateOrder s q n) + 1)) B) :
    NumberFieldMvPolynomialCondition_15 q (1 / (n + 1)) e₀ (maxCandidateOrder_2 B s memSupportIffCoeffSum kf q n) := by
  intro F _ _ G H hG hsq hH hHG a b hb hy intermediateFieldAdjoin_53
  by_contra hcon
  unfold maxCandidateOrder_2 arithmeticAllDegreesForm_5 at intermediateFieldAdjoin_53
  obtain ⟨hgk, -, hMulEqMulLeMul, hk2Impl, hmkImpl, hdegImpl, hr2Impl, hLBound, hKLeJ⟩ :=
    maxCandidateOrderUnfold s (memSupportIffCoeffSum (cardMaxCandidateOrder s q n)) (kf (cardMaxCandidateOrder s q n)) 1 q n le_rfl hq
  set l := cardMaxCandidateOrder s q n
  set m := memSupportIffCoeffSum l
  set κ := kf l
  set r := maxCandidateOrder q n
  set k := arithmeticAbelianHeights_8 s m κ 1 q n
  set Q := B k
  set Φ := 100 * (q + r) ^ 5 * (3 * submoduleMaxBeta q s l m + 9 + Q) + Q with hΦ
  set hgt := AbcStatement.ht ((a : F) / b)
  set N := heightOneSpectrumIntValuation_2 q G a b
  set o := logFinrank_7 q r F H
  obtain ⟨hR0Impl, hmono, -, hpowImpl, -⟩ := logBound_18 e₀ F
  have hd1Impl : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hL : 1 ≤ 1 + Real.log (Module.finrank ℚ F) := by linarith [Real.log_nonneg hd1Impl]
  have indepInProof_39 : 1 ≤ (1 + Real.log (Module.finrank ℚ F) + cfInProof F) := by linarith
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hqr : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have hoe : o = 100 * ((q : ℝ) + r) ^ 5 *
      (H + (1 + Real.log (Module.finrank ℚ F) + cfInProof F)) := rfl
  have hPrimrecSuccIdentity : 100 ≤ o := by
    have hX : 1 ≤ H + (1 + Real.log (Module.finrank ℚ F) + cfInProof F) := by linarith
    have := mul_le_mul hqr hX zero_le_one (by linarith)
    rw [hoe]
    linarith
  have hFieldTermLeMul := hpowImpl Φ 1 he
  have hHahnSeriesIdentity_5 : (Φ : ℝ) = 100 * ((q : ℝ) + r) ^ 5 * (3 * submoduleMaxBeta q s l m + 9 + Q) + Q := by
    rw [hΦ]
    push_cast
    ring
  have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have haE : (0 : ℝ) ≤ submoduleMaxBeta q s l m := Nat.cast_nonneg _
  have hPrimrecSuccEqZero_3 : (3 * (submoduleMaxBeta q s l m : ℝ) + 9 + Q) * o ≤ hgt := by
    have e : (Φ : ℝ) * H + Φ * ((1 + Real.log (Module.finrank ℚ F)) ^ 1 + cfInProof F) =
        (3 * (submoduleMaxBeta q s l m : ℝ) + 9 + Q) * o + Q *
            (H + (1 + Real.log (Module.finrank ℚ F) + cfInProof F)) := by
      rw [hHahnSeriesIdentity_5, hoe]
      ring
    have : (0 : ℝ) ≤ Q * (H + (1 + Real.log (Module.finrank ℚ F) + cfInProof F)) :=
      mul_nonneg hAevalGtElim (by linarith)
    linarith
  have hByIdentity_109 : existsLogCard e₀ Q F ≤ hgt := by
    have h1 := hmono Q Φ (Nat.le_add_left _ _)
    have h2 : (0 : ℝ) ≤ Φ * H := mul_nonneg (Nat.cast_nonneg _) hH
    linarith
  have hONonneg_2 : 0 ≤ o := by linarith
  have hOLeH : o ≤ hgt := (le_mul_of_one_le_left hONonneg_2 (by linarith)).trans hPrimrecSuccEqZero_3
  have hExpEqExpLeExp_4 : (3 * (submoduleMaxBeta q s l m : ℝ) + 8) * o ≤ hgt :=
      (mul_le_mul_of_nonneg_right (by linarith) hONonneg_2).trans hPrimrecSuccEqZero_3
  have hIsOpenEqErase : (Q : ℝ) * o ≤ hgt := (mul_le_mul_of_nonneg_right (by linarith) hONonneg_2).trans hPrimrecSuccEqZero_3
  have listHeightLog : 0 < hgt := by linarith
  obtain ⟨j, A, z, s₀, n₀, M, fd⟩ := hcomapEq F q r (submoduleMaxBeta_2 q m) G H a b hr2Impl hG hH hHG hb hy hOLeH
  set G' := mvPolynomialInProof_46 j G
  replace fd : NumberFieldMvPolynomialRelInlData q r (submoduleMaxBeta_2 q m) G' hgt N A o z s₀ n₀ M := fd
  have hCoeffEqBy : G'.IsHomogeneous q := (arithmeticInProof_47 (𝓞 F) (j : 𝓞 F) G).1 q hG
  obtain ⟨wittVectorSubfield_16, u₀, w₀, weierstrassCurve_32, hrootsInProof_8, hLead⟩ :=
      hcoefMvPolynomial F q j G o (by omega) hG hsq fd.lead hONonneg_2 fd.castNonnegDivNonneg.2.2.2
  set J := arithmeticInProof_25 1 q m hgt with hJImpl
  have hMvPolynomialEqCoeff : J = 10 * (2 * (submoduleMaxBeta_2 q m : ℝ) + 9 * q) * hgt := by
    rw [hJImpl, arithmeticInProof_25]
    push_cast
    ring
  have hK0 : (0 : ℝ) ≤ submoduleMaxBeta_2 q m := Nat.cast_nonneg _
  have hLe_64 : 0 ≤ (submoduleMaxBeta_2 q m : ℝ) * hgt := mul_nonneg hK0 listHeightLog.le
  have coeffInProof_59 : 3 * hgt ≤ q * hgt := mul_le_mul_of_nonneg_right hq' listHeightLog.le
  have hJ0Impl : 0 < J := by rw [hMvPolynomialEqCoeff]; positivity
  have hPowEqLeSelfPow_3 : 8 * (((submoduleMaxBeta_2 q m : ℝ) + q + 1) * hgt) ≤ J := by rw [hMvPolynomialEqCoeff]; linarith
  have hMulIdentity_79 : 90 * q * hgt ≤ J := by rw [hMvPolynomialEqCoeff]; linarith
  have hJ2 : 2 * hgt ≤ J := by linarith
  set c := ((submoduleMaxBeta_2 q m : ℝ) + q + 1) * (hgt + o) / J
  set τ := inlInProof_13 q r hgt o A J c
  have hwt := inlBound_5 (K := submoduleMaxBeta_2 q m) (ℓ := fun x => varLocalHeight (z x))
      (by omega : 1 ≤ r) hONonneg_2 hOLeH
    fd.range.1 fd.range.2 hJ0Impl hPowEqLeSelfPow_3 fd.point.1 fd.point.2.1 fd.unit.1 fd.unit.2 fd.all
  have hLe_54 : τ ∘ elimInl r = betaInProof q r hgt o A J (fun _ => c) :=
      inlIdentity_45 q r hgt o A J c
  set γ := inlInProof_4 1 q r s l m κ (τ ∘ elimInl r)
  have hN' : N ≤ ((q : ℝ) - 2 - 1 / (n + 1)) * hgt := (not_le.1 hcon).le
  obtain ⟨g0Impl, g1⟩ := maxCandidateOrderUnfold_2 1 q n s m κ hgt o A N (fun _ => c) le_rfl hq listHeightLog hONonneg_2
    (by rw [Nat.cast_one, mul_one]; exact hExpEqExpLeExp_4) fd.range.1 fd.range.2 hN'
  obtain ⟨g2, continuousLinearMapInProof⟩ := hdUnfold 1 q n s m κ hgt o A (fun _ => c) le_rfl hq listHeightLog hONonneg_2
    (by rw [Nat.cast_one, mul_one]; exact (mul_le_mul_of_nonneg_right (by linarith) hONonneg_2).trans hPrimrecSuccEqZero_3)
    fd.range.1 fd.range.2 1 le_rfl le_rfl
  rw [← hLe_54] at g0Impl g1 g2 continuousLinearMapInProof
  have hcard : r ^ 2 + 11 ≤ k := by
    have h4 : 2 * 2 ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul hr2Impl hr2Impl
    have e : r ^ 4 = r ^ 2 * r ^ 2 := by ring
    have : 4 * r ^ 2 ≤ r ^ 2 * r ^ 2 := Nat.mul_le_mul_right _ h4
    rw [e] at hdegImpl
    omega
  have hC := hB F (ArithmeticAllDegreesFormCarrier r) (Fin 5) 2 k J
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
        (by simp only [Fintype.card_fin]; omega) (by omega)
    (max_le hcard hmkImpl)
    (by linarith)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hMulEqDivMulCancel : ∀ x, varLocalHeight (z x) ≤ τ x * J ∧ τ x ≤ 1 / 4 := fun x => ⟨(hwt x).1, (hwt x).2.1⟩
  have toNatInProof_17 : ∀ i, TotalDegreeCoeffCondition k Q J (mvPolynomialInProof_33 r (submoduleMaxBeta_2 q m) G' s₀ n₀ M i) ∧
      eval z (mvPolynomialInProof_33 r (submoduleMaxBeta_2 q m) G' s₀ n₀ M i) = 0 := fun i => by
    obtain ⟨d1, d2⟩ := systemInProof_3 F q r
        (submoduleMaxBeta_2 q m) G' s₀ n₀ M o hr2Impl hCoeffEqBy hONonneg_2 fd.castNonnegDivNonneg.2.2.2 fd.castNonnegDivNonneg.1 fd.castNonnegDivNonneg.2.1
      fd.castNonnegDivNonneg.2.2.1 i
    refine ⟨⟨d1.trans hdegImpl, fun e => ?_⟩, fd.rel i⟩
    have := mul_le_mul_of_nonneg_left (d2 e) hAevalGtElim
    linarith
  have hXMemBound : ∀ i < 2, submoduleInProof_151 q s l m κ i ≤ k ∧ z (inlInProof_19 r i) ≠ 0 ∧ 0 ≤ γ i ∧
      γ i + 1 / (k : ℝ) ≤ submoduleInProof_151 q s l m κ i * (normFinrank (z (inlInProof_19 r i)) / J) := by
    intro i hi
    interval_cases i
    · have hg : ((1 : ℕ) : ℝ) * ((submoduleMaxBeta_2 q m : ℝ) * (hgt - o) + (1 - 2 / (r : ℝ)) * A - N - o) ≤
          normFinrank (z (inlInProof_19 r 0)) := by
        have hSphereMembership : (submoduleMaxBeta_2 q m : ℝ) * (hgt - o) + ((1 - 2 / (r : ℝ)) * A - N - o) ≤
            normFinrank (z (.inl 7)) :=
          fd.mvPolynomialInProof_4
        show _ ≤ normFinrank (z (.inl 7))
        rw [Nat.cast_one, one_mul]
        linarith
      exact ⟨hgk 0 (by omega), fd.ne.2.2.2.2, g0Impl,
        g1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg hJ0Impl.le)
            (Nat.cast_nonneg _))⟩
    · have hg : ((1 : ℕ) : ℝ) * (hgt - o) ≤ normFinrank (z (inlInProof_19 r 1)) := by
        rw [Nat.cast_one, one_mul]
        exact fd.point.2.2
      exact ⟨hgk 1 le_rfl, fd.ne.2.2.2.1, g2,
        continuousLinearMapInProof.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg hJ0Impl.le)
            (Nat.cast_nonneg _))⟩
  have hInlDistinct : s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * wittVectorSubfield_16 ≠ 0 := by
    obtain ⟨e1, e2, e3Impl, e4, -⟩ := fd.ne
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero e1 e2) e3Impl) e4)
        fd.lead) weierstrassCurve_32
  have hMvPolynomialLeNorm : normFinrank (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * wittVectorSubfield_16) ≤ k * J := by
    have e0 := (arithmeticAllDegreesForm_7 F (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * wittVectorSubfield_16) 1).2
    have e1 := (arithmeticAllDegreesForm_7 F (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G') wittVectorSubfield_16).1
    have e2 := (arithmeticAllDegreesForm_7 F (s₀ * n₀ * M * z (.inl 0)) (eval ![0, 1] G')).1
    have e3Impl := (arithmeticAllDegreesForm_7 F (s₀ * n₀ * M) (z (.inl 0))).1
    have e4 := (arithmeticAllDegreesForm_7 F (s₀ * n₀) M).1
    have e5 := (arithmeticAllDegreesForm_7 F s₀ n₀).1
    have hs0 : varLocalHeight s₀ ≤ o := (le_mul_of_one_le_left (valueNonneg_7 _) hr1).trans fd.castNonnegDivNonneg.1
    have h01Impl : varLocalHeight (eval ![0, 1] G') ≤ o := by
      rw [show eval ![0, 1] G' = G'.coeff
          (Finsupp.single 1 q) from NumberFieldMvPolynomialCondition_36.rangeCoeffEqCoeff hCoeffEqBy]
      exact fd.castNonnegDivNonneg.2.2.2 _
    have hMulEqBy_37 : (90 : ℝ) * q ≤ k := by
      have : 90 * q ≤ k := by omega
      exact_mod_cast this
    have hq2Impl : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by
      rw [sq]
      linarith [mul_le_mul hq' hq' (by norm_num) (by linarith)]
    have t1 : 90 * q * J ≤ k * J := mul_le_mul_of_nonneg_right hMulEqBy_37 hJ0Impl.le
    have t2 : 90 * q * (90 * q * hgt) ≤ 90 * q * J := mul_le_mul_of_nonneg_left hMulIdentity_79 (by positivity)
    have t3Impl : 9 * hgt ≤ (q : ℝ) ^ 2 * hgt := mul_le_mul_of_nonneg_right hq2Impl listHeightLog.le
    have univPiFinset : 8 * (q : ℝ) ^ 2 * (o + 1) ≤ 8 * (q : ℝ) ^ 2 * (2 * hgt) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [fd.castNonnegDivNonneg.2.1, fd.castNonnegDivNonneg.2.2.1, fd.point.1]
  obtain ⟨p, hp, σ, hMvPolynomialEqAeval, hkp, hkill⟩ := hC z (mvPolynomialInProof_33 r (submoduleMaxBeta_2 q m) G' s₀ n₀ M) (inlInProof_19 r)
    (submoduleInProof_151 q s l m κ) τ γ _ hMulEqDivMulCancel toNatInProof_17 hXMemBound hInlDistinct hMvPolynomialLeNorm
  simp only [map_mul, IsUnit.mul_iff] at hMvPolynomialEqAeval
  obtain ⟨⟨⟨⟨⟨us, un⟩, matrixInProof_133⟩, arithmeticActionDistBound⟩, hZMod_2⟩, hMatrix_31⟩ := hMvPolynomialEqAeval
  obtain ⟨θ, hθ, hPoint_4⟩ := rangeCoeffEval F p σ q G' wittVectorSubfield_16 u₀ w₀ (by omega) hCoeffEqBy hrootsInProof_8 hZMod_2 hMatrix_31
  obtain ⟨E, hE⟩ := WittVectorWeights.arithmeticAlg q s l m κ r k (hcert l) (by omega) hr2Impl hLBound le_rfl p hkp
      (σ (eval ![0, 1] G')) θ (σ s₀)
    (σ n₀) (σ M) hZMod_2 hθ us un matrixInProof_133 τ (fun x => (hwt x).2.2)
  have hρ : (fun i => MvPolynomial.map σ (mvPolynomialInProof_33 r (submoduleMaxBeta_2 q m) G' s₀ n₀ M i)) =
      mvPolynomialInProof_33 r (submoduleMaxBeta_2 q m) (mvPolynomialInProof_67 (σ (eval ![0, 1] G')) θ) (σ s₀) (σ n₀) (σ M) := by
    funext i
    rw [finCasesMvPolynomial, hPoint_4]
  rw [← hρ] at hE
  exact mapPowCoeffIdentity p (m + 1) (fun x => σ (z x)) (.inl 0) E (Nat.succ_pos m) arithmeticActionDistBound (hkill _ hE)

end Arithmetic.AllDegreesForm.KeepKeepData
