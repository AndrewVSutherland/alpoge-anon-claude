module
public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition4
import P.EffectiveHeightBounds.WittVectorHeights.HeightEqFinrank

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module PowerSeries Height

private def arithmeticInProof_50 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma valuePos_291 (k : ℕ) : 0 < arithmeticInProof_50 k := by
  unfold arithmeticInProof_50
  positivity

private lemma logIdentity_246 (k : ℕ) : log (arithmeticInProof_50 k : ℝ) = 2 ^ k * log 2 := by
  unfold arithmeticInProof_50
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  push_cast
  ring

private lemma logBound_487 {k p : ℕ} (hp : arithmeticInProof_50 k ≤ p) : 2 ^ k * log 2 ≤ log p := by
  have hpos : (0 : ℝ) < (arithmeticInProof_50 k : ℝ) := by exact_mod_cast valuePos_291 k
  have hle : (arithmeticInProof_50 k : ℝ) ≤ p := by exact_mod_cast hp
  rw [← logIdentity_246]
  exact Real.log_le_log hpos hle

private lemma powLeLog_11 {p : ℕ} (hp : corollariesInProof_4 ≤ p) : (10 : ℝ) ^ 45 ≤ log p := by
  have hp' : arithmeticInProof_50 160 ≤ p := hp
  have h1 := logBound_487 hp'
  have h2 : (10 : ℝ) ^ 45 ≤ 2 ^ 160 * log 2 := by
    have := Real.log_two_gt_d9
    nlinarith
  linarith

private lemma algebraMapIdentity_451 (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (x : F) : ht (algebraMap F L x) = ht x := by
  have _ : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have periodPair : (algebraMap F L ∘ ![x, 1]) = ![algebraMap F L x, 1] := by
    funext i
    fin_cases i <;> simp
  have differentiableOnEqExp : logHeight₁ (algebraMap F L x) = finrank F L * logHeight₁ x := by
    rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← periodPair, Arithmetic.MatrixConditionSubmonoidSingleData.heightEqFinrank]
  have hk : (0 : ℝ) < finrank F L := Nat.cast_pos.mpr Module.finrank_pos
  rw [ht, ht, differentiableOnEqExp, ← Module.finrank_mul_finrank ℚ F L]
  push_cast
  field_simp

private lemma jInvEqAlgebraMap {F L : Type} [Field F] [Field L] [Algebra F L]
    (W : WeierstrassCurve F) : jInv (W.baseChange L) = algebraMap F L (jInv W) := by
  rw [jInv, jInv, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
    map_div₀, map_pow]

private lemma valuationEqOne_190 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (h6Impl : w.valuation L (6 : L) = 1) :
    w.valuation L (1728 : L) = 1 := by
  have hEquivEqBy : w.valuation L (2 : L) ≤ 1 := by
    have h := w.valuation_le_one (K := L) (2 : 𝓞 L)
    exact_mod_cast h
  have hValuationEqValuationLeOne : w.valuation L (3 : L) ≤ 1 := by
    have h := w.valuation_le_one (K := L) (3 : 𝓞 L)
    exact_mod_cast h
  have h23 : w.valuation L (2 : L) * w.valuation L (3 : L) = 1 := by
    rw [← map_mul]
    norm_num
    exact h6Impl
  have h2 : w.valuation L (2 : L) = 1 := by
    refine le_antisymm hEquivEqBy ?_
    by_contra hlt
    rw [not_le] at hlt
    have : w.valuation L (2 : L) * w.valuation L (3 : L) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' hValuationEqValuationLeOne) hlt
    rw [h23] at this
    exact lt_irrefl _ this
  have : (1728 : L) = 6 ^ 3 * 2 ^ 3 := by norm_num
  rw [this, map_mul, map_pow, map_pow, h6Impl, h2]
  simp

private lemma vAddIdentity_34 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (j : L) (j₀ : ℤ) (h6Impl : w.valuation L (6 : L) = 1) (hj0 : j₀ = 0 ∨ j₀ = 1728)
    (aevalInProof_80 : w.valuation L (j - j₀) < 1) : vAdd w (j * (j - 1728)) = vAdd w (j - j₀) := by
  have h1728 := valuationEqOne_190 w h6Impl
  rcases hj0 with rfl | rfl
  · have hclImpl : w.valuation L j < 1 := by simpa using aevalInProof_80
    have hsub : w.valuation L (j - 1728) =    1 := by
      rw [(w.valuation L).map_sub_swap,
        (w.valuation L).map_sub_eq_of_lt_left (by rw [h1728]; exact hclImpl), h1728]
    simp only [vAdd, map_mul, hsub, mul_one, Int.cast_zero, sub_zero]
  · have hclImpl : w.valuation L (j - 1728) < 1 := by simpa using aevalInProof_80
    have hj : w.valuation L j = 1 := by
      have : j = 1728 + (j - 1728) := by ring
      rw [this, (w.valuation L).map_add_eq_of_lt_left  (by rw [h1728]; exact hclImpl), h1728]
    simp only [vAdd, map_mul, hj, one_mul]
    push_cast
    rfl

private lemma vAddBound_11 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {z s : L} (M : ℕ) (hz : z ≠ 0)
    (h : w.valuation L z ≤ w.valuation L s ^ M) : (M : ℤ) * vAdd w s ≤ vAdd w z := by
  have hValuationEqOne_3 : w.valuation L z ≠ 0 := by simpa using hz
  have hvs : w.valuation L s ^ M ≠ 0 := by
    intro h0
    exact hValuationEqOne_3 (le_antisymm (h0 ▸ h) zero_le)
  have differentiableOnEqExp := (WithZero.log_le_log hValuationEqOne_3 hvs).mpr h
  rw [WithZero.log_pow, nsmul_eq_mul] at differentiableOnEqExp
  simp only [vAdd]
  linarith

private lemma vAddLeLogHeight {L : Type} [Field L] [NumberField L] (hadmissible : NumberFieldHeightOneSpectrum_45)
    (hVolumeBound : NumberFieldHeightOneSpectrum_63) (p M : ℕ) (H : ℝ) (P : MvPolynomial (Fin 2) ℚ) (j j' : L)
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : ∀ w ∈ S, ∃ (j₀ : ℤ) (u : L) (φ : L⟦X⟧), CorollariesCondition_14 p j₀ u ∧ PowerSeriesCoeffCondition (j₀ : L) u φ ∧
      w.valuation L (6 : L) = 1 ∧ w.valuation L (j - j₀) < 1 ∧
      (∀ μ, w.valuation L (coeff μ φ) ≤ 1) ∧
      ∀ μ, w.valuation L (j' - j₀ - (trunc μ φ).eval (j - j₀)) ≤ w.valuation L (j - j₀) ^ μ)
    (hP : CoeffCondition_13 H P) (hvan : CharZeroMvPolynomialCondition_41 p M P)
    (hNeInProof : MvPolynomial.aeval ![j, j'] P ≠ 0) :
    (M : ℝ) * ∑ w ∈ S, (vAdd w (j * (j - 1728)) : ℝ) * log (Ideal.absNorm w.asIdeal) ≤
      logHeight₁ (MvPolynomial.aeval ![j, j'] P) := by
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun w hw => ?_) (hadmissible L _ S hNeInProof)
  obtain ⟨j₀, u, φ, hmult, lmulCharpoly_4, h6Impl, aevalInProof_80, hint, hcong⟩ := hS w hw
  have hj0 : j₀ = 0 ∨ j₀ = 1728 := by
    obtain ⟨a, b, θ, h | h⟩ := hmult
    · exact Or.inr h.1
    · exact Or.inl h.1
  have hdivImpl := hvan L j₀ u φ hmult lmulCharpoly_4
  have hvalImpl := hVolumeBound L w P H M j₀ φ j j' hP hdivImpl hint aevalInProof_80 hcong
  have hordImpl := vAddBound_11 w M hNeInProof hvalImpl
  rw [vAddIdentity_34 w j j₀ h6Impl hj0 aevalInProof_80]
  have hN : 0 ≤ log (Ideal.absNorm w.asIdeal : ℝ) := log_natCast_nonneg _
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hN
  refine le_trans ?_ (le_max_left _ _)
  exact_mod_cast hordImpl

private lemma logLePow_91 (h l : ℝ) (hl : (10 : ℝ) ^ 45 ≤ l) (hh : 0 ≤ h) :
    (10 ^ 11 * l + 2 * Real.log (99999 + 1) + 99999 * (h + (h + 100 * l))) / 10 ^ 9 ≤
      h / 5000 + l ^ 3 := by
  have differentiableOnEqExp : Real.log (99999 + 1) ≤ 99999 + 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hLeTransIdentity_93 : (102 : ℝ) ≤ l := le_trans (by norm_num) hl
  have hll : 102 * l ≤ l * l := by nlinarith
  have realInProof_36 : l * l ≤ l ^ 3 := by nlinarith
  have e1 : 10 ^ 11 * l + 2 * Real.log (99999 + 1) + 99999 * (h + (h + 100 * l)) ≤
      199998 * h + 100009999900 * l + 200000 := by
    norm_num at differentiableOnEqExp ⊢
    linarith
  have e2 : (h / 5000 + l ^ 3) * 10 ^ 9 = 200000 * h + 1000000000 * l ^ 3 := by ring
  rw [div_le_iff₀ (by norm_num), e2]
  linarith

private lemma logLePow_94 (h l : ℝ) (hl : (10 : ℝ) ^ 45 ≤ l) (hh : 0 ≤ h) :
    (10 ^ 33 * l + 2 * Real.log (2 * 10 ^ 8 + 1) + 2 * 10 ^ 8 * (h + (h + 100 * l))) /
      (3 * 10 ^ 15) ≤ h / 5000 + l ^ 3 := by
  have differentiableOnEqExp : Real.log (2 * 10 ^ 8 + 1) ≤ 2 * 10 ^ 8 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * 10 ^ 8 + 1 by norm_num)
    linarith
  have hAlgebraMapNeZero : 0 ≤ l := le_trans (by positivity) hl
  have hl2Impl : (10 : ℝ) ^ 90 ≤ l ^ 2 := by
    calc (10 : ℝ) ^ 90 = ((10 : ℝ) ^ 45) ^ 2 := by norm_num
      _ ≤ l ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
  have realInProof_36 : (10 : ℝ) ^ 90 * l ≤ l ^ 3 := by
    have e : l ^ 3 = l ^ 2 * l := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hl2Impl hAlgebraMapNeZero
  rw [div_le_iff₀ (by positivity)]
  have e1 : (h / 5000 + l ^ 3) * (3 * 10 ^ 15) = 6 * 10 ^ 11 * h + 3 * 10 ^ 15 * l ^ 3 := by ring
  have e2 : (2 * 10 ^ 8 : ℝ) * (h + (h + 100 * l)) = 4 * 10 ^ 8 * h + 2 * 10 ^ 10 * l := by ring
  rw [e1, e2]
  have hPowEqPowLePowRight_2 : (1 : ℝ) ≤ l := le_trans (by norm_num) hl
  linarith

private lemma logLePow_109 (l : ℝ) (hl : (10 : ℝ) ^ 45 ≤ l) :
    (2 * (2 * 10 ^ 8) : ℝ) * (Real.log (4 * (2 * 10 ^ 8 + 1) ^ 2) + 10 ^ 33 * l) ≤ l ^ 3 := by
  have hAlgebraMapNeZero : 0 ≤ l := le_trans (by positivity) hl
  have differentiableOnEqExp : Real.log (4 * (2 * 10 ^ 8 + 1) ^ 2) ≤ 10 ^ 33 * l := by
    have h1 := Real.log_le_sub_one_of_pos (x := 4 * (2 * 10 ^ 8 + 1) ^ 2) (by norm_num)
    have h2 : (4 * (2 * 10 ^ 8 + 1) ^ 2 - 1 : ℝ) ≤ 10 ^ 33 * 10 ^ 45 := by norm_num
    have h3 : (10 : ℝ) ^ 33 * 10 ^ 45 ≤ 10 ^ 33 * l := by gcongr
    linarith
  have hll : (10 : ℝ) ^ 90 ≤ l * l := by
    have := mul_le_mul hl hl (by positivity) hAlgebraMapNeZero
    have e : (10 : ℝ) ^ 45 * 10 ^ 45 = 10 ^ 90 := by norm_num
    linarith
  calc (2 * (2 * 10 ^ 8) : ℝ) * (Real.log (4 * (2 * 10 ^ 8 + 1) ^ 2) + 10 ^ 33 * l)
      ≤ (2 * (2 * 10 ^ 8) : ℝ) * (10 ^ 33 * l + 10 ^ 33 * l) := by gcongr
    _ ≤ 10 ^ 90 * l := by nlinarith
    _ ≤ (l * l) * l := by gcongr
    _ = l ^ 3 := by ring

private lemma valuationEqOne_193 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L (6 : L) = 1 := by
  have h6Impl : w.valuation L (6 : L) ≤ 1 := by
    have := w.valuation_le_one (K := L) (6 : 𝓞 L)
    exact_mod_cast this
  have hp : w.valuation L (p : L) ≤ 1 := by
    have := w.valuation_le_one (K := L) (p : 𝓞 L)
    exact_mod_cast this
  rw [map_mul] at h
  refine le_antisymm h6Impl ?_
  by_contra hlt
  rw [not_le] at hlt
  have := mul_lt_one_of_lt_of_le hlt hp
  rw [h] at this
  exact lt_irrefl _ this

@[expose] public section

theorem hNoetherianHadmissible : CorollariesCondition_442 := by
  intro diteEqLeftOfEqTrue hAC hNoetherian phiInProof_4 symplecticGroupInProof_21 hadmissible hMLeP hRestriction naturalInProof_51 hVolumeBound hCB hValueNonneg_31 extInProof_4 nhdsInProof hclosedInProof_4 hMonoIdentity_2 F L _ _ _ _ _ W p T S ξ
    hΔ hp hpc hξ hT hS
  by_cases finsuppSingle_53 : ht (jInv W) ≤ log p ^ 3
  · exact Or.inl finsuppSingle_53
  right
  have hl := powLeLog_11 hpc
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hPBound : 5 ≤ p := by
    by_contra hlt
    have h4 : (p : ℝ) ≤ 4 := by exact_mod_cast (by omega : p ≤ 4)
    have h1 : log (p : ℝ) ≤ log 4 := Real.log_le_log (by linarith) h4
    have h2 : log (4 : ℝ) ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h3 : (4 : ℝ) < 10 ^ 45 := by norm_num
    linarith
  obtain ⟨B, hB0, hAevalEqMulLeMulRight_2, hBc, hOneBound_30⟩ := naturalInProof_51 hAC hMLeP hRestriction p hp hpc
  obtain ⟨A, gam_3, hasCompactSupportInProof_5, hAv, hAB⟩ := extInProof_4 hAC hNoetherian phiInProof_4 hMLeP hRestriction hCB hValueNonneg_31 p B hp hpc hB0 hAevalEqMulLeMulRight_2
  clear hpc
  have hlpImpl : 0 ≤ log (p : ℝ) := by linarith [show (0 : ℝ) < 10 ^ 45 by positivity]
  have hpos : 0 ≤ ht (jInv W) := by
    have : 0 ≤ log (p : ℝ) ^ 3 := by positivity
    linarith [not_le.mp finsuppSingle_53]
  have hjj : jInv (W.baseChange L) = algebraMap F L (jInv W) := jInvEqAlgebraMap W
  have hBaseChangeEqAlgebraMap : (W.baseChange L).Δ ≠ 0 := by
    change (W.map (algebraMap F L)).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hΔ
  have hAlgebraMapEqJInv : ht (algebraMap F L (jInv W)) = ht (jInv W) := algebraMapIdentity_451 F L (jInv W)
  have hIcoXRepEqBy : ht (icoXRep (W.baseChange L) p T) ≤ ht (jInv W) + 100 * log p := by
    have := diteEqLeftOfEqTrue L (W.baseChange L) p T hBaseChangeEqAlgebraMap hp hPBound hT
    rwa [hjj, hAlgebraMapEqJInv] at this
  have hS' : ∀ w ∈ S, ∃ (j₀ : ℤ) (u : L) (φ : L⟦X⟧), CorollariesCondition_14 p j₀ u ∧
      PowerSeriesCoeffCondition (j₀ : L) u φ ∧ w.valuation L (6 : L) = 1 ∧
      w.valuation L (algebraMap F L (jInv W) - j₀) < 1 ∧
      (∀ μ, w.valuation L (coeff μ φ) ≤ 1) ∧
      ∀ μ, w.valuation L (icoXRep (W.baseChange L) p T - j₀ -
        (trunc μ φ).eval (algebraMap F L (jInv W) - j₀)) ≤
          w.valuation L (algebraMap F L (jInv W) - j₀) ^ μ := by
    intro w hw
    obtain ⟨j₀, u, φ, hm, ha, hc, hμ⟩ := symplecticGroupInProof_21 F L W p T w ξ hΔ hp hPBound hT hξ (hS w hw)
    rw [hjj] at hc hμ
    exact ⟨j₀, u, φ, hm, ha, valuationEqOne_193 w p (hS w hw).1, hc, fun μ => (hμ μ).1,
      fun μ => (hμ μ).2⟩
  have hsum : (∑ w ∈ S, (vAdd w (algebraMap F L (jInv W * (jInv W - 1728))) : ℝ) *
      log (Ideal.absNorm w.asIdeal)) = ∑ w ∈ S, (vAdd w (algebraMap F L (jInv W) *
        (algebraMap F L (jInv W) - 1728)) : ℝ) * log (Ideal.absNorm w.asIdeal) := by
    simp only [map_mul, map_sub, map_ofNat]
  rw [hsum]
  have hdegImpl : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hcaseImpl : ∀ (P : MvPolynomial (Fin 2) ℚ) (M D : ℕ) (H : ℝ), 0 < M → 1 ≤ H →
      (∀ i, P.degreeOf i ≤ D) → CoeffCondition_13 H P → CharZeroMvPolynomialCondition_41 p M P →
      MvPolynomial.aeval ![algebraMap F L (jInv W), icoXRep (W.baseChange L) p T] P ≠ 0 →
      (∑ w ∈ S, (vAdd w (algebraMap F L (jInv W) * (algebraMap F L (jInv W) - 1728)) : ℝ) *
        log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
          (Real.log H + 2 * Real.log (D + 1) +
            D * (ht (jInv W) + (ht (jInv W) + 100 * log p))) / M := by
    intro P M D H hM hH hNatDegreeLeN hPc hPv hNeInProof
    have k1Impl := vAddLeLogHeight hadmissible hVolumeBound p M H P _ _ S hS' hPc hPv hNeInProof
    have k2Impl := hMonoIdentity_2 L P D H (algebraMap F L (jInv W)) (icoXRep (W.baseChange L) p T) hH hNatDegreeLeN hPc
    rw [hAlgebraMapEqJInv] at k2Impl
    have k3 : logHeight₁ (MvPolynomial.aeval
        ![algebraMap F L (jInv W), icoXRep (W.baseChange L) p T] P) =
        finrank ℚ L * ht (MvPolynomial.aeval
          ![algebraMap F L (jInv W), icoXRep (W.baseChange L) p T] P) := by
      unfold ht
      field_simp
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hD0 : (0 : ℝ) ≤ D := by positivity
    have k4 : ht (MvPolynomial.aeval
        ![algebraMap F L (jInv W), icoXRep (W.baseChange L) p T] P) ≤
        Real.log H + 2 * Real.log (D + 1) + D * (ht (jInv W) + (ht (jInv W) + 100 * log p)) :=
      k2Impl.trans (by nlinarith [hIcoXRepEqBy])
    rw [div_le_div_iff₀ hdegImpl hMr]
    nlinarith [mul_le_mul_of_nonneg_left k4 hdegImpl.le]
  have hBd : ∀ i, B.degreeOf i ≤ 99999 := fun i => by have := hAevalEqMulLeMulRight_2 i; omega
  have expInProof_149 : (1 : ℝ) ≤ (p : ℝ) ^ 10 ^ 11 := one_le_pow₀ hp1
  have hH2 : (1 : ℝ) ≤ (p : ℝ) ^ 10 ^ 33 := one_le_pow₀ hp1
  by_cases hunitInProof_5 : MvPolynomial.aeval ![algebraMap F L (jInv W), icoXRep (W.baseChange L) p T] B = 0
  · by_cases mvPolynomialCastRingHom_6 : MvPolynomial.aeval
        ![algebraMap F L (jInv W), icoXRep (W.baseChange L) p T] A = 0
    · exfalso
      have hDetIdentityBound : CoeffCondition_13 ((p : ℝ) ^ 10 ^ 33) B := fun m => by
        obtain ⟨z, hz, hzb⟩ := hBc m
        exact ⟨z, hz, hzb.trans (pow_le_pow_right₀ hp1 (by norm_num))⟩
      obtain ⟨f, rEqZero, hfsImpl, hfz⟩ := hclosedInProof_4 A B (2 * 10 ^ 8) ((p : ℝ) ^ 10 ^ 33) hH2 hAB gam_3
        (fun i => (hBd i).trans (by norm_num)) hasCompactSupportInProof_5 hDetIdentityBound
      have hFEqMvPolynomial := hfz L _ _ mvPolynomialCastRingHom_6 hunitInProof_5
      have hFMemIntermediateField : Polynomial.aeval (jInv W) f = 0 := by
        apply (algebraMap F L).injective
        rw [← Polynomial.aeval_algebraMap_apply, map_zero]
        exact hFEqMvPolynomial
      have oneLeExpExp := nhdsInProof F f (jInv W) rEqZero hFMemIntermediateField
      obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr rEqZero
      have hSqrtPosIdentity : 0 < ∑ i ∈ f.support, |(f.coeff i : ℝ)| := by
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun k _ => abs_nonneg _) hi)
        exact abs_pos.mpr (by exact_mod_cast Polynomial.mem_support_iff.mp hi)
      have differentiableOnEqExp := Real.log_le_log hSqrtPosIdentity hfsImpl
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at differentiableOnEqExp
      push_cast at differentiableOnEqExp
      have := logLePow_109 (log p) hl
      norm_num at this differentiableOnEqExp
      linarith [not_le.mp finsuppSingle_53]
    · refine (hcaseImpl A (3 * 10 ^ 15) (2 * 10 ^ 8) _ (by norm_num) hH2 gam_3 hasCompactSupportInProof_5 hAv mvPolynomialCastRingHom_6).trans ?_
      rw [Real.log_pow]
      push_cast
      have := logLePow_94 (ht (jInv W)) (log p) hl hpos
      linarith
  · refine (hcaseImpl B (10 ^ 9) 99999 _ (by norm_num) expInProof_149 hBd hBc hOneBound_30 hunitInProof_5).trans ?_
    rw [Real.log_pow]
    push_cast
    have := logLePow_91 (ht (jInv W)) (log p) hl hpos
    linarith

end

end Corollaries
