module
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsNeZeroLog3
public import P.RationalPointApproximation.FamilyOperations.PowLeLog

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.MeasureTheoryBigOperatorsTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter
open ArtinLSeries.MulInvLeIffSubLeIffLeAddTheory

private theorem cardMatrix_9 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {Θ : ℝ} {κ m : ℕ} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.AtTopMeasureCondition sc (Q i) a) (B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q)
    (hB : IsUniformLocal B) (hΘ : 100 ≤ Θ) (hMulNonneg_2 : Θ ^ 40 ≤ sc.T) (hMBound_6 : (m : ℝ) ≤ Θ)
    (hN1 : (1 : ℝ) ≤ ((Fintype.card (matrixInProof_2 κ m) + 1 : ℕ) : ℝ))
    (hPowBound_4 : ((Fintype.card (matrixInProof_2 κ m) + 1 : ℕ) : ℝ) ≤ 3 * Θ ^ 2) (he : sc.e ≤ (sc.T ^ 2)⁻¹)
    (hΛ : sc.G ^ 14 ≤ sc.ω.Λ) :
    w.IsHomogeneousSubalgebraCondition ((FamImpl.smul ((5 * m : ℕ) : ℝ≥0)
        (FamImpl.productSubmodules fun α : matrixInProof_2 κ m => (J α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) := by
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have hG1Impl : (1 : ℝ) ≤ sc.G := by linarith
  have hPowIdentity_377 : Θ ≤ sc.G := by
    have : Θ ≤ Θ ^ 40 := le_self_pow₀ hOneStrictBound_2 (by norm_num)
    linarith
  have he₀ : 0 < (sc.T ^ 2)⁻¹ := by positivity
  have hOneLePow : ∀ α, IsUniformLocal (fun o => B o α) := ZeroFreeHalfPlane.volumeIco (X := fun α o => B o α) hB
  obtain ⟨hRev_6, hS1, expInProof_149, realInProof_47, he1, hl1Impl⟩ := powLeLog (K := ((1 : ℝ≥0) : ℝ)) hΘ hMulNonneg_2 hIndepGt hN1 hPowBound_4
    (by simp) (by simpa using hOneStrictBound_2)
  have hP := spanGtCard (fun α : matrixInProof_2 κ m => (J α.2).Y fun o => B o α) (fun _ => 1) 1 le_rfl
    (fun _ => le_rfl) sc.ω hG1Impl he₀ hRev_6 (fun α => (J α.2).mean _ (hOneLePow α))
    (fun α => PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w ((J α.2).approx _ (hOneLePow α)) le_rfl le_rfl he) (realInProof_47.trans hΛ)
  simp only [one_smul] at hP
  have ncardInProof_6 := isRatSmul hP ((5 * m : ℕ) : ℝ≥0)
  have h5 : (((5 * m : ℕ) : ℝ≥0) : ℝ) ≤ 5 * Θ := by push_cast; linarith
  have hLamEqZeroLe : (0 : ℝ) ≤ (((5 * m : ℕ) : ℝ≥0) : ℝ) := by positivity
  have inlInProof_58 : ∀ j k : ℕ, j ≤ k → sc.G ^ j ≤ sc.G ^ k := fun j k h => pow_le_pow_right₀ hG1Impl h
  have hS0 : 0 ≤ 2 * (((Fintype.card (matrixInProof_2 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)) := by positivity
  refine PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w ncardInProof_6 ?_ ?_ ?_
  · calc (((5 * m : ℕ) : ℝ≥0) : ℝ) * (2 * (((Fintype.card (matrixInProof_2 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)))
        ≤ (5 * Θ) * (2 * (sc.G ^ 2 / 100)) := by gcongr
      _ ≤ sc.G * sc.G ^ 2 := by nlinarith
      _ = sc.G ^ 3 := by ring
      _ ≤ sc.G ^ 10 := inlInProof_58 3 10 (by norm_num)
  · have hH0 : 0 ≤ ((Fintype.card (matrixInProof_2 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G) +
        2000 * ((Fintype.card (matrixInProof_2 κ m) + 1 : ℕ) : ℝ) *
        (((Fintype.card (matrixInProof_2 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)) *
        Real.log (2 * (((Fintype.card (matrixInProof_2 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)) /
          (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹)) := by
      positivity
    calc _ ≤ (5 * Θ) * sc.G ^ 8 := mul_le_mul h5 expInProof_149 hH0 (by positivity)
      _ ≤ sc.G ^ 2 * sc.G ^ 8 := by
          gcongr
          nlinarith
      _ = sc.G ^ 10 := by ring
  · calc (((5 * m : ℕ) : ℝ≥0) : ℝ) * (20 * ((Fintype.card (matrixInProof_2 κ m) + 1 : ℕ) : ℝ) *
          (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹))
        ≤ (5 * Θ) * (20 * ((Fintype.card (matrixInProof_2 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹)) := by
          gcongr
      _ = 100 * Θ * ((Fintype.card (matrixInProof_2 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹) := by ring
      _ ≤ 1 / sc.T := he1
      _ ≤ 100 / sc.T := by gcongr; norm_num

private theorem d1LeFinrank {subringMvPolynomial_2 : ℝ} {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {Θ : ℝ} {κ m : ℕ} {ϖ : ℝ≥0} {R : ℕ}
    {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.AtTopMeasureCondition sc (Q i) a)
    (B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q) (hB : IsUniformLocal B)
    (hCf : ∀ (mvPolynomialInProof_7 : Fin 3 → w.A.M.F) (R₀ : ℕ) (hz : ∀ v, BinaryForms.IsIntegerStepWithin (mvPolynomialInProof_7 v) R₀), (∀ v, w.A.IsFiniteStepGenerated (mvPolynomialInProof_7 v)) →
      1 ≤ R₀ →
      w.d.D ((FamilyOperations.dataInProof injectiveInProof_2 mvPolynomialInProof_7 R₀ hz).saturatedFiltration.fiber ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) ≤
        ∑ v, w.d.D (mvPolynomialInProof_7 v) + subringMvPolynomial_2 * (R₀ : ℝ) ^ 2)
    (hValueNonneg_105 : 0 ≤ subringMvPolynomial_2) (hLe_155 : subringMvPolynomial_2 ≤ sc.G) (hΘ : 100 ≤ Θ) (hMulNonneg_2 : Θ ^ 40 ≤ sc.T) (hm : 1 ≤ m)
    (hMBound_6 : (m : ℝ) ≤ Θ) (hN1 : (1 : ℝ) ≤ ((Fintype.card (matrixInProof_2 κ m) + 1 : ℕ) : ℝ))
    (hPowBound_4 : ((Fintype.card (matrixInProof_2 κ m) + 1 : ℕ) : ℝ) ≤ 3 * Θ ^ 2) (he : sc.e ≤ (sc.T ^ 2)⁻¹)
    (hΛ : sc.G ^ 14 ≤ sc.ω.Λ) (hLe_57 : sc.T ≤ ϖ) (realInProof_107 : (ϖ : ℝ) * sc.G ^ 2 ≤ R) (realInProof_110 : (R : ℝ) ≤ sc.G ^ 4) :
    w.IsHomogeneousSubalgebraCondition ((famInProof_3 ϖ R fun v => famInProof_7 (κ := κ) J v).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) := by
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have hG1Impl : (1 : ℝ) ≤ sc.G := by linarith
  have hG0Impl : 0 < sc.G := by linarith
  have hG2Impl : 100 ≤ sc.G ^ 2 := by nlinarith
  have he₀ : 0 < (sc.T ^ 2)⁻¹ := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨hRev_5, hS2, hH2, finrankInProof_24, he2Impl, hl2Impl⟩ := powLeLog (K := ((m : ℝ≥0) : ℝ)) hΘ hMulNonneg_2 hIndepGt hN1 hPowBound_4
    (by simpa using hm1) (by simpa using hMBound_6)
  have hK : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast hm
  have hfin := rationalPointGtFam (σ := matrixInProof_2 κ m) (q := fun α => Q α.2) (fun α => J α.2)
    (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) (m : ℝ≥0) hK (fun α => tsub_le_self) he₀ he hRev_5 (finrankInProof_24.trans hΛ)
  have hinf := rationalPointGtFam (σ := matrixInProof_2 κ m) (q := fun α => Q (Fin.rev α.2)) (fun α => J (Fin.rev α.2))
    (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) (m : ℝ≥0) hK (fun α => tsub_le_self) he₀ he hRev_5 (finrankInProof_24.trans hΛ)
  set N₁ : ℝ := ((Fintype.card (matrixInProof_2 κ m) + 1 : ℕ) : ℝ) with hN₁
  set K₁ : ℝ := ((m : ℝ≥0) : ℝ) with hK₁
  set subsemiringMvPolynomial : ℝ := 2 * (N₁ * (K₁ * sc.G + 2)) with arithmeticCondition_166
  set polynomialInProof_4 : ℝ := N₁ * (K₁ * sc.G) + 2000 * N₁ * (N₁ * (K₁ * sc.G + 2)) *
    Real.log (2 * (N₁ * (K₁ * sc.G + 2)) / (K₁ * (sc.T ^ 2)⁻¹)) with hAdjoinMembership
  set op : ℝ := 20 * N₁ * (K₁ * (sc.T ^ 2)⁻¹) with hopImpl
  have submoduleZMod_124 : ∀ v : SpecAlgebraicClosureCarrier, FamilyOperations.RationalPointInProof (famInProof_7 (κ := κ) J v) subsemiringMvPolynomial polynomialInProof_4 op := by
    intro v
    cases v with
    | none => exact FamilyOperations.rationalPointComapSubmodule (cardOfBijectiveCardCongrGt bijectiveMatrixZMod) hinf
    | some b => exact FamilyOperations.rationalPointComapSubmodule (cardOfBijectiveCardCongrGt (bijectiveInProof b)) hfin
  have hK0 : 0 ≤ K₁ := by positivity
  have hRev_2 : 0 ≤ subsemiringMvPolynomial := by positivity
  have hPolynomialNonneg : 0 ≤ polynomialInProof_4 := by positivity
  have hRev_3 : 0 ≤ op := by positivity
  have hz : ∀ i : Fin 3, FamilyOperations.RationalPointInProof (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (famInProof_7 (κ := κ) J (artinLSeriesFilter_2 i)))
      (4 * subsemiringMvPolynomial) (4 * polynomialInProof_4) (4 * op) := by
    intro i X hX
    have h := isRatSmul (submoduleZMod_124 (artinLSeriesFilter_2 i) X hX) (padicIntDistinct (artinLSeriesFilter_2 i))
    have algebraMapInProof_149 : ((padicIntDistinct (artinLSeriesFilter_2 i) : ℝ≥0) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [padicIntDistinct, artinLSeriesFilter_2] <;> norm_num
    exact PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w h (by gcongr) (by gcongr) (by gcongr)
  have hToNNRealIdentity_8 : (1 : ℝ) ≤ ϖ := by linarith
  have hOneStrictBound_5 : (1 : ℝ≥0) ≤ ϖ := by exact_mod_cast hToNNRealIdentity_8
  have hValueNeZero_16 : (0 : ℝ) < ϖ := by linarith
  have hop1Impl : 4 * op ≤ 1 / sc.T := by
    have hx : 0 ≤ N₁ * (K₁ * (sc.T ^ 2)⁻¹) := by positivity
    have e1 : 4 * op = 80 * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) := by rw [hopImpl]; ring
    have e2 : 100 * Θ * N₁ * (K₁ * (sc.T ^ 2)⁻¹) = (100 * Θ) * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) := by ring
    have h3 : 80 * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) ≤ (100 * Θ) * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) :=
      mul_le_mul_of_nonneg_right (by linarith) hx
    linarith
  have coefficientNormInProof : 1 / sc.T ≤ 1 := by rw [div_le_one hT0Impl]; linarith
  have hAddEqBy_221 : (ϖ : ℝ) * (4 * subsemiringMvPolynomial + 4 * op) + 4 ≤ R := by
    have h1 : 4 * subsemiringMvPolynomial + 4 * op + 4 ≤ sc.G ^ 2 := by
      have : 4 * subsemiringMvPolynomial = 8 * (N₁ * (K₁ * sc.G + 2)) := by rw [arithmeticCondition_166]; ring
      linarith
    have h2 : (ϖ : ℝ) * (4 * subsemiringMvPolynomial + 4 * op + 4) ≤ ϖ * sc.G ^ 2 := mul_le_mul_of_nonneg_left h1 hValueNeZero_16.le
    have e : (ϖ : ℝ) * (4 * subsemiringMvPolynomial + 4 * op + 4) = ϖ * (4 * subsemiringMvPolynomial + 4 * op) + 4 * ϖ := by ring
    linarith
  obtain ⟨mvPolynomialInProof_7, hzI, hzintInProof, hDt, -, hPolynomialMembership⟩ := FamilyOperations.supportMonomialLeDist_3 (k := 3) (by norm_num) injectiveInProof_2 hOneStrictBound_5
    (R₀ := R) (z := fun i => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (famInProof_7 (κ := κ) J (artinLSeriesFilter_2 i))) hz hAddEqBy_221 B hB
  have hptImpl : FamilyOperations.GcdCondition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have hA := hPolynomialMembership (1, 0) hptImpl B hB
  have hA3 := isRatSmul hA 3
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ R := le_trans (one_le_mul_of_one_le_of_one_le hToNNRealIdentity_8 (by linarith)) realInProof_107
    exact_mod_cast this
  have hSLeUniv := hCf mvPolynomialInProof_7 R hzI hzintInProof hR1
  have lamInProof_81 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  refine PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w hA3 ?_ ?_ ?_
  · have h1 : (R : ℝ) / ϖ ≤ R := div_le_self (by positivity) hToNNRealIdentity_8
    have h2 : (5 : ℝ) / ϖ ≤ 5 := div_le_self (by norm_num) hToNNRealIdentity_8
    have h4 : 100 * sc.G ^ 4 ≤ sc.G * sc.G ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h5 : sc.G ^ 5 ≤ sc.G ^ 10 := pow_le_pow_right₀ hG1Impl (by norm_num)
    have e5 : sc.G ^ 5 = sc.G * sc.G ^ 4 := by ring
    have h6Impl : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ hG1Impl
    rw [lamInProof_81]
    linarith
  · have hsum : ∑ v, w.d.D (mvPolynomialInProof_7 v) ≤ 3 * (ϖ * (4 * polynomialInProof_4)) := by
      rw [Fin.sum_univ_three]
      linarith [hDt 0, hDt 1, hDt 2]
    have hR0Impl : (0 : ℝ) ≤ R := by positivity
    have hR2Impl : subringMvPolynomial_2 * (R : ℝ) ^ 2 ≤ sc.G ^ 9 := by
      have hCardLeR : (R : ℝ) ^ 2 ≤ sc.G ^ 8 := by
        calc (R : ℝ) ^ 2 ≤ (sc.G ^ 4) ^ 2 := pow_le_pow_left₀ hR0Impl realInProof_110 2
          _ = sc.G ^ 8 := by ring
      calc subringMvPolynomial_2 * (R : ℝ) ^ 2 ≤ sc.G * sc.G ^ 8 := mul_le_mul hLe_155 hCardLeR (by positivity) hG0Impl.le
        _ = sc.G ^ 9 := by ring
    have e : ((3 : ℝ≥0) : ℝ) * (w.d.D ((FamilyOperations.dataInProof injectiveInProof_2 mvPolynomialInProof_7 R hzI).saturatedFiltration.fiber
        ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) / (((3 : ℕ) : ℝ) * ϖ)) =
        w.d.D ((FamilyOperations.dataInProof injectiveInProof_2 mvPolynomialInProof_7 R hzI).saturatedFiltration.fiber
        ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) / ϖ := by
      rw [lamInProof_81]
      push_cast
      field_simp
    rw [e, div_le_iff₀ hValueNeZero_16]
    have a1 : (ϖ : ℝ) * (4 * polynomialInProof_4) ≤ ϖ * (4 * sc.G ^ 8) := mul_le_mul_of_nonneg_left (by linarith) hValueNeZero_16.le
    have a2 : sc.G ^ 9 ≤ ϖ * sc.G ^ 9 := le_mul_of_one_le_left (by positivity) hToNNRealIdentity_8
    have a3 : 12 * sc.G ^ 8 + sc.G ^ 9 ≤ sc.G ^ 10 := by
      have b1Impl : 100 * sc.G ^ 8 ≤ sc.G * sc.G ^ 8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have b2Impl : 100 * sc.G ^ 9 ≤ sc.G * sc.G ^ 9 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have intermediateFieldIndepConditionMap : sc.G ^ 9 = sc.G * sc.G ^ 8 := by ring
      have subNeZero : sc.G ^ 10 = sc.G * sc.G ^ 9 := by ring
      have b3Impl : 0 ≤ sc.G ^ 8 := by positivity
      linarith
    have a4Impl : (ϖ : ℝ) * (12 * sc.G ^ 8 + sc.G ^ 9) ≤ ϖ * sc.G ^ 10 := mul_le_mul_of_nonneg_left a3 hValueNeZero_16.le
    have e2 : 3 * ((ϖ : ℝ) * (4 * sc.G ^ 8)) + ϖ * sc.G ^ 9 = ϖ * (12 * sc.G ^ 8 + sc.G ^ 9) := by ring
    have e3Impl : sc.G ^ 10 * (ϖ : ℝ) = ϖ * sc.G ^ 10 := by ring
    linarith
  · have h1 : (10 : ℝ) / ϖ ≤ 10 / sc.T := div_le_div_of_nonneg_left (by norm_num) hT0Impl hLe_57
    have h2 : 3 * (1 / sc.T + 10 / sc.T) = 33 / sc.T := by ring
    have h3 : 33 / sc.T ≤ 100 / sc.T := div_le_div_of_nonneg_right (by norm_num) hT0Impl.le
    rw [lamInProof_81]
    linarith

theorem existsNeZeroLog_3 : ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], UnivFilterCondition_2 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.AtTopMeasureCondition sc (Q i) a) (B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q), IsUniformLocal B →
      w.IsHomogeneousSubalgebraCondition ((famInProof_3 ϖ R fun v => famInProof_7 (κ := κ) J v).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) ∧
      w.IsHomogeneousSubalgebraCondition ((FamImpl.smul ((5 * m : ℕ) : ℝ≥0)
        (FamImpl.productSubmodules fun α : matrixInProof_2 κ m => (J α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) := by
  obtain ⟨subringMvPolynomial_2, hValueNonneg_105, hCf⟩ := oneLeData
  refine ⟨40 + ⌈subringMvPolynomial_2⌉₊, ?_⟩
  intro w sc g hMaxEqBy_2 Θ hΘ hPowBound_3 κ m hm hMBound_6 hLe_51 ϖ R hLe_57 hScEqBy_2 realInProof_107 realInProof_110 Q _ hQ hLogEqMulLeMulOfNonnegLeft a J B hB
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hMulNonneg_2 : Θ ^ 40 ≤ sc.T := (pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hPowBound_3
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have hG1Impl : (1 : ℝ) ≤ sc.G := by linarith
  have hG0Impl : 0 < sc.G := by linarith
  have hPowIdentity_377 : Θ ≤ sc.G := by
    have : Θ ≤ Θ ^ 40 := le_self_pow₀ hOneStrictBound_2 (by norm_num)
    linarith
  have hLe_155 : subringMvPolynomial_2 ≤ sc.G := by
    have h1 : subringMvPolynomial_2 ≤ ((40 + ⌈subringMvPolynomial_2⌉₊ : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil subringMvPolynomial_2]
    have h2 : ((40 + ⌈subringMvPolynomial_2⌉₊ : ℕ) : ℝ) ≤ (100 : ℝ) ^ (40 + ⌈subringMvPolynomial_2⌉₊) := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 100) : 40 + ⌈subringMvPolynomial_2⌉₊ < 100 ^ (40 + ⌈subringMvPolynomial_2⌉₊)).le
    have h3 : (100 : ℝ) ^ (40 + ⌈subringMvPolynomial_2⌉₊) ≤ Θ ^ (40 + ⌈subringMvPolynomial_2⌉₊) := pow_le_pow_left₀ (by norm_num) hΘ _
    linarith
  have he : sc.e ≤ (sc.T ^ 2)⁻¹ := by
    have h1 := hMaxEqBy_2.logBound.1.1
    have h2 : sc.T ^ 2 ≤ sc.T ^ (40 + ⌈subringMvPolynomial_2⌉₊) := pow_le_pow_right₀ (by linarith) (by omega)
    exact h1.trans (inv_anti₀ (by positivity) h2)
  have he₀ : 0 < (sc.T ^ 2)⁻¹ := by positivity
  have hΛ : sc.G ^ 14 ≤ sc.ω.Λ := (pow_le_pow_right₀ hG1Impl (by omega)).trans hMaxEqBy_2.hPowBound
  have hcard : ((Fintype.card (matrixInProof_2 κ m) + 1 : ℕ) : ℝ) = κ * (m + 1) + 1 := by
    simp [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
  have hN1 : (1 : ℝ) ≤ ((Fintype.card (matrixInProof_2 κ m) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_left 1 _
  have hPowBound_4 : ((Fintype.card (matrixInProof_2 κ m) + 1 : ℕ) : ℝ) ≤ 3 * Θ ^ 2 := by
    rw [hcard]
    have hValueNonneg_22 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    nlinarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hOneLePow : ∀ α, IsUniformLocal (fun o => B o α) := ZeroFreeHalfPlane.volumeIco (X := fun α o => B o α) hB
  exact ⟨d1LeFinrank J B hB (hCf w) hValueNonneg_105 hLe_155 hΘ hMulNonneg_2 hm hMBound_6 hN1 hPowBound_4 he hΛ hLe_57 realInProof_107 realInProof_110,
    cardMatrix_9 J B hB hΘ hMulNonneg_2 hMBound_6 hN1 hPowBound_4 he hΛ⟩

end ArtinLSeries.Filter.MeasureTheoryBigOperatorsTheory_2
