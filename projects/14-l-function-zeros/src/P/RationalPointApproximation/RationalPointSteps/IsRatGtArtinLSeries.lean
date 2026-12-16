module

public import P.GaloisPrimeEstimates.GaloisConjugateShifts.ArtinLSeries
public import P.GaloisPrimeEstimates.ProfileRealization.OneDivLeOneDivOfLeSqrtLog
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.Derivation
public import P.GaloisReductionEstimates.UniformModularVariables.ToExtLeMatrix
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.ProfileRealization.IsRatLePrimes
public import P.GaloisPrimeEstimates.ProfileRealization.IsRatLeDist
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixIdentityPowLeftInjEq_2 {w : PairMemDomUpperData L} (g : mixedRenamingGroup) (y : w.W.M.F) : radius (g • y) = radius y := by
  have h := matrixIdentity_11 g y y
  rw [matrixEqPow, matrixEqPow] at h
  exact (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 h

theorem submoduleLePow_18 {c submoduleInProof_23 S X M : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ S) (hL0Impl : 0 ≤ submoduleInProof_23) (hL : submoduleInProof_23 ≤ 2 * S)
    (hX : X + 1 ≤ M) (hM : 0 ≤ M) : 10 * c * (X + 1) * submoduleInProof_23 ≤ 20 * S ^ 2 * M := by
  have h0 : 0 ≤ c * submoduleInProof_23 := mul_nonneg hc0 hL0Impl
  have h1 : c * submoduleInProof_23 ≤ S * (2 * S) := mul_le_mul hc hL hL0Impl (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hX h0, mul_le_mul_of_nonneg_right h1 hM]

theorem logNonneg_99 {S : ℝ} (hS1 : 1 ≤ S) :
    0 ≤ 20 * S * (1 + Real.log (S / S⁻¹ ^ 14)) ∧ 20 * S * (1 + Real.log (S / S⁻¹ ^ 14)) ≤ 320 * S ^ 2 := by
  have hS0 : 0 < S := by linarith
  have extInProof_4 : S / S⁻¹ ^ 14 = S ^ 15 := by
    rw [inv_pow, div_inv_eq_mul]; ring
  rw [extInProof_4, Real.log_pow]
  have h0 := Real.log_nonneg hS1
  have h1 := Real.log_le_sub_one_of_pos hS0
  push_cast
  constructor
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left h1 hS0.le]

set_option maxHeartbeats 800000 in
theorem isRatGtArtinLSeries {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {y : w.W.M.F}
    {R B : ℝ} (hy : w.IsRat y R B) (hR : R ≤ S ^ 7) (hB : B ≤ G) {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : PrimeAlgebraicNumbersPadicAlgClMul w ω y x e δ) (evalFinrankIdentity : FamElimInrDepNilData) (topInProof_63 : radius (evalFinrankIdentity.top w.W) ^ 2 ≤ S ^ 2) {ϱ : ℝ≥0}
    (hLamBound_3 : (ϱ : ℝ) ≤ S) :
    ∃ y' : w.W.M.F, w.IsRat y' (R + S ^ 4) (B + S ^ 30) ∧
      PrimeAlgebraicNumbersPadicAlgClMul w ω y' (fun P => ArtinLSeries.GaloisConjugateShifts.toExtLeMatrix (w.A.res P) evalFinrankIdentity ϱ (x P)) e (δ + S⁻¹ ^ 12) := by
  obtain ⟨⟨hS, hSLeSubmoduleCompletion, hLogLeS_2, hΛ⟩, hω, hAlgebraMapLeT⟩ := hreg
  have hLeTransIdentity_13 : (100 : ℝ) ≤ w.algebraMapInProof := w.algebraMapInProof_5.hundred
  have hCBound_6 : w.algebraMapInProof ≤ S := (le_self_pow₀ (by linarith) (by norm_num)).trans hAlgebraMapLeT
  have hPowEqBy_96 : (10 : ℝ) ^ 20 ≤ S := by
    have h1 : (100 : ℝ) ^ 10 ≤ w.algebraMapInProof ^ 10 := pow_le_pow_left₀ (by norm_num) hLeTransIdentity_13 10
    have h2 : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hAlgebraMapNonneg : 0 ≤ w.algebraMapInProof := by linarith
  have hValueNonneg_43 : (0 : ℝ) ≤ ϱ := ϱ.2
  have hG1Impl : 1 ≤ G := (one_le_pow₀ hS1).trans hSLeSubmoduleCompletion
  have frameInProof_2 : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
  have hPowEqOneLePow_71 : 1 ≤ S ^ 7 := one_le_pow₀ hS1
  have hPowEqBy_486 : 20000 * S ^ 9 ≤ G := by
    have h1 : S ^ 50 = S ^ 9 * S ^ 41 := by ring
    have h2 : 20000 ≤ S ^ 41 := (by linarith : (20000 : ℝ) ≤ S).trans (le_self_pow₀ hS1 (by norm_num))
    have h3 : 0 ≤ S ^ 9 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    linarith
  have hPowEqDivLeSelf : S ^ 7 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have hPowEqPowLePowRight_195 : S ^ 3 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have hLogEqBy_214 : Real.log (2 * G) ≤ 2 * S := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have hLogEqLogNonneg_141 : 0 ≤ Real.log (2 * G) := Real.log_nonneg (by linarith)
  have htop : radius (evalFinrankIdentity.top w.W) ≤ S := (pow_le_pow_iff_left₀ (valueNonneg _) hS0.le two_ne_zero).1 topInProof_63
  have logHeightInProof_10 : radius (entropyFiltration w.W (submoduleSize evalFinrankIdentity.I)) ≤ S := by
    rw [FamElimInrDepNilData.topEqSubmoduleSize (W := w.W) evalFinrankIdentity, matrixIdentityPowLeftInjEq_2] at htop
    exact htop
  have hRangeImageIdentity : radius (negCoordinateFiltration w.W evalFinrankIdentity.I) ≤ S := by
    rw [(matrixIdentity_21 (submoduleSize_3 (W := w.W) evalFinrankIdentity.I)).1]
    exact logHeightInProof_10
  have hu : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 ≤ S⁻¹ := by positivity
  have hu1 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
  have hPowIdentity_10 : S⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  have hPowIdentity_705 : 0 < S⁻¹ ^ 14 := by positivity
  have hPowEqPowLeOne_8 : S⁻¹ ^ 14 ≤ 1 := pow_le_one₀ hu0 hu1
  have hPowIdentity_520 : S * S⁻¹ ^ 14 = S⁻¹ ^ 13 := by
    calc S * S⁻¹ ^ 14 = S⁻¹ ^ 13 * (S * S⁻¹) := by ring
      _ = S⁻¹ ^ 13 := by rw [hu, mul_one]
  have hPowEqPowLeOne_7 : S⁻¹ ^ 13 ≤ 1 := pow_le_one₀ hu0 hu1
  have hPowEqBy_56 : 1 / (2 * G) ≤ S⁻¹ ^ 13 := by
    rw [inv_pow, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have : S ^ 13 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have hPowEqLeTrans_29 : 4 * S⁻¹ ^ 13 ≤ S⁻¹ ^ 12 := by
    have : S⁻¹ ^ 13 = S⁻¹ ^ 12 * S⁻¹ := pow_succ _ _
    rw [this]
    have := mul_le_mul_of_nonneg_left hPowIdentity_10 (pow_nonneg hu0 12)
    linarith
  obtain ⟨hRev_2, arithmeticCondition_166⟩ := logNonneg_99 hS1
  have hLogEqBy_190 : (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) ≤ 320 * S ^ 3 := by
    have := mul_le_mul hLamBound_3 arithmeticCondition_166 hRev_2 hS0.le
    have e : S * (320 * S ^ 2) = 320 * S ^ 3 := by ring
    linarith
  have hLogEqMulNonneg_27 : 0 ≤ (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) := mul_nonneg hValueNonneg_43 hRev_2
  have hBLtP : w.algebraMapInProof * (S + 1) ≤ 2 * S ^ 2 := by
    have := mul_le_mul hCBound_6 (by linarith : S + 1 ≤ 2 * S) (by linarith) hS0.le
    have e : S * (2 * S) = 2 * S ^ 2 := by ring
    linarith
  have hAlgebraMapEqBy_59 : (ϱ : ℝ) * (w.algebraMapInProof * (S + 1)) ≤ 2 * S ^ 3 := by
    have := mul_le_mul hLamBound_3 hBLtP (by positivity) hS0.le
    have e : S * (2 * S ^ 2) = 2 * S ^ 3 := by ring
    linarith
  have hLeSelfPowIdentity_16 : S ≤ G := (le_self_pow₀ hS1 (by norm_num)).trans hSLeSubmoduleCompletion
  have hPowEqOneLePow_81 : 1 ≤ S ^ 3 := one_le_pow₀ hS1
  have mvPolynomialInProof_11 : 1000 * S ^ 3 ≤ S ^ 4 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (1000 : ℝ) ≤ S) (by positivity : (0 : ℝ) ≤ S ^ 3)
    have e : S * S ^ 3 = S ^ 4 := by ring
    linarith
  obtain ⟨t0, hQuantitativeSetoidKer_2, -, hQuantitativeSetoidKer⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.isRatLePrimes_2 w (setoidKer (ExportDependsOnTheory.locSubmoduleSize evalFinrankIdentity.I)) hS1 hPowIdentity_705 hPowEqPowLeOne_8 logHeightInProof_10
  obtain ⟨n0, hQuantitative_3, -, hQuantitative_2⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.isRatLePrimes_3 w evalFinrankIdentity.I hS1 hPowIdentity_705 hPowEqPowLeOne_8 hRangeImageIdentity
  have ht := (PairMemDomUpperData.IsRat.g w hQuantitativeSetoidKer_2 evalFinrankIdentity.g).smul ϱ
  have hn := (PairMemDomUpperData.IsRat.g w hQuantitative_3 evalFinrankIdentity.g).smul ϱ
  have hAlgebraMapIdentity_282 : w.algebraMapInProof ≤ 2 * G := by linarith
  have finrankInProof_24 : (2 * G) ^ 10 ≤ ω.Λ := by
    have h1 : 2 * G ≤ G ^ 2 := by
      have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by linarith : (0 : ℝ) ≤ G)
      rw [pow_two]; exact this
    have h2 : (2 * G) ^ 10 ≤ (G ^ 2) ^ 10 := pow_le_pow_left₀ (by positivity) h1 10
    have h3 : (G ^ 2) ^ 10 ≤ G ^ 1000 := by rw [← pow_mul]; exact pow_le_pow_right₀ hG1Impl (by norm_num)
    linarith
  have hmarkedImpl : (100 : ℝ) ≤ 2 * G := by linarith
  obtain ⟨v1, hPowEqBy_239, -, hQuantitativeHmarked_2⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.isRatLeDist w ω hω (S := 2 * G) (δ := S⁻¹ ^ 13) hmarkedImpl hAlgebraMapIdentity_282 hPowEqBy_56 hPowEqPowLeOne_7
    (by linarith) (by linarith) (by linarith) (by linarith) finrankInProof_24 hy ht
  have hX1 : R + (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) + 1 ≤ 322 * S ^ 7 := by linarith
  have expInProof_149 := submoduleLePow_18 hAlgebraMapNonneg hCBound_6 hLogEqLogNonneg_141 hLogEqBy_214 hX1 (by positivity)
  have e1 : 20 * S ^ 2 * (322 * S ^ 7) = 6440 * S ^ 9 := by ring
  obtain ⟨v2, hQuantitativeHmarked, -, hQuantitativeHmarked_3⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.isRatLeDist w ω hω (S := 2 * G) (δ := S⁻¹ ^ 13) hmarkedImpl hAlgebraMapIdentity_282 hPowEqBy_56 hPowEqPowLeOne_7
    (by linarith) (by linarith) (by linarith) (by linarith) finrankInProof_24 hPowEqBy_239 hn
  have hX2 : R + (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) + S⁻¹ ^ 13 +
      (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) + 1 ≤ 643 * S ^ 7 := by linarith
  have hH2 := submoduleLePow_18 hAlgebraMapNonneg hCBound_6 hLogEqLogNonneg_141 hLogEqBy_214 hX2 (by positivity)
  have e2 : 20 * S ^ 2 * (643 * S ^ 7) = 12860 * S ^ 9 := by ring
  refine ⟨v2, hQuantitativeHmarked.mono ?_ ?_, ?_⟩
  · linarith
  · have hPowBound_74 : S ^ 30 = S ^ 9 * S ^ 21 := by ring
    have h21 : 20000 ≤ S ^ 21 := (by linarith     : (20000 : ℝ) ≤ S).trans (le_self_pow₀ hS1 (by norm_num))
    have := mul_le_mul_of_nonneg_left h21 (by     positivity : (0 : ℝ) ≤ S ^ 9)
    linarith
  · obtain ⟨g, hg0, hgeImpl, hm⟩ := h
    refine ⟨g, hg0, hgeImpl, ?_⟩
    have hallImpl := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω hm (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω hQuantitativeHmarked_2 hQuantitativeHmarked_3)
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hallImpl (by have := pow_nonneg hu0 13; linarith) fun P hP hQ => ?_
    obtain ⟨hAevalGtElim, ⟨hQ1Impl, -⟩, ⟨hQ2Impl, -⟩⟩ := hQ
    have hPs : P ∈ w.submoduleAddSubmonoid := hω (Finset.mem_coe.2 hP)
    have hrtImpl : w.polynomialIdentity P (ϱ • (evalFinrankIdentity.g • t0)) = ϱ • (evalFinrankIdentity.g • w.polynomialIdentity P t0) := by
      rw [w.polynomialIdentityEqResidue P ϱ, w.polynomialIdentityIdentity_6 hPs evalFinrankIdentity.g t0]
    have hrn : w.polynomialIdentity P (ϱ • (evalFinrankIdentity.g • n0)) = ϱ • (evalFinrankIdentity.g • w.polynomialIdentity P n0) := by
      rw [w.polynomialIdentityEqResidue P ϱ, w.polynomialIdentityIdentity_6 hPs evalFinrankIdentity.g n0]
    have dt : dist (w.polynomialIdentity P (ϱ • (evalFinrankIdentity.g • t0))) (ϱ • evalFinrankIdentity.top (w.A.res P)) ≤ S⁻¹ ^ 13 := by
      rw [hrtImpl, FamElimInrDepNilData.topEqSubmoduleSize (W := w.A.res P) evalFinrankIdentity, RadialMetricAction.distIdentity, _root_.dist_smul]
      have := mul_le_mul hLamBound_3 (show dist (w.polynomialIdentity P t0) (entropyFiltration (w.A.res P) (submoduleSize evalFinrankIdentity.I)) ≤ S⁻¹ ^ 14 from hQuantitativeSetoidKer P hPs)
        dist_nonneg hS0.le
      linarith
    have totalDegreeIffEval : dist (w.polynomialIdentity P (ϱ • (evalFinrankIdentity.g • n0))) (ϱ • evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P)) ≤ S⁻¹ ^ 13 := by
      rw [hrn, FamElimInrDepNilData.existsCharZeroIsAlgClosed, RadialMetricAction.distIdentity, _root_.dist_smul]
      have := mul_le_mul hLamBound_3 (hQuantitative_2 P hPs) dist_nonneg hS0.le
      linarith
    show dist (w.polynomialIdentity P v2) ((x P ⊞₂ ϱ • evalFinrankIdentity.top (w.A.res P)) ⊞₂ ϱ • evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P)) ≤ g P + (δ + S⁻¹ ^ 12)
    have e1 := dist_triangle (w.polynomialIdentity P v2) (w.polynomialIdentity P v1 ⊞₂ w.polynomialIdentity P (ϱ • (evalFinrankIdentity.g • n0)))
      ((x P ⊞₂ ϱ • evalFinrankIdentity.top (w.A.res P)) ⊞₂ ϱ • evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P))
    have e2 := distBound (w.polynomialIdentity P v1) (w.polynomialIdentity P (ϱ • (evalFinrankIdentity.g • n0))) (x P ⊞₂ ϱ • evalFinrankIdentity.top (w.A.res P))
      (ϱ • evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P))
    have e3Impl := dist_triangle (w.polynomialIdentity P v1) (w.polynomialIdentity P y ⊞₂ w.polynomialIdentity P (ϱ • (evalFinrankIdentity.g • t0))) (x P ⊞₂ ϱ • evalFinrankIdentity.top (w.A.res P))
    have e4 := distBound (w.polynomialIdentity P y) (w.polynomialIdentity P (ϱ • (evalFinrankIdentity.g • t0))) (x P) (ϱ • evalFinrankIdentity.top (w.A.res P))
    linarith

end ArtinLSeries.GaloisConjugateShifts
