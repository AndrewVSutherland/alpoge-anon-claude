module

public import P.EntropyEstimates.ScaleWindowEstimates.RpowOneZMod
public import P.EntropyEstimates.ScaleWindowEstimates.ZModLePow
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsPrimeExp
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.PowLeMatrix
public import P.RationalPointApproximation.RationalPointSteps.IndepIffIndep

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.InvAntiPowLeOfLeOneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

private theorem addBound_19 {Y : Type*} [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y] (x y : Y) :
    radius (x ⊞₂ y) ≤ radius x + radius y := by
  have h1 := dist_triangle (x ⊞₂ y) x 0
  have h2 : dist (x ⊞₂ y) x = radius y := by rw [dist_comm, distIdentity_4]
  have h3 : radius (x ⊞₂ y) = dist (x ⊞₂ y) 0 := rfl
  have h4 : radius x = dist x 0 := rfl
  linarith

private theorem powLeAdd_46 {Y : Type*} [MetricSpace Y] [RadialMetricAction Y] {a b : Y} {δ : ℝ}
    (h : dist a b ≤ δ) : |radius a ^ 2 - radius b ^ 2| ≤ δ * (2 * radius a + δ) := by
  have h1 : |radius a - radius b| ≤ δ := (abs_dist_sub_le a b 0).trans h
  have ha := valueNonneg a
  have hb := valueNonneg b
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h1
  rw [show radius a ^ 2 - radius b ^ 2 = (radius a - radius b) * (radius a + radius b) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ radius a + radius b)]
  have h2 : radius a + radius b ≤ 2 * radius a + δ := by linarith [(abs_le.1 h1).1]
  exact mul_le_mul h1 h2 (by positivity) hδ

private theorem factorialLePow_2 {T e δ ε : ℝ} (hT : 100 ≤ T) (he : e ≤ (T ^ 4)⁻¹) (hValueNonneg : 0 ≤ δ)
    (hδ : δ ≤ (T ^ 4)⁻¹) (hε : ε ≤ (T ^ 4)⁻¹) :
    100 * e * T + 2 * (ε + 100 * e * T) + δ * (6 * √T + δ) ≤ 1 / T ∧ 200 * e * T + √T * δ ≤ 1 / T := by
  have hT0Impl : 0 < T := by linarith
  set y := (T ^ 4)⁻¹ with hy
  have hy0 : 0 < y := by positivity
  have hyT : y * T = (T ^ 3)⁻¹ := by
    rw [hy, show T ^ 4 = T ^ 3 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ hT0Impl.ne', mul_one]
  have hkeyImpl : 309 * (T ^ 3)⁻¹ ≤ 1 / T := by
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ (by positivity), show T⁻¹ * T ^ 3 = T ^ 2 by
      field_simp]
    nlinarith
  have hsTImpl : √T ≤ T := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hSqrtEqSqrtPos := Real.sqrt_nonneg T
  have h1 : e * T ≤ y * T := mul_le_mul_of_nonneg_right he hT0Impl.le
  have hy1 : y ≤ y * T := le_mul_of_one_le_right hy0.le (by linarith)
  have hyyImpl : y * y ≤ y * T := mul_le_mul_of_nonneg_left (by
    have : y ≤ 1 := by rw [hy]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    linarith) hy0.le
  have h3 : δ * (6 * √T + δ) ≤ y * (6 * T + y) :=
    mul_le_mul hδ (by linarith) (by positivity) hy0.le
  have h4 : √T * δ ≤ T * y := mul_le_mul hsTImpl hδ hValueNonneg hT0Impl.le
  constructor <;> nlinarith

private theorem rangeIoiMatrix {w : ZeroFreeHalfPlane.PairMemDomUpperData} {s : UltrafilterTendstoAtTopRepData} {Q₀ q : ℕ} [NeZero Q₀] [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J₀ : w.AtTopMeasureCondition s Q₀ a) (B₀ : MixedSampleSpace → ZMod Q₀) (X : MixedSampleSpace → ZMod q) (hBX : IsUniformLocal (pairVariables B₀ X))
    (hqQ : (q : ℝ) ≤ Q₀) (differentiableOnEqExp : Real.log Q₀ ≤ s.T / 2) {δ ε : ℝ}
    (hd : dist (J₀.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B₀)
      (projFixedByStabilizer X (J₀.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B₀) ⊞₂ entropyFiltration w.A.toGaussianGeometry B₀) ≤ δ)
    (submoduleZMod_126 : conePairing (J₀.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X))) (entropyFiltration w.A.toGaussianGeometry B₀) ≤ ε) (hε : 0 ≤ ε) :
    |radius (projFixedByStabilizer X (J₀.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B₀)) ^ 2 - rangeIoi s.n a a| ≤
        100 * s.e * s.T + 2 * (ε + 100 * s.e * s.T) + δ * (6 * √s.T + δ) ∧
      rangeIoi_2 s.n a - 200 * s.e * s.T - √s.T * δ ≤
        conePairing (projFixedByStabilizer X (J₀.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B₀)) (entropyFiltration w.A.toGaussianGeometry X) ∧
      conePairing (projFixedByStabilizer X (J₀.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B₀)) (entropyFiltration w.A.toGaussianGeometry X) ≤
        conePairing (J₀.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B₀) (entropyFiltration w.A.toGaussianGeometry X) + √s.T * δ := by
  obtain ⟨hB, hX, hi⟩ := indepIff.1 hBX
  obtain ⟨hV, hEqInProof_39⟩ : IsUniformLocal (mvPolynomialPolynomial_2 B₀ (lieLeNorm X)) ∧ Indep (mvPolynomialPolynomial_2 B₀ (lieLeNorm X)) X :=
    Indep.mvPolynomialDvdAeval hB hi fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod Q₀)
  set V := mvPolynomialPolynomial_2 B₀ (lieLeNorm X) with hVdef
  set u := J₀.Y V ⊞₂ entropyFiltration w.A.toGaussianGeometry B₀ with hu
  set ζ := projFixedByStabilizer X u with hζ
  have hT := s.tEqLeSelfPowLe
  have hT0Impl : 0 < s.T := by linarith
  have hsTImpl := Real.sqrt_nonneg s.T
  have hsq : √s.T ^ 2 = s.T := Real.sq_sqrt hT0Impl.le
  have he := s.valuePos
  have hδ : 0 ≤ δ := dist_nonneg.trans hd
  have independentInProof_2 : H B₀ = Real.log Q₀ := by rw [IsUniformLocal.H hB, ZMod.card]
  have hHLeAdd : H X = Real.log q := by rw [IsUniformLocal.H hX, ZMod.card]
  have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hLogEqLogNonneg_4 : 0 ≤ Real.log q := Real.log_nonneg hq1Impl
  have hLogEqLogLeLog_31 : Real.log q ≤ Real.log Q₀ := Real.log_le_log (by linarith) hqQ
  have hnB : radius (entropyFiltration w.A.toGaussianGeometry B₀) ^ 2 = Real.log Q₀ := by rw [radius_sq_entropyFiltration_eq_entropy hB.1, independentInProof_2]
  have hNLeX : radius (entropyFiltration w.A.toGaussianGeometry X) ^ 2 = Real.log q := by rw [radius_sq_entropyFiltration_eq_entropy hX.1, hHLeAdd]
  have hComputable_4 : IsFixedByStabilizer X ζ := (projIdentity (submoduleMatrixIsClosed X).1 (submoduleMatrixIsClosed X).2 u).1
  have hPowIdentity_169 : conePairing (entropyFiltration w.A.toGaussianGeometry B₀) ζ = 0 := by
    have h := (distIdentity_2 hi (matrixCondition hB.1) IndepIsDenseTheory.matrixCondition_3 (by rw [boxEqTop]; exact matrixCondition hB.1)
      (submoduleMatrix_3 hB.1) ((submoduleMatrixIsClosed B₀).1.zero) ((submoduleMatrixIsClosed X).1.zero) hComputable_4).2.1
    simpa using h
  have hcomm : ζ ⊞₂ entropyFiltration w.A.toGaussianGeometry B₀ = entropyFiltration w.A.toGaussianGeometry B₀ ⊞₂ ζ := boxMidIdentityEq _ _
  have hPowEqLog_5 : radius (entropyFiltration w.A.toGaussianGeometry B₀ ⊞₂ ζ) ^ 2 = Real.log Q₀ + radius ζ ^ 2 := by
    rw [powEqMatrix, hPowIdentity_169, hnB]; ring
  have hnuImpl : radius u ^ 2 = radius (J₀.Y V) ^ 2 + Real.log Q₀ + 2 * conePairing (J₀.Y V) (entropyFiltration w.A.toGaussianGeometry B₀) := by
    rw [hu, powEqMatrix, hnB]
  have hd' : dist u (entropyFiltration w.A.toGaussianGeometry B₀ ⊞₂ ζ) ≤ δ := by rw [← hcomm]; exact hd
  have hr := powLeAdd_46 hd'
  rw [hPowEqLog_5] at hr
  have hJImpl := J₀.rangeIoiLeMul w hV
  have hJn := J₀.filterLeB w hV
  have hlowImpl := J₀.mulLeMatrix w hV hB.1 (by rw [independentInProof_2]; linarith)
  have hnB' : radius (entropyFiltration w.A.toGaussianGeometry B₀) ≤ √s.T := by
    rw [← Real.sqrt_sq (valueNonneg _), hnB]; exact Real.sqrt_le_sqrt (by linarith)
  have hByIdentity_124 : radius (entropyFiltration w.A.toGaussianGeometry X) ≤ √s.T := by
    rw [← Real.sqrt_sq (valueNonneg _), hNLeX]; exact Real.sqrt_le_sqrt (by linarith)
  have hunImpl : radius u ≤ 3 * √s.T := by
    have := addBound_19 (J₀.Y V) (entropyFiltration w.A.toGaussianGeometry B₀)
    rw [← hu] at this
    linarith
  have hr' : |radius u ^ 2 - (Real.log Q₀ + radius ζ ^ 2)| ≤ δ * (6 * √s.T + δ) :=
    hr.trans (mul_le_mul_of_nonneg_left (by linarith) hδ)
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le] at hJImpl hr' ⊢
    constructor <;> linarith
  ·
    have hLP : Loc (pairVariables B₀ X) := hBX.1
    have hFPImpl : entropyFiltration w.A.toGaussianGeometry (pairVariables B₀ X) = entropyFiltration w.A.toGaussianGeometry B₀ ⊞₂ entropyFiltration w.A.toGaussianGeometry X := (entropyFiltration_pair_and_orthogonal_of_indep hi).1
    have hSqrtLeLeft : entropyFiltration w.A.toGaussianGeometry (pairVariables B₀ X) = entropyFiltration w.A.toGaussianGeometry V ⊞₂ entropyFiltration w.A.toGaussianGeometry X := by
      rw [← (entropyFiltration_pair_and_orthogonal_of_indep hEqInProof_39).1]
      refine leAntisymmSetoidBoundEq (fun ω ω' h => ?_) (fun ω ω' h => ?_)
      · simp only [pairVariables, Prod.mk.injEq] at h ⊢
        refine ⟨?_, h.2⟩
        have h1 := h.1
        simp only [hVdef, mvPolynomialPolynomial_2, lieLeNorm] at h1
        rw [h.2] at h1
        exact add_right_cancel h1
      · simp only [pairVariables, Prod.mk.injEq] at h ⊢
        refine ⟨?_, h.2⟩
        simp only [hVdef, mvPolynomialPolynomial_2, lieLeNorm]
        rw [h.1, h.2]
    have hprodImpl : conePairing (entropyFiltration w.A.toGaussianGeometry B₀ ⊞₂ ζ) (entropyFiltration w.A.toGaussianGeometry B₀ ⊞₂ entropyFiltration w.A.toGaussianGeometry X) = Real.log Q₀ + conePairing ζ (entropyFiltration w.A.toGaussianGeometry X) := by
      have h2 : IsPolarToInvariants (entropyFiltration w.A.toGaussianGeometry B₀ ⊞₂ entropyFiltration w.A.toGaussianGeometry B₀) := by
        have h2' := (matrixCondition (W := w.A.toGaussianGeometry) hB.1).smul 2
        have e2 : (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry B₀ = entropyFiltration w.A.toGaussianGeometry B₀ ⊞₂ entropyFiltration w.A.toGaussianGeometry B₀ := by
          rw [show (2 : ℝ≥0) = 1 + 1 by norm_num, ← addIdentity_5, one_smul]
        rwa [e2] at h2'
      have h := (distIdentity_2 hi (matrixCondition hB.1) (matrixCondition hB.1) h2 (submoduleMatrix_3 hB.1) (submoduleMatrix_3 hB.1) hComputable_4 (submoduleMatrix_3 hX.1)).2.1
      rw [h, matrixEqPow, hnB]
    have logHeightInProof_8 : conePairing (entropyFiltration w.A.toGaussianGeometry (pairVariables B₀ X)) (entropyFiltration w.A.toGaussianGeometry B₀) = Real.log Q₀ := by
      rw [conePairing_eq_entropy_of_isDeterminedBy hLP (fun ω ω' h => by simp only [pairVariables, Prod.mk.injEq] at h; exact h.1), independentInProof_2]
    have hsup : conePairing (entropyFiltration w.A.toGaussianGeometry (pairVariables B₀ X)) (J₀.Y V) + conePairing (entropyFiltration w.A.toGaussianGeometry (pairVariables B₀ X)) (entropyFiltration w.A.toGaussianGeometry B₀) ≤
        conePairing (entropyFiltration w.A.toGaussianGeometry (pairVariables B₀ X)) u := matrixBound _ _ _
    have hFinitePlaceIdentity_9 := matrixBound (J₀.Y V) (entropyFiltration w.A.toGaussianGeometry V) (entropyFiltration w.A.toGaussianGeometry X)
    have eA : conePairing (entropyFiltration w.A.toGaussianGeometry (pairVariables B₀ X)) (J₀.Y V) = conePairing (J₀.Y V) (entropyFiltration w.A.toGaussianGeometry V ⊞₂ entropyFiltration w.A.toGaussianGeometry X) := by rw [matrixIdentity, hSqrtLeLeft]
    have hENNRealGt := J₀.matrixInProof_235 w hV
    have hJX := J₀.mulLeMatrix w hV hX.1 (by rw [hHLeAdd]; linarith)
    have hnPImpl : radius (entropyFiltration w.A.toGaussianGeometry (pairVariables B₀ X)) ≤ √s.T := by
      rw [hFPImpl, ← Real.sqrt_sq (valueNonneg _), powEqMatrix, hnB, hNLeX, (entropyFiltration_pair_and_orthogonal_of_indep hi).2]
      exact Real.sqrt_le_sqrt (by linarith)
    have homogeneousComponentMemMove := matrixLeDist_2 (entropyFiltration w.A.toGaussianGeometry (pairVariables B₀ X)) u (entropyFiltration w.A.toGaussianGeometry B₀ ⊞₂ ζ)
    have hMatrixIdentity_103 : |conePairing (entropyFiltration w.A.toGaussianGeometry (pairVariables B₀ X)) u - conePairing (entropyFiltration w.A.toGaussianGeometry (pairVariables B₀ X)) (entropyFiltration w.A.toGaussianGeometry B₀ ⊞₂ ζ)| ≤ √s.T * δ :=
      homogeneousComponentMemMove.trans (mul_le_mul hnPImpl hd' dist_nonneg hsTImpl)
    have eCImpl : conePairing (entropyFiltration w.A.toGaussianGeometry (pairVariables B₀ X)) (entropyFiltration w.A.toGaussianGeometry B₀ ⊞₂ ζ) = Real.log Q₀ + conePairing ζ (entropyFiltration w.A.toGaussianGeometry X) := by
      rw [matrixIdentity, hFPImpl, hprodImpl]
    rw [abs_le] at hENNRealGt hMatrixIdentity_103
    linarith [hENNRealGt.1, hMatrixIdentity_103.1]
  · have hvar : conePairing (entropyFiltration w.A.toGaussianGeometry B₀ ⊞₂ ζ) (entropyFiltration w.A.toGaussianGeometry X) = conePairing ζ (entropyFiltration w.A.toGaussianGeometry X) := LevelLift.matrixIdentity_27 hi (matrixCondition hB.1) (submoduleMatrix_3 hB.1) hComputable_4 (submoduleMatrix_3 hX.1)
    have homogeneousComponentMemMove := matrixLeDist_2 (entropyFiltration w.A.toGaussianGeometry X) u (entropyFiltration w.A.toGaussianGeometry B₀ ⊞₂ ζ)
    have hMatrixIdentity_103 : |conePairing (entropyFiltration w.A.toGaussianGeometry X) u - conePairing (entropyFiltration w.A.toGaussianGeometry X) (entropyFiltration w.A.toGaussianGeometry B₀ ⊞₂ ζ)| ≤ √s.T * δ :=
      homogeneousComponentMemMove.trans (mul_le_mul hByIdentity_124 hd' dist_nonneg hsTImpl)
    rw [matrixIdentity (entropyFiltration w.A.toGaussianGeometry X) u, matrixIdentity (entropyFiltration w.A.toGaussianGeometry X) (entropyFiltration w.A.toGaussianGeometry B₀ ⊞₂ ζ), hvar] at hMatrixIdentity_103
    rw [abs_le] at hMatrixIdentity_103
    linarith [hMatrixIdentity_103.1]

private theorem powBoundInProof_1443 {T e δ : ℝ} (hT : 100 ≤ T) (he : e ≤ (T ^ 5)⁻¹) (hValueNonneg : 0 ≤ δ)
    (hδ : δ ≤ (T ^ 4)⁻¹) : 100 * e * T ^ 2 + √T * δ ≤ 1 / T := by
  have hT0Impl : 0 < T := by linarith
  have hsTImpl : √T ≤ T := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h1 : 100 * e * T ^ 2 ≤ 100 * (T ^ 5)⁻¹ * T ^ 2 := by gcongr
  have h2 : √T * δ ≤ T * (T ^ 4)⁻¹ := mul_le_mul hsTImpl hδ hValueNonneg hT0Impl.le
  have e1 : 100 * (T ^ 5)⁻¹ * T ^ 2 = 100 / T ^ 3 := by field_simp
  have e2 : T * (T ^ 4)⁻¹ = 1 / T ^ 3 := by field_simp
  have e3Impl : 101 / T ^ 3 ≤ 1 / T := by
    rw [div_le_div_iff₀ (by positivity) hT0Impl]
    nlinarith
  rw [e1] at h1
  rw [e2] at h2
  have : 100 / T ^ 3 + 1 / T ^ 3 = 101 / T ^ 3 := by ring
  linarith

private theorem matrixLeRangeIoi (w : ZeroFreeHalfPlane.PairMemDomUpperData) {s : UltrafilterTendstoAtTopRepData} {Q₀ q : ℕ} [NeZero Q₀] [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J₀ : w.AtTopMeasureCondition s Q₀ a) (B₀ : MixedSampleSpace → ZMod Q₀) (X : MixedSampleSpace → ZMod q) (hBX : IsUniformLocal (pairVariables B₀ X))
    (hq : Real.log q ≤ s.T ^ 2) :
    conePairing (J₀.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B₀) (entropyFiltration w.A.toGaussianGeometry X) ≤
      rangeIoi_2 s.n a + 100 * s.e * s.T ^ 2 := by
  obtain ⟨hB, hX, hi⟩ := indepIff.1 hBX
  obtain ⟨-, -, hi'⟩ := indepIff.1 hBX.swap
  have hV : IsUniformLocal (mvPolynomialPolynomial_2 B₀ (lieLeNorm X)) :=
    (Indep.mvPolynomialDvdAeval hB hi fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod Q₀)).1
  obtain ⟨B, hRangeIdentity_58, hoff⟩ := IsUniformLocal.rangeIdentity hX hi'
  have htop : B.top w.A.toGaussianGeometry = entropyFiltration w.A.toGaussianGeometry X := hRangeIdentity_58.top
  have sqrtLog_7 : radius (B.top w.A.toGaussianGeometry) ^ 2 ≤ s.T ^ 2 := by
    rw [htop, radius_sq_entropyFiltration_eq_entropy hX.1, IsUniformLocal.H hX, ZMod.card]
    exact hq
  have h1 := J₀.powLeMatrix_3 w hV B sqrtLog_7
  have ihInProof_2 : B.top w.A.toGaussianGeometry ⊞₂ B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry = 0 := B.topInProof
  have h2 := matrixBound (J₀.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B₀) (B.top w.A.toGaussianGeometry)
    (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry)
  rw [ihInProof_2, matrixEqZero, htop] at h2
  have h3 := matrixBound (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) (J₀.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X))) (entropyFiltration w.A.toGaussianGeometry B₀)
  have h4 : conePairing (entropyFiltration w.A.toGaussianGeometry B₀) (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) = 0 := by
    have hk : L2Filtration.PairingsCancelOnSteps (B.top w.A.toGaussianGeometry) (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) (entropyFiltration w.A.toGaussianGeometry B₀) :=
      FamElimInrDepNilData.lamInProof_4 (IsFixedByStabilizer.existsMvPolynomialAeval (submoduleMatrix_3 hB.1) hoff)
    have h5 := (L2Filtration.IsOpposite.sEqStep B.topInProof _).1 hk
    have h0 : conePairing (entropyFiltration w.A.toGaussianGeometry B₀) (entropyFiltration w.A.toGaussianGeometry X) = 0 := (entropyFiltration_pair_and_orthogonal_of_indep hi).2
    rw [htop] at h5
    linarith
  rw [matrixIdentity (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) (J₀.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X))),
    matrixIdentity (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) (entropyFiltration w.A.toGaussianGeometry B₀), h4,
    matrixIdentity (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry)] at h3
  linarith

theorem existsNeZeroLog_17 (hS : NeZeroMeasurableConditionCondition) :
    ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (s : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      UltrafilterTendstoTendstoCharZero c s g q₀ l L m a q →
      ∀ (Q₀ : ℕ) [NeZero Q₀], (q : ℝ) * s.T ^ c ≤ Q₀ → Real.log Q₀ ≤ s.T / 2 →
      ∀ (J₀ : w.AtTopMeasureCondition s Q₀ a) (B₀ : MixedSampleSpace → ZMod Q₀) (X : MixedSampleSpace → ZMod q), IsUniformLocal (pairVariables B₀ X) →
        |radius (projFixedByStabilizer X (J₀.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B₀)) ^ 2 - rangeIoi s.n a a| ≤ 1 / s.T ∧
        |conePairing (projFixedByStabilizer X (J₀.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B₀)) (entropyFiltration w.A.toGaussianGeometry X) - rangeIoi_2 s.n a| ≤
          1 / s.T ∧
        w.IsHomogeneousSubalgebraCondition (projFixedByStabilizer X (J₀.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B₀)) (s.G ^ 10) (s.G ^ 10) (1 / s.T) := by
  obtain ⟨cS, hSt⟩ := zModLePow_9 hS 4
  obtain ⟨cF, hFi⟩ := ArtinLSeries.MatrixDimDimData.existsPrimeExp hS 4
  refine ⟨cS + cF + 20, ?_⟩
  intro w s g q₀ l L m a q _ hsetImpl Q₀ _ hQ hLogLePow_12 J₀ B₀ X hBX
  have hT := s.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ s.T := by linarith
  have hpowImpl : ∀ j, j ≤ cS + cF + 20 → s.T ^ j ≤ s.T ^ (cS + cF + 20) := fun j hj => pow_le_pow_right₀ coefficientNormInProof hj
  have hq0Impl : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hQj : ∀ j, j ≤ cS + cF + 20 → (q : ℝ) * s.T ^ j ≤ Q₀ := fun j hj =>
    (mul_le_mul_of_nonneg_left (hpowImpl j hj) hq0Impl).trans hQ
  have hd := hSt w s g q₀ l L m a q (hsetImpl.mono (by omega)) Q₀ (hQj cS (by omega)) hLogLePow_12 J₀ B₀ X hBX
  obtain ⟨hR, hG, hq₀, hMulLeMulOfNonnegLeftIdentity_3, hAlgebraMapEqLL, hL, hm, hst, hle, hon, hIcoInclusion, hq, logInProof_150⟩ := hsetImpl
  have hβ : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hR.2.2.2.1
  have logInProof_149 : 1 ≤ g.β * s.T := one_le_mul_of_one_le_of_one_le hβ coefficientNormInProof
  have submoduleZMod_126 := hFi w s g (ParWidthFactorialBoundTestData.mono (by omega) hR) ((pow_le_pow_right₀ logInProof_149 (by omega)).trans hG) q₀ hq₀ hMulLeMulOfNonnegLeftIdentity_3
    l L hAlgebraMapEqLL hL a m hm hst hle hon hIcoInclusion q
    ((mul_le_mul_of_nonneg_left (hpowImpl cF (by omega)) (by positivity)).trans hq) Q₀ (hQj 10 (by omega)) hLogLePow_12
    J₀ B₀ X hBX
  have he : s.e ≤ (s.T ^ (cS + cF + 20))⁻¹ := hR.1.1
  have hExpIdentity_6 : s.e ≤ (s.T ^ 5)⁻¹ := he.trans (inv_anti₀ (by positivity) (hpowImpl 5 (by omega)))
  have hBijectiveKerEqSpanEq : s.e ≤ (s.T ^ 4)⁻¹ :=
    hExpIdentity_6.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
  have hqQ : (q : ℝ) ≤ Q₀ := (le_mul_of_one_le_right hq0Impl (one_le_pow₀ coefficientNormInProof)).trans hQ
  obtain ⟨hn, hlo, hupImpl⟩ := rangeIoiMatrix J₀ B₀ X hBX hqQ hLogLePow_12 hd submoduleZMod_126 (by positivity)
  have hLogEqBy_168 : Real.log q ≤ s.T ^ 2 := by nlinarith
  have hmuImpl := matrixLeRangeIoi w J₀ B₀ X hBX hLogEqBy_168
  obtain ⟨hMatIdentity_2, hRingOfIntegers_3⟩ := factorialLePow_2 hT hBijectiveKerEqSpanEq (by positivity) le_rfl le_rfl
  have hPowBoundIdentity_7 := powBoundInProof_1443 hT hExpIdentity_6 (by positivity) le_rfl
  refine ⟨hn.trans hMatIdentity_2, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  have hPowEqPowLePowLeft_2 : s.T ^ 20 ≤ s.G :=
    (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hβ) 20).trans
      ((pow_le_pow_right₀ logInProof_149 (by omega)).trans hG)
  have he2Impl : s.e ≤ (s.T ^ 2)⁻¹ :=
    hExpIdentity_6.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
  exact ArtinLSeries.OneDivPosApproxTheory.indepIffIndep w s hPowEqPowLePowLeft_2 he2Impl hLogLePow_12 J₀ B₀ X hBX

end ArtinLSeries.InvAntiPowLeOfLeOneTheory
