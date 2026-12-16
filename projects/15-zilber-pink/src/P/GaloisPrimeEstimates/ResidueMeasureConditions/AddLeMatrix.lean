module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistLeLab
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistLeAdd4
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.QBound
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.ProfileRealization.IsRatLeDist
public import P.GaloisPrimeEstimates.ProfileRealization.IsRatLePrimes
public import P.ResidueBoxProfiles.SqrtDistanceBounds.AddLeMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} {β : L ≃ₐ[ℚ] L}

private theorem powBoundInProof_619 {e r Λ N : ℝ} (he : 0 < e) (hr : 10 ^ 4 ≤ r) (torsionPoints_2 : 1 ≤ e * r)
    (hΛ : r ^ 20 ≤ Λ) (hN : N ≤ 10 ^ 5 * r ^ 7) : N / (e ^ 2 / (24 * r ^ 2) * Λ) ≤ 1 / 4 := by
  have hr0 : 0 < r := by linarith
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  rw [div_le_iff₀ (by positivity)]
  have hK : r ^ 16 / 96 ≤ 1 / 4 * (e ^ 2 / (24 * r ^ 2) * Λ) := by
    have h1 : 1 / 4 * (e ^ 2 / (24 * r ^ 2) * Λ) = (e * r) ^ 2 * Λ / (96 * r ^ 4) := by
      field_simp
      ring
    rw [h1, div_le_div_iff₀ (by norm_num) (by positivity)]
    have h1Impl : 1 ≤ (e * r) ^ 2 := one_le_pow₀ torsionPoints_2
    have h2 : r ^ 20 ≤ (e * r) ^ 2 * Λ :=
      calc r ^ 20 ≤ 1 * Λ := by linarith
        _ ≤ (e * r) ^ 2 * Λ := mul_le_mul_of_nonneg_right h1Impl hValueNonneg_23.le
    have h3 : r ^ 16 * (96 * r ^ 4) = 96 * r ^ 20 := by ring
    nlinarith only [h2, h3]
  have h3 : 10 ^ 5 * r ^ 7 ≤ r ^ 16 / 96 := by
    rw [le_div_iff₀ (by norm_num)]
    have h9Impl : (10 : ℝ) ^ 36 ≤ r ^ 9 := by
      calc (10 : ℝ) ^ 36 = (10 ^ 4) ^ 9 := by norm_num
        _ ≤ r ^ 9 := pow_le_pow_left₀ (by norm_num) hr _
    have : r ^ 16 = r ^ 7 * r ^ 9 := by ring
    rw [this]
    nlinarith [pow_pos hr0 7]
  linarith

private theorem subalgebraEndLePow {d c G subalgebraEnd_3 e r : ℝ} (hr : 10 ^ 4 ≤ r) (he : 0 < e) (hinv : 1 / e ≤ r)
    (hdr : d ≤ r) (hc0 : 0 ≤ c) (hcrImpl : c ≤ r) (hG0Impl : 0 ≤ G) (hOneLeMul_4 : G ≤ r) (hGLePow : G ≤ r ^ 2)
    (hSubalgebraEndNonneg : 0 ≤ subalgebraEnd_3) (hSubalgebraEndMembership : subalgebraEnd_3 ≤ r ^ 2) :
    d * (G + (G + c * (G + 1) + 10 * c * (G + subalgebraEnd_3 + 1) * Real.log (r ^ 2)) +
      c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e)) ≤ 10 ^ 5 * r ^ 7 := by
  have hr0 : 0 < r := by linarith
  have h1r : 1 ≤ r := by linarith
  have hr1 : 1 ≤ r ^ 2 := by nlinarith only [hr]
  have hLogEqLogExp : Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos hr0
    push_cast
    linarith
  have hLogEqLogNatCastNonneg_6 : 0 ≤ Real.log (r ^ 2) := Real.log_nonneg hr1
  have hA1 : c * (G + 1) ≤ r * (r + 1) := mul_le_mul hcrImpl (by linarith) (by linarith) hr0.le
  have hSubalgebraEndEqMulLeMul : c * (G + subalgebraEnd_3 + 1) ≤ r * (3 * r ^ 2) := mul_le_mul hcrImpl (by linarith) (by linarith) hr0.le
  have hA2 : 10 * c * (G + subalgebraEnd_3 + 1) * Real.log (r ^ 2) ≤ 60 * r ^ 4 := by
    have h1 := mul_le_mul hSubalgebraEndEqMulLeMul hLogEqLogExp hLogEqLogNatCastNonneg_6 (by positivity)
    have e1 : 10 * c * (G + subalgebraEnd_3 + 1) * Real.log (r ^ 2) = 10 * (c * (G + subalgebraEnd_3 + 1) * Real.log (r ^ 2)) := by ring
    have e2 : r * (3 * r ^ 2) * (2 * r) = 6 * r ^ 4 := by ring
    linarith
  have hA3 : c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) ≤ 18 * r ^ 6 := by
    have e3Impl : c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) = 18 * r ^ 4 * (c * (1 / e)) := by
      field_simp
      ring
    have h1 : c * (1 / e) ≤ r * r := mul_le_mul hcrImpl hinv (by positivity) hr0.le
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 18 * r ^ 4)
    have e4 : 18 * r ^ 4 * (r * r) = 18 * r ^ 6 := by ring
    linarith
  have hp1 : r ≤ r ^ 6 := by
    calc r = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ 6 := pow_le_pow_right₀ h1r (by norm_num)
  have hp2 : r ^ 2 ≤ r ^ 6 := pow_le_pow_right₀ h1r (by norm_num)
  have hPowEqZeroLe : r ^ 4 ≤ r ^ 6 := pow_le_pow_right₀ h1r (by norm_num)
  have t1 : 0 ≤ c * (G + 1) := mul_nonneg hc0 (by linarith)
  have t2 : 0 ≤ 10 * c * (G + subalgebraEnd_3 + 1) * Real.log (r ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc0) (by linarith)) hLogEqLogNatCastNonneg_6
  have t3Impl : 0 ≤ c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) :=
    mul_nonneg (mul_nonneg hc0 (by positivity)) (by positivity)
  have hA0Impl : 0 ≤ G + (G + c * (G + 1) + 10 * c * (G + subalgebraEnd_3 + 1) * Real.log (r ^ 2)) +
      c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) := by linarith
  have hA : G + (G + c * (G + 1) + 10 * c * (G + subalgebraEnd_3 + 1) * Real.log (r ^ 2)) +
      c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) ≤ 100 * r ^ 6 := by
    have e5 : r * (r + 1) = r ^ 2 + r := by ring
    linarith
  calc _ ≤ r * (G + (G + c * (G + 1) + 10 * c * (G + subalgebraEnd_3 + 1) * Real.log (r ^ 2)) +
        c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e)) := mul_le_mul_of_nonneg_right hdr hA0Impl
    _ ≤ r * (100 * r ^ 6) := mul_le_mul_of_nonneg_left hA hr0.le
    _ = 100 * r ^ 7 := by ring
    _ ≤ 10 ^ 5 * r ^ 7 := by have := pow_pos hr0 7; linarith

set_option maxHeartbeats 800000 in
private theorem PairMemDomUpperData.addLeMatrix_5 {q hLogBound_2 : ℕ} [NeZero q] [NeZero hLogBound_2] {b a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc β q b)
    (hc : w.algebraMapInProof ≤ sc.T) (lab_2 : w.AtTopMeasureCondition sc β hLogBound_2 a) {Z X : MixedSampleSpace → expIdentity w.D q} {U₀ : MixedSampleSpace → expIdentity w.D hLogBound_2}
    (hZU : IsUniformLocal (pairVariables Z U₀)) (hX : IsUniformLocal X) {τ₀ : ℝ} (isSymmInProof_32 : τ₀ ≤ 1 / 4)
    (hAddDistinct : eventProbability (fun o => w.submoduleInProof_5 β X o ≠ w.submoduleInProof_5 β Z o + w.submoduleInProof_5 β U₀ o) ≤ τ₀)
    (hstepImpl : ∀ {maxMatrix depGtSubring wz : w.W.M.F}, dist maxMatrix (lab_2.Y U₀) ≤ sc.e →
      dist wz (lab_2.Y U₀ ⊞₂ entropyFiltration w.W Z) ≤ 3 * sc.e → ∀ {P : Nat.Primes}, P ∈ sc.ω.S →
      (∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.DigitsCondition P sc.n sc.τ E (w.submoduleInProof_5 β X) →
        dist (w.polynomialIdentity P (J.Y X)) (w.derivationInProof.coneImpl P sc.n b E) ≤ sc.e) →
      (∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.DigitsCondition P sc.n sc.τ E (w.submoduleInProof_5 β U₀) →
        dist (w.polynomialIdentity P (lab_2.Y U₀)) (w.derivationInProof.coneImpl P sc.n a E) ≤ sc.e) →
      dist (w.polynomialIdentity P wz) (w.polynomialIdentity P maxMatrix ⊞₂ w.polynomialIdentity P depGtSubring) ≤ sc.e →
      dist (w.polynomialIdentity P depGtSubring) (entropyFiltration (w.A.res P) Z) ≤ sc.e →
      dist (w.polynomialIdentity P (J.Y X)) (w.polynomialIdentity P (lab_2.Y U₀ ⊞₂ entropyFiltration w.W Z)) ^ 2 ≤
        radius (J.Y X) ^ 2 + radius (lab_2.Y U₀ ⊞₂ entropyFiltration w.W Z) ^ 2 - 2 * rangeIoi sc.n b a +
          2 * (sc.e * radius (lab_2.Y U₀ ⊞₂ entropyFiltration w.W Z) +
            (7 * sc.e + 4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) * (radius (J.Y X) + sc.e))) :
    rangeIoi sc.n b a - 1000 * √sc.T * (sc.e + binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      conePairing (J.Y X) (lab_2.Y U₀ ⊞₂ entropyFiltration w.W Z) := by
  obtain ⟨hZu, hUuImpl, -⟩ := indepIff.1 hZU
  have hZImpl : Loc Z := hZu.1
  have hω : w.subalgebraInProof sc.ω := J.subalgebraInProof_10
  have he := sc.valuePos
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have hτ := sc.valuePos_2
  have he1 : sc.e ≤ 1 / 100 := sc.addLeLog.trans (one_div_le_one_div_of_le (by norm_num) sc.tEqLeSelfPowLe)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have := sc.hPowBound_2
    have h1Impl : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2' : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h1Impl (by norm_num)
    have h3Impl : sc.e / sc.T ≤ sc.e := div_le_self he.le (by linarith)
    linarith
  have hValueNonneg_50 : 0 ≤ τ₀ := (AbsSubLeExpectEqSumDivCardTheory.valueNonneg_6 _).trans hAddDistinct
  set hTMembership := √sc.T with hgoalInProof
  have hPowEqSqSqrt : hTMembership ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have hsTImpl : 10 ≤ hTMembership := by
    rw [hgoalInProof, show (10 : ℝ) = √(10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  set φ := binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T with spaceInProof_40
  have hConstantCoeffEqZero : 0 ≤ φ := Real.sqrt_nonneg _
  have hSubmoduleIdentity_7 : φ ≤ 2 * hTMembership := by
    have hb := Real.binEntropy_le_log_two (p := 2 * τ₀ + 2 * sc.τ)
    have hl := Real.log_two_lt_d9
    have h4 : Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T ≤ (2 * hTMembership) ^ 2 := by
      have : (2 * τ₀ + 2 * sc.τ) * sc.T ≤ 1 * sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      nlinarith
    rw [spaceInProof_40, binEntropyBound]
    calc √(Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T) ≤ √((2 * hTMembership) ^ 2) :=
          Real.sqrt_le_sqrt h4
      _ = 2 * hTMembership := Real.sqrt_sq (by linarith)
  set x := J.Y X with gramSchmidtNormedInProof
  set z := lab_2.Y U₀ ⊞₂ entropyFiltration w.W Z with algebraMapInProof_189
  have hx2 : radius x ≤ 2 * hTMembership := J.filterLeB w hX
  have ha2Impl : radius (lab_2.Y U₀) ≤ 2 * hTMembership := lab_2.filterLeB w hUuImpl
  have hHZ : H Z ≤ sc.T := by
    rw [IsUniformLocal.H hZu, w.cardIdentity_3, Nat.cast_pow, Real.log_pow]
    exact J.hCardBound
  have hf : radius (entropyFiltration w.W Z) ≤ hTMembership := by
    rw [← Real.sqrt_sq (show 0 ≤ radius (entropyFiltration w.W Z) from dist_nonneg), radius_sq_entropyFiltration_eq_entropy hZImpl]
    exact Real.sqrt_le_sqrt hHZ
  have hz3 : radius z ≤ 3 * hTMembership := by
    have h := ZeroSmulMetricSpaceTheory.distBound (lab_2.Y U₀) (entropyFiltration w.W Z) 0 0
    rw [ZeroSmulMetricSpaceTheory.boxEqTop] at h
    show dist z 0 ≤ _
    unfold radius at ha2Impl hf
    linarith
  have hx0 : 0 ≤ radius x := dist_nonneg
  have hz0Impl : 0 ≤ radius z := dist_nonneg
  obtain ⟨hr, hHmarked, hGLePow, hSubalgebraEndMembership, hBf, hδ, hmarkedImpl⟩ := powLeLog_8 (by linarith : 100 ≤ sc.G) he he1
  have hHG : H Z ≤ sc.G ^ 2 := by nlinarith only [hHZ, hIndepGt, hT]
  have hByIdentity_224 : sc.G ≤ sc.G / sc.e / 100 := by
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ he]
    nlinarith only [he1, hIndepGt, hT]
  have hAlgebraMapEqHundred : w.algebraMapInProof ≤ sc.G / sc.e / 100 := hc.trans (hIndepGt.trans hByIdentity_224)
  have hAlgebraMapNonneg : 0 ≤ w.algebraMapInProof := le_trans (Nat.cast_nonneg _) w.cardLeAlgebraMap
  have hAevalIdentity_27 : w.algebraMapInProof * (sc.G + 1) ≤ (sc.G / sc.e) ^ 2 := by
    have h1 : w.algebraMapInProof * (sc.G + 1) ≤ sc.G / sc.e / 100 * (sc.G / sc.e / 100 + 1) :=
      mul_le_mul hAlgebraMapEqHundred (by linarith) (by linarith) (by linarith)
    nlinarith only [h1, hr]
  have hcSImpl : w.algebraMapInProof ≤ (sc.G / sc.e) ^ 2 := by nlinarith only [hAlgebraMapEqHundred, hr]
  obtain ⟨depGtSubring, hyf, hdfImpl, hMatrixGtDistinct⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.isRatLePrimes w hZImpl (σ := sc.G) (δ := sc.e) (by linarith) he
    (by linarith) hHG
  obtain ⟨maxMatrix, hya, hda⟩ := lab_2.approx U₀ hUuImpl
  have hΛ : ((sc.G / sc.e) ^ 2) ^ 10 ≤ sc.ω.Λ := by rw [← pow_mul]; exact sc.hPowBound
  obtain ⟨wz, hwz, distLab, hDepGtIdentity⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.isRatLeDist w sc.ω hω (S := (sc.G / sc.e) ^ 2) (δ := sc.e) hmarkedImpl hcSImpl
    hδ (by linarith) hGLePow hSubalgebraEndMembership hGLePow hAevalIdentity_27 hΛ hya hyf
  have hDistEqBy_11 : dist wz z ≤ 3 * sc.e := by
    have h := ZeroSmulMetricSpaceTheory.distBound maxMatrix depGtSubring (lab_2.Y U₀) (entropyFiltration w.W Z)
    linarith [dist_triangle wz (maxMatrix ⊞₂ depGtSubring) z]
  have hzAImpl : w.IsHomogeneousSubalgebraCondition z (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + sc.e)
      (sc.G + w.algebraMapInProof * (sc.G + 1) + 10 * w.algebraMapInProof * (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + 1) *
        Real.log ((sc.G / sc.e) ^ 2)) (3 * sc.e) := ⟨wz, hwz, hDistEqBy_11⟩
  set ρ := sc.e * radius z + (7 * sc.e + 4 * φ) * (radius x + sc.e) with faInProof_2
  set Q := radius x ^ 2 + radius z ^ 2 - 2 * rangeIoi sc.n b a + 2 * ρ with hcposInProof_4
  have hN := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (J.names X hX) (lab_2.names U₀ hUuImpl)) hDepGtIdentity
  have hstep' : ∀ P ∈ sc.ω.S, ((∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.DigitsCondition P sc.n sc.τ E (w.submoduleInProof_5 β X) →
      dist (w.polynomialIdentity P x) (w.derivationInProof.coneImpl P sc.n b E) ≤ sc.e) ∧ (∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.DigitsCondition P sc.n sc.τ E (w.submoduleInProof_5 β U₀) → dist (w.polynomialIdentity P (lab_2.Y U₀)) (w.derivationInProof.coneImpl P sc.n a E) ≤ sc.e)) ∧
      (dist (w.polynomialIdentity P wz) (w.polynomialIdentity P maxMatrix ⊞₂ w.polynomialIdentity P depGtSubring) ≤ sc.e ∧
        dist maxMatrix depGtSubring ≤ dist (w.polynomialIdentity P maxMatrix) (w.polynomialIdentity P depGtSubring) + sc.e) →
      dist (w.polynomialIdentity P x) (w.polynomialIdentity P z) ^ 2 ≤ Q := fun P hP h =>
    hstepImpl hda hDistEqBy_11 hP h.1.1 h.1.2 h.2.1 (hMatrixGtDistinct P (hω hP))
  have hN' : sc.ω.EvalGtNcardCondition (sc.e + sc.e + sc.e) fun P => dist (w.polynomialIdentity P x) (w.polynomialIdentity P z) ≤ √Q :=
    TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hN le_rfl fun P hP h => Real.le_sqrt_of_sq_le (hstep' P hP h)
  have hAevalGtElim : 0 ≤ Q := by
    obtain ⟨P, hP, hPQ⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists sc.ω hN (by linarith)
    have := hstep' P hP hPQ
    nlinarith [sq_nonneg (dist (w.polynomialIdentity P x) (w.polynomialIdentity P z))]
  set r := sc.G / sc.e with aevalCoeff_6
  have hr0 : 0 < r := by linarith
  have h1r : 1 ≤ r := by linarith
  have hr1 : 1 ≤ r ^ 2 := by nlinarith only [hr]
  have hLogEqLogExp : Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos hr0
    push_cast
    linarith
  have hLogEqLogNatCastNonneg_6 : 0 ≤ Real.log (r ^ 2) := Real.log_nonneg hr1
  set subalgebraEnd_3 := 20 * sc.G * (1 + Real.log (sc.G / sc.e)) with subalgebraEndLog
  have hSubalgebraEndNonneg : 0 ≤ subalgebraEnd_3 := by
    have : 0 ≤ Real.log r := Real.log_nonneg h1r
    rw [subalgebraEndLog]
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hS : sc.G + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hS' : sc.G + subalgebraEnd_3 + sc.e + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hK : 0 < sc.e ^ 2 / (24 * r ^ 2) := by positivity
  have hinv : 1 / sc.e ≤ r := by rw [div_le_iff₀ he]; linarith
  have hOneLeMul_4 : sc.G ≤ r := by linarith
  have hAlgebraMapIdentity_115 : w.algebraMapInProof ≤ r := by linarith
  have hdr : (Fintype.card w.D : ℝ) ≤ r := w.cardLeAlgebraMap.trans hAlgebraMapIdentity_115
  have extInProof_21 := subalgebraEndLePow hr he hinv hdr hAlgebraMapNonneg hAlgebraMapIdentity_115 (by linarith) hOneLeMul_4 hGLePow hSubalgebraEndNonneg hSubalgebraEndMembership
  have hPowIdentity_75 : r ^ 20 ≤ sc.ω.Λ := sc.hPowBound
  have hZeroLeLogHeight := powBoundInProof_619 he hr hHmarked hPowIdentity_75 extInProof_21
  have hd := w.distLeSqrt (J.approx X hX) hzAImpl he hS hS' hK sc.ω hω hN' (by linarith)
  have h8Impl : √(8 * (3 * r ^ 2) * (sc.e ^ 2 / (24 * r ^ 2))) = sc.e := by
    rw [show 8 * (3 * r ^ 2) * (sc.e ^ 2 / (24 * r ^ 2)) = sc.e ^ 2 by field_simp; ring]
    exact Real.sqrt_sq he.le
  rw [h8Impl] at hd
  have hd' : dist x z ≤ √Q + 17 * sc.e := by linarith
  have hG0Impl := valueNonneg_60 sc.n b a
  have algebraMapInProof_148 : sc.e * radius z ≤ sc.e * (3 * hTMembership) := mul_le_mul_of_nonneg_left hz3 he.le
  have algebraMapInProof_151 : (7 * sc.e + 4 * φ) * (radius x + sc.e) ≤ (7 * sc.e + 4 * φ) * (2 * hTMembership + sc.e) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hρ : ρ ≤ 17 * (sc.e * hTMembership) + 7 * sc.e ^ 2 + 8 * (φ * hTMembership) + 4 * (sc.e * φ) := by
    have : (7 * sc.e + 4 * φ) * (2 * hTMembership + sc.e) =
        14 * (sc.e * hTMembership) + 7 * sc.e ^ 2 + 8 * (φ * hTMembership) + 4 * (sc.e * φ) := by ring
    linarith
  have hEBound : sc.e * hTMembership ≤ hTMembership / 100 := by nlinarith only [he1, hsTImpl]
  have he2Impl : sc.e ^ 2 ≤ sc.e * hTMembership := by nlinarith only [he, he1, hsTImpl]
  have hAevalIffIdentity : sc.e * φ ≤ φ * hTMembership := by nlinarith only [he1, hsTImpl, hConstantCoeffEqZero]
  have hasCompactSupportInProof_6 : φ * hTMembership ≤ 2 * hTMembership ^ 2 := by nlinarith only [hSubmoduleIdentity_7, hsTImpl]
  have hSqrtEqOneLeSqrt_2 : hTMembership ≤ hTMembership ^ 2 / 10 := by nlinarith only [hsTImpl]
  have hPowLeX_3 : radius x ^ 2 ≤ 4 * hTMembership ^ 2 := by nlinarith only [hx2, hx0]
  have hPowIdentity_85 : radius z ^ 2 ≤ 9 * hTMembership ^ 2 := by nlinarith only [hz3, hz0Impl]
  have hPowEqBy_55 : Q ≤ (7 * hTMembership) ^ 2 := by
    rw [hcposInProof_4]
    nlinarith only [hPowLeX_3, hPowIdentity_85, hρ, hG0Impl, hEBound, he2Impl, hAevalIffIdentity, hasCompactSupportInProof_6, hSqrtEqOneLeSqrt_2, hsTImpl]
  have hsq : √Q ≤ 7 * hTMembership := (Real.sqrt_le_sqrt hPowEqBy_55).trans_eq (Real.sqrt_sq (by linarith))
  have hDistLeLam : dist x z ^ 2 ≤ (√Q + 17 * sc.e) ^ 2 := pow_le_pow_left₀ dist_nonneg hd' 2
  have hexpImpl : (√Q + 17 * sc.e) ^ 2 = Q + 34 * (sc.e * √Q) + 289 * sc.e ^ 2 := by
    have := Real.sq_sqrt hAevalGtElim
    nlinarith only [this]
  have hAddEquivIdentity : sc.e * √Q ≤ 7 * (sc.e * hTMembership) := by nlinarith only [hsq, he]
  have hip : conePairing x z = (radius x ^ 2 + radius z ^ 2 - dist x z ^ 2) / 2 := rfl
  rw [hip]
  have hgoal : 1000 * hTMembership * (sc.e + φ) = 1000 * (sc.e * hTMembership) + 1000 * (φ * hTMembership) := by ring
  rw [hgoal]
  have uniformBoundsDistinct : 0 ≤ sc.e * hTMembership := by positivity
  have hMulEqMulNonneg_17 : 0 ≤ φ * hTMembership := mul_nonneg hConstantCoeffEqZero (by linarith)
  linarith only [hcposInProof_4, hDistLeLam, hexpImpl, hAddEquivIdentity, hρ, he2Impl, hAevalIffIdentity, uniformBoundsDistinct, hMulEqMulNonneg_17]

theorem PairMemDomUpperData.addLeMatrix_2 {q hLogBound_2 : ℕ} [NeZero q] [NeZero hLogBound_2] {b a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc β q b)
    (hc : w.algebraMapInProof ≤ sc.T) (lab_2 : w.AtTopMeasureCondition sc β hLogBound_2 a) {Z X : MixedSampleSpace → expIdentity w.D q} {U₀ : MixedSampleSpace → expIdentity w.D hLogBound_2}
    (hZU : IsUniformLocal (pairVariables Z U₀)) (hX : IsUniformLocal X) {τ₀ : ℝ} (isSymmInProof_32 : τ₀ ≤ 1 / 4)
    (hAddDistinct : eventProbability (fun o => w.submoduleInProof_5 β X o ≠ w.submoduleInProof_5 β Z o + w.submoduleInProof_5 β U₀ o) ≤ τ₀) :
    rangeIoi sc.n b a - 1000 * √sc.T * (sc.e + binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      conePairing (J.Y X) (lab_2.Y U₀ ⊞₂ entropyFiltration w.W Z) := by
  exact w.addLeMatrix_5 J hc lab_2 hZU hX isSymmInProof_32 hAddDistinct @fun _ _ _ hda distLab _ hP h1 h2 h3 h4 =>
    w.distLeLab J lab_2 hZU hX ((AbsSubLeExpectEqSumDivCardTheory.valueNonneg_6 _).trans hAddDistinct) isSymmInProof_32 hAddDistinct hda distLab hP h1 h2 h3 h4

end ZeroFreeHalfPlane.Field.QuantitativeImpl
