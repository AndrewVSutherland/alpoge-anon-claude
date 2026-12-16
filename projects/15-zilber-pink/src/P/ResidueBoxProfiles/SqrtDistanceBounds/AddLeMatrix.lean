module
public import P.GaloisReductionEstimates.RationalPointHeights.DistLeLab
public import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeDist
public import P.GaloisPrimeEstimates.DigitExpansions.IsRatLePrimes

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

variable (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData}

theorem valueNonneg_60 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ rangeIoi n a b :=
  Finset.sum_nonneg fun m _ => setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
    div_nonneg (mul_nonneg (a m μ).2 (b m μ).2) (le_of_lt hμ)

theorem powBoundInProof_922 {e r Λ N : ℝ} (he : 0 < e) (hr : 10 ^ 4 ≤ r) (torsionPoints_2 : 1 ≤ e * r) (hΛ : r ^ 20 ≤ Λ)
    (hN : N ≤ 10 ^ 5 * r ^ 5) : N / (e ^ 2 / (24 * r ^ 2) * Λ) ≤ 1 / 4 := by
  have hr0 : 0 < r := by linarith
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  rw [div_le_iff₀ (by positivity)]
  have h11Impl : (10 : ℝ) ^ 44 ≤ r ^ 11 := by
    calc (10 : ℝ) ^ 44 = (10 ^ 4) ^ 11 := by norm_num
      _ ≤ r ^ 11 := pow_le_pow_left₀ (by norm_num) hr _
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
  have h3 : 10 ^ 5 * r ^ 5 ≤ r ^ 16 / 96 := by
    rw [le_div_iff₀ (by norm_num)]
    have : r ^ 16 = r ^ 5 * r ^ 11 := by ring
    rw [this]
    nlinarith [pow_pos hr0 5]
  linarith

theorem powLeLog_8 {G e : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) :
    10 ^ 4 ≤ G / e ∧ 1 ≤ e * (G / e) ∧ G ≤ (G / e) ^ 2 ∧ 20 * G * (1 + Real.log (G / e)) ≤ (G / e) ^ 2 ∧
      2000 * (G + 1) ≤ (G / e) ^ 2 ∧ 1 / (G / e) ^ 2 ≤ e ∧ 100 ≤ (G / e) ^ 2 := by
  have torsionPoints_2 : e * (G / e) = G := by field_simp
  set r := G / e
  have hr : 10 ^ 4 ≤ r := by
    have : 10 ^ 4 * e ≤ G := by linarith
    calc (10 : ℝ) ^ 4 = 10 ^ 4 * e / e := by field_simp
      _ ≤ G / e := div_le_div_of_nonneg_right this he.le
  have hr0 : 0 < r := by linarith
  have hOneLeMul_4 : G ≤ r / 100 := by
    have := mul_le_mul_of_nonneg_right he1 hr0.le
    linarith
  have hrrImpl : r ≤ r ^ 2 / 10 ^ 4 := by nlinarith only [hr, hr0]
  have hLogEqLogExp : Real.log r ≤ r := (Real.log_le_sub_one_of_pos hr0).trans (by linarith)
  have hLogEqLogNatCastNonneg_6 : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hR : 20 * G * (1 + Real.log r) ≤ 20 * (r / 100) * (2 * r) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨hr, by rw [torsionPoints_2]; linarith, by nlinarith only [hOneLeMul_4, hrrImpl, hr], by nlinarith only [hR, hr], ?_, ?_,
    by nlinarith only [hr]⟩
  · nlinarith only [hOneLeMul_4, hrrImpl, hr]
  · rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ e * r := by rw [torsionPoints_2]; linarith
    nlinarith only [this, hr]

theorem PairMemDomUpperData.addLeMatrix_2 {q hLogBound_2 : ℕ} [NeZero q] [NeZero hLogBound_2] {b a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q b)
    (lab_2 : w.AtTopMeasureCondition sc hLogBound_2 a) {Z X : MixedSampleSpace → ZMod q} {U₀ : MixedSampleSpace → ZMod hLogBound_2} (hZU : IsUniformLocal (pairVariables Z U₀)) (hX : IsUniformLocal X)
    {τ₀ : ℝ} (isSymmInProof_32 : τ₀ ≤ 1 / 4) (hAddDistinct : eventProbability (fun ω => lieLeNorm X ω ≠ lieLeNorm Z ω + lieLeNorm U₀ ω) ≤ τ₀) :
    rangeIoi sc.n b a - 1000 * √sc.T * (sc.e + binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      conePairing (J.Y X) (lab_2.Y U₀ ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) := by
  obtain ⟨hZu, hUuImpl, -⟩ := indepIff.1 hZU
  have hZImpl : Loc Z := hZu.1
  have hValueNonneg_50 : 0 ≤ τ₀ := (AbsSubLeExpectEqSumDivCardTheory.valueNonneg_6 _).trans hAddDistinct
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
  set z := lab_2.Y U₀ ⊞₂ entropyFiltration w.A.toGaussianGeometry Z with algebraMapInProof_189
  have hx2 : radius x ≤ 2 * hTMembership := J.filterLeB w hX
  have ha2Impl : radius (lab_2.Y U₀) ≤ 2 * hTMembership := lab_2.filterLeB w hUuImpl
  have hHZ : H Z ≤ sc.T := by
    rw [IsUniformLocal.H hZu, ZMod.card]
    exact J.hCardBound
  have hf : radius (entropyFiltration w.A.toGaussianGeometry Z) ≤ hTMembership := by
    rw [← Real.sqrt_sq (show 0 ≤ radius (entropyFiltration w.A.toGaussianGeometry Z) from dist_nonneg), radius_sq_entropyFiltration_eq_entropy hZImpl]
    exact Real.sqrt_le_sqrt hHZ
  have hz3 : radius z ≤ 3 * hTMembership := by
    have h := ZeroSmulMetricSpaceTheory.distBound (lab_2.Y U₀) (entropyFiltration w.A.toGaussianGeometry Z) 0 0
    rw [ZeroSmulMetricSpaceTheory.boxEqTop] at h
    show dist z 0 ≤ _
    unfold radius at ha2Impl hf
    linarith
  have hx0 : 0 ≤ radius x := dist_nonneg
  have hz0Impl : 0 ≤ radius z := dist_nonneg
  obtain ⟨hr, hHmarked, hGLePow, hSubalgebraEndMembership, hBf, hδ, hmarkedImpl⟩ := powLeLog_8 (by linarith : 100 ≤ sc.G) he he1
  have hHG : H Z ≤ sc.G ^ 2 := by nlinarith only [hHZ, hIndepGt, hT]
  obtain ⟨depGtSubring, hyf, hdfImpl, hMatrixGtDistinct⟩ := isRatLePrimes w.bGt hZImpl (σ := sc.G) (δ := sc.e) (by linarith) he
    (by linarith) hHG
  obtain ⟨maxMatrix, hya, hda⟩ := lab_2.approx U₀ hUuImpl
  have hΛ : ((sc.G / sc.e) ^ 2) ^ 10 ≤ sc.ω.Λ := by rw [← pow_mul]; exact sc.hPowBound
  obtain ⟨wz, hwz, distLab, hDepGtIdentity⟩ := isRatLeDist w.bGt sc.ω (S := (sc.G / sc.e) ^ 2) (δ := sc.e) hmarkedImpl hδ
    (by linarith) hGLePow hSubalgebraEndMembership hGLePow hBf hΛ hya hyf
  have hDistEqBy_11 : dist wz z ≤ 3 * sc.e := by
    have h := ZeroSmulMetricSpaceTheory.distBound maxMatrix depGtSubring (lab_2.Y U₀) (entropyFiltration w.A.toGaussianGeometry Z)
    linarith [dist_triangle wz (maxMatrix ⊞₂ depGtSubring) z]
  have hzAImpl : w.IsHomogeneousSubalgebraCondition z (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + sc.e)
      (sc.G + 2000 * (sc.G + 1) + 10 ^ 4 * (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + 1) *
        Real.log ((sc.G / sc.e) ^ 2)) (3 * sc.e) := ⟨wz, hwz, hDistEqBy_11⟩
  set ρ := sc.e * radius z + (7 * sc.e + 4 * φ) * (radius x + sc.e) with faInProof_2
  set Q := radius x ^ 2 + radius z ^ 2 - 2 * rangeIoi sc.n b a + 2 * ρ with hcposInProof_4
  have hN := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (J.names X hX) (lab_2.names U₀ hUuImpl)) hDepGtIdentity
  have hstepImpl : ∀ P ∈ sc.ω.S, ((∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), ZModCondition_2 sc.τ E (lieLeNorm X) →
      dist (w.A.reduceFiltration P x) (w.coneImpl P sc.n b E) ≤ sc.e) ∧ (∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), ZModCondition_2 sc.τ E (lieLeNorm U₀) →
      dist (w.A.reduceFiltration P (lab_2.Y U₀)) (w.coneImpl P sc.n a E) ≤ sc.e)) ∧
      (dist (w.A.reduceFiltration P wz) (w.A.reduceFiltration P maxMatrix ⊞₂ w.A.reduceFiltration P depGtSubring) ≤ sc.e ∧
        dist maxMatrix depGtSubring ≤ dist (w.A.reduceFiltration P maxMatrix) (w.A.reduceFiltration P depGtSubring) + sc.e) →
      dist (w.A.reduceFiltration P x) (w.A.reduceFiltration P z) ^ 2 ≤ Q := fun P hP h =>
    w.distLeLab J lab_2 hZU hX hValueNonneg_50 isSymmInProof_32 hAddDistinct hda hDistEqBy_11 hP h.1.1 h.1.2 h.2.1 (hMatrixGtDistinct P)
  have hN' : sc.ω.EvalGtNcardCondition (sc.e + sc.e + sc.e) fun P => dist (w.A.reduceFiltration P x) (w.A.reduceFiltration P z) ≤ √Q :=
    TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hN le_rfl fun P hP h => Real.le_sqrt_of_sq_le (hstepImpl P hP h)
  have hAevalGtElim : 0 ≤ Q := by
    obtain ⟨P, hP, hPQ⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists sc.ω hN (by linarith)
    have := hstepImpl P hP hPQ
    nlinarith [sq_nonneg (dist (w.A.reduceFiltration P x) (w.A.reduceFiltration P z))]
  set r := sc.G / sc.e with aevalCoeff_6
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r ^ 2 := by nlinarith only [hr]
  have hLogEqLogExp : Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos hr0
    push_cast
    linarith
  have hLogEqLogNatCastNonneg_6 : 0 ≤ Real.log (r ^ 2) := Real.log_nonneg hr1
  set subalgebraEnd_3 := 20 * sc.G * (1 + Real.log (sc.G / sc.e)) with subalgebraEndLog
  have hS : sc.G + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hS' : sc.G + subalgebraEnd_3 + sc.e + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hK : 0 < sc.e ^ 2 / (24 * r ^ 2) := by positivity
  have hinv : 1 / sc.e ≤ r := by rw [div_le_iff₀ he]; linarith
  have extInProof_19 : sc.G + (sc.G + 2000 * (sc.G + 1) + 10 ^ 4 * (sc.G + subalgebraEnd_3 + 1) * Real.log (r ^ 2)) +
      2000 * (3 * r ^ 2) * (2 * (3 * r ^ 2) / sc.e) ≤ 10 ^ 5 * r ^ 5 := by
    have h1 : 10 ^ 4 * (sc.G + subalgebraEnd_3 + 1) * Real.log (r ^ 2) ≤ 10 ^ 4 * (3 * r ^ 2) * (2 * r) :=
      mul_le_mul (by linarith) hLogEqLogExp hLogEqLogNatCastNonneg_6 (by positivity)
    have h2 : 2000 * (3 * r ^ 2) * (2 * (3 * r ^ 2) / sc.e) = 36000 * r ^ 4 * (1 / sc.e) := by
      field_simp
      ring
    have h3 : r ^ 4 * (1 / sc.e) ≤ r ^ 4 * r := mul_le_mul_of_nonneg_left hinv (by positivity)
    have h4 : r ^ 2 ≤ r ^ 5 / 10 ^ 12 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (10 : ℝ) ^ 12 ≤ r ^ 3 := by
        calc (10 : ℝ) ^ 12 = (10 ^ 4) ^ 3 := by norm_num
          _ ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num) hr _
      nlinarith only [this, hr1]
    have h5 : r ^ 3 ≤ r ^ 5 / 10 ^ 8 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (10 : ℝ) ^ 8 ≤ r ^ 2 := by
        calc (10 : ℝ) ^ 8 = (10 ^ 4) ^ 2 := by norm_num
          _ ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr _
      nlinarith only [this, pow_pos hr0 3]
    have h6Impl : 10 ^ 4 * (3 * r ^ 2) * (2 * r) = 60000 * r ^ 3 := by ring
    have h7 : r ^ 4 * r = r ^ 5 := by ring
    linarith
  have hPowIdentity_75 : r ^ 20 ≤ sc.ω.Λ := sc.hPowBound
  have hZeroLeLogHeight := powBoundInProof_922 he hr hHmarked hPowIdentity_75 extInProof_19
  have hd := w.distLeSqrt (J.approx X hX) hzAImpl he hS hS' hK sc.ω hN' (by linarith)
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
  linarith [hcposInProof_4, hDistLeLam, hexpImpl, hAddEquivIdentity, hρ, he2Impl, hAevalIffIdentity]

end ZeroFreeHalfPlane
