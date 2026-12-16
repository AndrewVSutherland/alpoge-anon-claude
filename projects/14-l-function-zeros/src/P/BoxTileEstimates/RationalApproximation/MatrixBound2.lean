module

public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
public import P.GaloisPrimeEstimates.ScaleParameters.ValCastOfLtReal
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.ScaleParameters.ResDistSmul
public import P.GaloisPrimeEstimates.ScaleParameters.DistLeAdd3
public import P.GaloisReductionEstimates.RationalBoxSums.MatrixBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MatrixDimDimData

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable (w : ZeroFreeHalfPlane.PairMemDomUpperData)

theorem matrixBound_14 (P : Nat.Primes) (a b : w.A.M.F) :
    conePairing a b ≤ conePairing (w.A.reduceFiltration P a) (w.A.reduceFiltration P b) := by
  have h1 := integrableOnEqIoi a b
  have h2 := integrableOnEqIoi (w.A.reduceFiltration P a) (w.A.reduceFiltration P b)
  rw [ArithmeticGaussianGeometry.resIdentity_3, ArithmeticGaussianGeometry.resIdentity_3] at h2
  have h3 := w.distBound_9 P a b
  have h4 := dist_nonneg (x := w.A.reduceFiltration P a) (y := w.A.reduceFiltration P b)
  nlinarith

theorem matrixBound_259 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {ξ η : ℕ → ℝ → ℝ≥0} (hξ : MeasurableCondition n ξ)
    (hη : MeasurableCondition n η) (hle : ∀ m μ, ξ m μ ≤ η m μ) {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E)
    {Γ : Type} {V : MixedSampleSpace → Γ} (hV : Loc V) :
    conePairing (w.coneImpl P n ξ E) (entropyFiltration (w.A.res P) V) ≤ conePairing (w.coneImpl P n η E) (entropyFiltration (w.A.res P) V) := by
  unfold PairMemDomUpperData.coneImpl
  rw [dif_pos h7, dif_pos h7, ← (w.core P).rangeStepEq hV, ((w.core P).isometryDistEqEq_2 _ _).1,
    ((w.core P).isometryDistEqEq_2 _ _).1]
  exact matrixBound_190 (w.sys P h7) hξ hη hle hE hV

theorem existsSubmoduleZMod_8 {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q a)
    {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), ZModCondition_2 sc.τ E (lieLeNorm X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := zModLePow (m := (P : ℕ) ^ sc.n) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have hSumMemRange : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 hPY _
  have prodMulDistribHprod := J.hat
  have hτ := sc.valuePos_2
  rw [div_le_iff₀ hq]
  have hY0Impl : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) hSumMemRange
  push_cast at hSumMemRange ⊢
  nlinarith

theorem matrixBound_165 {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {ξ η : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q ξ)
    (J' : w.AtTopMeasureCondition sc q η) (hle : ∀ m μ, ξ m μ ≤ η m μ) {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) {Γ : Type}
    {V : MixedSampleSpace → Γ} (hV : Loc V) (hHV : H V ≤ sc.T) :
    conePairing (J.Y X) (entropyFiltration w.A.toGaussianGeometry V) ≤ conePairing (J'.Y X) (entropyFiltration w.A.toGaussianGeometry V) + 1000 * sc.e * sc.T := by
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have he : 0 < sc.e := sc.valuePos
  have hEBound : sc.e ≤ 1 / sc.T := sc.addLeLog
  have he1 : sc.e ≤ 1 / 100 :=
    le_trans hEBound (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hG : 100 ≤ sc.G := le_trans hT hIndepGt
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.hPowBound
  obtain ⟨t, adicAbvAddLeMax_2⟩ : ∃ t, t = sc.G / sc.e := ⟨_, rfl⟩
  rw [← adicAbvAddLeMax_2] at hΛ
  have realInProof_49 : t * sc.e = sc.G := by rw [adicAbvAddLeMax_2, div_mul_cancel₀ _ he.ne']
  have ht : 10 ^ 4 ≤ t := by rw [adicAbvAddLeMax_2, le_div_iff₀ he]; linarith only [he1, hG]
  have evalRingHomInProof_6 : sc.G ≤ t := by
    rw [adicAbvAddLeMax_2, le_div_iff₀ he]
    have h1 := mul_le_mul_of_nonneg_left he1 (by linarith : (0 : ℝ) ≤ sc.G)
    linarith only [h1, hG]
  have ht0Impl : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have addBound_7 : t ≤ t ^ 3 := by
    have h1 : (1 : ℝ) ≤ t := by linarith
    nlinarith [mul_nonneg (mul_nonneg ht0Impl.le (sub_nonneg.2 h1)) (by linarith : (0 : ℝ) ≤ t + 1)]
  have hPowEqSqSqrt : √sc.T ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have hSqrtEqSqrtPos : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have hsTImpl : 1 ≤ √sc.T := by nlinarith only [hPowEqSqSqrt, hSqrtEqSqrtPos, hT]
  have hsq : √sc.T ≤ sc.T := by nlinarith only [hsTImpl, hSqrtEqSqrtPos, hPowEqSqSqrt]
  set f := entropyFiltration w.A.toGaussianGeometry V with eNNReal_17
  have hPowEqPowIdentity_4 : radius f ^ 2 = H V := radius_sq_entropyFiltration_eq_entropy hV
  have polyMemSymplecticGroup : 0 ≤ radius f := valueNonneg f
  have hnfImpl : radius f ≤ √sc.T := by nlinarith only [hPowEqPowIdentity_4, hHV, hPowEqSqSqrt, polyMemSymplecticGroup, hSqrtEqSqrtPos]
  have hf : w.IsHomogeneousSubalgebraCondition f (10 * √sc.T ^ 2 / sc.e) (2000 * (√sc.T + 1)) sc.e :=
    algebraMapInProof_9 w hV hsTImpl he (by linarith) (by rw [hPowEqSqSqrt]; exact hHV)
  have hx' : w.IsHomogeneousSubalgebraCondition (J'.Y X) sc.G sc.G sc.e := J'.approx X hX
  have hSqrtIdentity_3 : radius (J'.Y X) ≤ 2 * √sc.T := J'.filterLeB w hX
  obtain ⟨δ, mvPolynomialEval_50⟩ : ∃ δ, δ = sc.e / 100 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [mvPolynomialEval_50]; positivity
  have hS1 : sc.G + 2 * δ ≤ 12 * t := by rw [mvPolynomialEval_50]; linarith
  have tendstoFilter_6 : sc.T / sc.e ≤ t := by rw [adicAbvAddLeMax_2]; exact div_le_div_of_nonneg_right hIndepGt he.le
  have hS2 : 10 * √sc.T ^ 2 / sc.e + 2 * δ ≤ 12 * t := by
    have h10Impl : 10 * √sc.T ^ 2 / sc.e = 10 * (sc.T / sc.e) := by rw [hPowEqSqSqrt]; ring
    rw [h10Impl, mvPolynomialEval_50]; linarith
  obtain ⟨y, z, hy, hz, -, -, -, hm⟩ := w.cardPos_3 hx' hf hδ hS1 hS2
  obtain ⟨K, derivInProof_4⟩ : ∃ K, K = sc.e ^ 2 / (8 * (12 * t)) := ⟨_, rfl⟩
  have hK : 0 < K := by rw [derivInProof_4]; positivity
  have hSK : 8 * (12 * t) * K = sc.e ^ 2 := by rw [derivInProof_4]; field_simp
  have hq : 2 * (12 * t) / δ ≤ 2400 * t ^ 2 := by
    have h1 : 2400 * t ^ 2 * δ = 24 * t * sc.G := by rw [mvPolynomialEval_50, ← realInProof_49]; ring
    rw [div_le_iff₀ hδ, h1]; nlinarith only [ht0Impl, hG]
  have hH : sc.G + 2000 * (√sc.T + 1) + 2000 * (12 * t) * (2 * (12 * t) / δ) ≤ 10 ^ 8 * t ^ 3 := by
    have h1 : 2000 * (12 * t) * (2 * (12 * t) / δ) ≤ 2000 * (12 * t) * (2400 * t ^ 2) :=
      mul_le_mul_of_nonneg_left hq (by linarith)
    have h2 : 2000 * (12 * t) * (2400 * t ^ 2) = 57600000 * t ^ 3 := by ring
    linarith only [h1, h2, hsq, hIndepGt, evalRingHomInProof_6, addBound_7, ht0Impl, ht]
  have hAevalGt_2 : 1 ≤ K * t ^ 4 := by
    have h1 : K * t ^ 4 = sc.G ^ 2 * t / 96 := by rw [derivInProof_4, ← realInProof_49]; field_simp; ring
    have hG2Impl : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by nlinarith only [hG]
    rw [h1, le_div_iff₀ (by norm_num)]; nlinarith only [hG2Impl, ht]
  have hSmoothHypersurfacesEqIdx := mulBoundInProof_60 ht (by norm_num) hH hAevalGt_2 hΛ
  have hDepGtIdentity := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (J.names X hX) (J'.names X hX)) (hm sc.ω K hK)
  obtain ⟨P, hP, ⟨realInProof_56, hMulLeMulOfNonnegRightIdentity_32⟩, -, hd⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists sc.ω hDepGtIdentity (by linarith)
  rw [hSK] at hd
  obtain ⟨E, hE⟩ := existsSubmoduleZMod_8 w J hX hP
  have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
  set mvPolynomialPowerSeries := entropyFiltration (w.A.res P) V with resInProof_28
  have hrf : w.A.reduceFiltration P f = mvPolynomialPowerSeries := resIdentity_4 P hV
  have hResIdentity_9 : radius mvPolynomialPowerSeries = radius f := by rw [← hrf, ArithmeticGaussianGeometry.resIdentity_3]
  have hx := realInProof_56 E hE
  have hSupportMembership_4 := hMulLeMulOfNonnegRightIdentity_32 E hE
  have s1 : conePairing (J.Y X) f ≤ conePairing (w.A.reduceFiltration P (J.Y X)) mvPolynomialPowerSeries := by
    rw [← hrf]; exact matrixBound_14 w P _ _
  have s2 : conePairing (w.A.reduceFiltration P (J.Y X)) mvPolynomialPowerSeries ≤ conePairing (w.coneImpl P sc.n ξ E) mvPolynomialPowerSeries + radius mvPolynomialPowerSeries * sc.e := by
    have h1 := matrixLeDist mvPolynomialPowerSeries (w.A.reduceFiltration P (J.Y X)) (w.coneImpl P sc.n ξ E)
    rw [matrixIdentity mvPolynomialPowerSeries, matrixIdentity mvPolynomialPowerSeries] at h1
    have h2 := mul_le_mul_of_nonneg_left hx (valueNonneg mvPolynomialPowerSeries)
    linarith only [h1, h2]
  have s3Impl := matrixBound_259 w P h7 J.of_applyInProof J'.of_applyInProof hle hE.valuationIdentity_2 hV
  have s4Impl : conePairing (w.coneImpl P sc.n η E) mvPolynomialPowerSeries ≤ conePairing (w.A.reduceFiltration P (J'.Y X)) mvPolynomialPowerSeries + radius mvPolynomialPowerSeries * sc.e := by
    have h1 := matrixLeDist mvPolynomialPowerSeries (w.coneImpl P sc.n η E) (w.A.reduceFiltration P (J'.Y X))
    rw [matrixIdentity mvPolynomialPowerSeries, matrixIdentity mvPolynomialPowerSeries, dist_comm] at h1
    have h2 := mul_le_mul_of_nonneg_left hSupportMembership_4 (valueNonneg mvPolynomialPowerSeries)
    linarith only [h1, h2]
  have hryImpl : dist (w.A.reduceFiltration P y) (w.A.reduceFiltration P (J'.Y X)) ≤ sc.e + 2 * δ :=
    (w.distBound_9 P y _).trans hy
  have hDistLeE : dist (w.A.reduceFiltration P z) mvPolynomialPowerSeries ≤ sc.e + 2 * δ := by
    rw [← hrf]; exact (w.distBound_9 P z f).trans hz
  have hDistBound_21 : dist (w.A.reduceFiltration P y) (w.A.reduceFiltration P z) ≤
      dist (w.A.reduceFiltration P (J'.Y X)) mvPolynomialPowerSeries + 2 * (sc.e + 2 * δ) := by
    have h1 := dist_triangle4 (w.A.reduceFiltration P y) (w.A.reduceFiltration P (J'.Y X)) mvPolynomialPowerSeries (w.A.reduceFiltration P z)
    rw [dist_comm mvPolynomialPowerSeries] at h1
    linarith
  have hD0 : 0 ≤ dist (w.A.reduceFiltration P (J'.Y X)) mvPolynomialPowerSeries := dist_nonneg
  have hyz : dist y z ≤ dist (w.A.reduceFiltration P (J'.Y X)) mvPolynomialPowerSeries + 2 * (sc.e + 2 * δ) + sc.e := by
    have h0 : 0 ≤ dist y z := dist_nonneg
    have h1 : 0 ≤ dist (w.A.reduceFiltration P y) (w.A.reduceFiltration P z) := dist_nonneg
    have h2 : dist (w.A.reduceFiltration P y) (w.A.reduceFiltration P z) ^ 2 ≤
        (dist (w.A.reduceFiltration P (J'.Y X)) mvPolynomialPowerSeries + 2 * (sc.e + 2 * δ)) ^ 2 := pow_le_pow_left₀ h1 hDistBound_21 2
    have hc0 : 0 ≤ dist (w.A.reduceFiltration P (J'.Y X)) mvPolynomialPowerSeries + 2 * (sc.e + 2 * δ) := by linarith only [hD0, he, hδ]
    have hc : (dist (w.A.reduceFiltration P (J'.Y X)) mvPolynomialPowerSeries + 2 * (sc.e + 2 * δ)) ^ 2 + sc.e ^ 2 ≤
        (dist (w.A.reduceFiltration P (J'.Y X)) mvPolynomialPowerSeries + 2 * (sc.e + 2 * δ) + sc.e) ^ 2 := by
      nlinarith only [mul_nonneg hc0 he.le]
    have h3 : dist y z ^ 2 ≤ (dist (w.A.reduceFiltration P (J'.Y X)) mvPolynomialPowerSeries + 2 * (sc.e + 2 * δ) + sc.e) ^ 2 := by
      linarith only [hd, h2, hc]
    nlinarith only [h3, h0, hc0, he]
  have hdx : dist (J'.Y X) f ≤ dist (w.A.reduceFiltration P (J'.Y X)) mvPolynomialPowerSeries + 6 * sc.e := by
    have h1 := dist_triangle4 (J'.Y X) y z f
    rw [dist_comm (J'.Y X) y] at h1
    rw [mvPolynomialEval_50] at hy hz hyz
    linarith only [h1, hy, hz, hyz, he]
  have hDd : dist (w.A.reduceFiltration P (J'.Y X)) mvPolynomialPowerSeries ≤ dist (J'.Y X) f := by
    rw [← hrf]; exact w.distBound_9 P _ _
  have hdn : dist (J'.Y X) f ≤ 3 * √sc.T := by
    have h1 := dist_triangle (J'.Y X) 0 f
    have h2 : radius (J'.Y X) = dist (J'.Y X) 0 := rfl
    have h3 : radius f = dist f 0 := rfl
    rw [dist_comm 0 f] at h1
    linarith only [h1, h2, h3, hSqrtIdentity_3, hnfImpl]
  have hI1 : 2 * conePairing (w.A.reduceFiltration P (J'.Y X)) mvPolynomialPowerSeries =
      radius (J'.Y X) ^ 2 + radius f ^ 2 - dist (w.A.reduceFiltration P (J'.Y X)) mvPolynomialPowerSeries ^ 2 := by
    have h1 := integrableOnEqIoi (w.A.reduceFiltration P (J'.Y X)) mvPolynomialPowerSeries
    rw [ArithmeticGaussianGeometry.resIdentity_3, hResIdentity_9] at h1
    linarith
  have hI2 : 2 * conePairing (J'.Y X) f = radius (J'.Y X) ^ 2 + radius f ^ 2 - dist (J'.Y X) f ^ 2 := by
    have h1 := integrableOnEqIoi (J'.Y X) f
    linarith
  have hprodImpl : (dist (J'.Y X) f - dist (w.A.reduceFiltration P (J'.Y X)) mvPolynomialPowerSeries) *
      (dist (J'.Y X) f + dist (w.A.reduceFiltration P (J'.Y X)) mvPolynomialPowerSeries) ≤ 6 * sc.e * (6 * √sc.T) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hDistRes : (dist (J'.Y X) f - dist (w.A.reduceFiltration P (J'.Y X)) mvPolynomialPowerSeries) *
      (dist (J'.Y X) f + dist (w.A.reduceFiltration P (J'.Y X)) mvPolynomialPowerSeries) =
        dist (J'.Y X) f ^ 2 - dist (w.A.reduceFiltration P (J'.Y X)) mvPolynomialPowerSeries ^ 2 := by ring
  have cardGt : conePairing (w.A.reduceFiltration P (J'.Y X)) mvPolynomialPowerSeries ≤ conePairing (J'.Y X) f + 18 * sc.e * √sc.T := by
    linarith only [hI1, hI2, hprodImpl, hDistRes]
  have hfe : radius mvPolynomialPowerSeries * sc.e ≤ √sc.T * sc.e := by rw [hResIdentity_9]; exact mul_le_mul_of_nonneg_right hnfImpl he.le
  have hTe : √sc.T * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hsq he.le
  have hMulEqMulNonneg_39 : 0 ≤ sc.T * sc.e := mul_nonneg (by linarith) he.le
  linarith only [s1, s2, s3Impl, s4Impl, cardGt, hfe, hTe, hMulEqMulNonneg_39]

end ArtinLSeries.MatrixDimDimData
