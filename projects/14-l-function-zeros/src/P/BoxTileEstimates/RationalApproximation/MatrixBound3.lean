module

public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
public import P.GaloisPrimeEstimates.ScaleParameters.ValCastOfLtReal
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.ScaleParameters.ResDistSmul
public import P.GaloisPrimeEstimates.ScaleParameters.TotalDegree
public import P.GaloisPrimeEstimates.ScaleParameters.SpanLePow
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone
public import P.BoxTileEstimates.RationalApproximation.LogBound
public import P.BoxTileEstimates.RationalApproximation.DistLeMul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MatrixDimDimData.OneDivLeOneDivOfLeUnivEqEmptyTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable (w : ZeroFreeHalfPlane.PairMemDomUpperData) {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem matrixBound_149 {sc : UltrafilterTendstoAtTopRepData} {q : σ → ℕ} [∀ α, NeZero (q α)] {s : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AtTopMeasureCondition sc (q α) (s α)) {B : ∀ α, MixedSampleSpace → ZMod (q α)} (hB : IsUniformLocal fun ω α => B α ω)
    (hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / q α) ≤ sc.τ / 4)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) {Γ : Type} {V : MixedSampleSpace → Γ}
    (hV : Loc V) (hHV : H V ≤ sc.T) (x : w.A.M.F) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hP : sc.ω.EvalGtNcardCondition (1 / 4) fun P =>
      ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal (fun ω α => E α ω) →
        (∀ α, eventProbability (fun ω => E α ω ≠ submoduleInProof_2 _ (lieLeNorm (B α)) ω) ≤ sc.τ) →
        conePairing (w.A.reduceFiltration P x) (entropyFiltration (w.A.res P) V) ≤
          A * conePairing (boxSum Finset.univ fun α => w.coneImpl P sc.n (s α) (E α)) (entropyFiltration (w.A.res P) V) + δ) :
    conePairing x (entropyFiltration w.A.toGaussianGeometry V) ≤
      A * conePairing (w.spanUniv_2 J B) (entropyFiltration w.A.toGaussianGeometry V) + δ + 100 * A * sc.e * sc.T * Fintype.card σ := by
  classical
  set N := Fintype.card σ with denInProof_14
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have he : 0 < sc.e := sc.valuePos
  have hEBound : sc.e ≤ 1 / sc.T := sc.addLeLog
  have he1 : sc.e ≤ 1 / 100 := hEBound.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hG : 100 ≤ sc.G := hT.trans hIndepGt
  have hPowEqSqSqrt : √sc.T ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have hSqrtEqSqrtPos : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have hsTImpl : 1 ≤ √sc.T := by nlinarith only [hPowEqSqSqrt, hSqrtEqSqrtPos, hT]
  have hsq : √sc.T ≤ sc.T := by nlinarith only [hsTImpl, hSqrtEqSqrtPos, hPowEqSqSqrt]
  set f := entropyFiltration w.A.toGaussianGeometry V with eNNReal_17
  have hPowEqPowIdentity_4 : radius f ^ 2 = H V := radius_sq_entropyFiltration_eq_entropy hV
  have polyMemSymplecticGroup : 0 ≤ radius f := valueNonneg f
  have hnfImpl : radius f ≤ √sc.T := by nlinarith only [hPowEqPowIdentity_4, hHV, hPowEqSqSqrt, polyMemSymplecticGroup, hSqrtEqSqrtPos]
  have hdownImpl : ∀ (P : Nat.Primes) (a b : w.A.M.F), conePairing a b ≤ conePairing (w.A.reduceFiltration P a) (w.A.reduceFiltration P b) := by
    intro P a b
    have h1 := integrableOnEqIoi a b
    have h2 := integrableOnEqIoi (w.A.reduceFiltration P a) (w.A.reduceFiltration P b)
    rw [ArithmeticGaussianGeometry.resIdentity_3, ArithmeticGaussianGeometry.resIdentity_3] at h2
    have h3 := w.distBound_9 P a b
    have h4 := dist_nonneg (x := w.A.reduceFiltration P a) (y := w.A.reduceFiltration P b)
    nlinarith
  have expIdentityBound : ∀ P ∈ sc.ω.S, ∃ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal (fun ω α => E α ω) ∧
      ∀ α, eventProbability (fun ω => E α ω ≠ submoduleInProof_2 _ (lieLeNorm (B α)) ω) ≤ sc.τ := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
    have hP0 : (0 : ℝ) ≤ P := by positivity
    have hSumMemRange : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ hP0 hPY _
    have hY0Impl : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) hSumMemRange
    have hle : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.τ * q α := fun α => by
      have := (J α).hat
      linarith
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
      have h1 := hle α
      have hq0Impl : (0 : ℝ) ≤ q α := Nat.cast_nonneg _
      have inlInProof_57 := sc.valuePos_2
      have hτ1 : sc.τ ≤ 1 := by
        have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le (by linarith)
        have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        exact sc.hPowBound_2.trans (pow_le_one₀ h0 h1)
      have h2 : sc.τ * q α ≤ q α := by nlinarith
      have h3 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ q α := h1.trans h2
      exact_mod_cast h3
    obtain ⟨E, squarefreeInProof_10, hOneLeMul_5⟩ := zModLePow_2 hB hm
    refine ⟨E, squarefreeInProof_10, fun α => (hOneLeMul_5 α).trans ?_⟩
    have hq0Impl : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    rw [div_le_iff₀ hq0Impl]
    exact hle α
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have hSpanUnivIdentity_2 : w.spanUniv_2 J B = 0 := by
      unfold PairMemDomUpperData.spanUniv_2 boxSum
      simp [Finset.univ_eq_empty]
    obtain ⟨P, errInProof_14, logHeightInProof_11⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists sc.ω hP (by norm_num)
    obtain ⟨E, squarefreeInProof_10, hOneLeMul_5⟩ := expIdentityBound P errInProof_14
    have hC0Impl : (boxSum Finset.univ fun α => w.coneImpl P sc.n (s α) (E α)) = 0 := by
      unfold boxSum
      simp [Finset.univ_eq_empty]
    have h1 := logHeightInProof_11 E squarefreeInProof_10 hOneLeMul_5
    rw [hC0Impl] at h1
    have h2 : conePairing (0 : (w.A.res P).M.F) (entropyFiltration (w.A.res P) V) = 0 := by simp
    have h3 : conePairing (0 : w.A.M.F) f = 0 := by simp
    have h4 : conePairing x f ≤ conePairing (w.A.reduceFiltration P x) (entropyFiltration (w.A.res P) V) := by
      rw [← resIdentity_4 P hV]
      exact hdownImpl P x f
    have inlInr : (N : ℝ) = 0 := by simp [denInProof_14, Fintype.card_eq_zero]
    rw [hSpanUnivIdentity_2, h3, inlInr]
    rw [h2] at h1
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos
  have hMulEqLeMulOfOneLeLeft_5 : sc.e ≤ N * sc.e := le_mul_of_one_le_left he.le hN1
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by
    have h1 : (N : ℝ) * sc.e ≤ N * (1 / sc.T) := mul_le_mul_of_nonneg_left hEBound (by positivity)
    have h2 : (N : ℝ) * (1 / sc.T) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hMulBound_25 : 10 * (N : ℝ) ≤ sc.G := hN.trans hIndepGt
  have hCells : ∀ α, IsUniformLocal (B α) := volumeIco hB
  obtain ⟨hSpanUnivIdentity, hcomm⟩ := w.spanGtDist Finset.univ (N := N) le_rfl Fintype.card_pos
    (fun α => (J α).Y (B α)) (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e / 4)
    (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (hCells α)) (fun α _ => (J α).approx _ (hCells α))
    (fun _ _ => le_rfl) (by linarith) (by linarith) he (by linarith) (by positivity) rfl
    (logBound_53 hG he he1 hN1 hMulBound_25 sc.hPowBound)
  simp only [one_smul] at hSpanUnivIdentity hcomm
  obtain ⟨Bp, hBLtP⟩ : ∃ b : ℝ, b = (N : ℝ) * sc.G + 2000 * N * (N * (sc.G + 2)) *
      Real.log (2 * (N * (sc.G + 2)) / sc.e) := ⟨_, rfl⟩
  have hArtinLSeriesIdentity_3 : w.IsHomogeneousSubalgebraCondition (w.spanUniv_2 J B) (2 * (N * (sc.G + 2))) Bp (20 * N * sc.e) := by
    rw [hBLtP]
    exact hSpanUnivIdentity
  obtain ⟨FInProof, hBf⟩ : ∃ b : ℝ, b = 2000 * (√sc.T + 1) := ⟨_, rfl⟩
  have hf : w.IsHomogeneousSubalgebraCondition f (10 * √sc.T ^ 2 / sc.e) FInProof sc.e := by
    rw [hBf]
    exact algebraMapInProof_9 w hV hsTImpl he (by linarith) (by rw [hPowEqSqSqrt]; exact hHV)
  have hSpanUnivEqBy_2 : radius (w.spanUniv_2 J B) ≤ 2 * N * √sc.T := by
    have h1 := ZeroFreeHalfPlane.SqrtLeLeftSqrtNonnegTheory.spanLeCard_3 Finset.univ fun α => (J α).Y (B α)
    have h2 : ∑ α ∈ Finset.univ, radius ((J α).Y (B α)) ≤ ∑ _α ∈ Finset.univ, 2 * √sc.T :=
      Finset.sum_le_sum fun α _ => (J α).filterLeB w (hCells α)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← denInProof_14] at h2
    have h3 : radius (w.spanUniv_2 J B) = radius (boxSum Finset.univ fun α => (J α).Y (B α)) := rfl
    linarith
  obtain ⟨u, starProjectionInProof⟩ : ∃ u, u = sc.G / sc.e := ⟨_, rfl⟩
  have maxInProof_112 : u * sc.e = sc.G := by rw [starProjectionInProof, div_mul_cancel₀ _ he.ne']
  have hu : 10 ^ 4 ≤ u := by rw [starProjectionInProof, le_div_iff₀ he]; linarith only [he1, hG]
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hΛ : u ^ 20 ≤ sc.ω.Λ := by rw [starProjectionInProof]; exact sc.hPowBound
  have hIdealIdentityNotMem : 100 * sc.G ≤ u := by nlinarith [maxInProof_112, he1, hu0]
  have hu2 : 10 ^ 8 ≤ u ^ 2 := by nlinarith [hu]
  have hAddEqBy_70 : (N : ℝ) * (sc.G + 2) ≤ sc.G * sc.G := by
    have h1 := mul_le_mul (show (N : ℝ) ≤ sc.G / 10 by linarith) (show sc.G + 2 ≤ 2 * sc.G by linarith)
      (by linarith) (by linarith)
    have h2 := mul_self_nonneg sc.G
    linarith
  have hPowEqBy_252 : sc.G * sc.G ≤ u ^ 2 := by
    have hAlgebraMapLocalization : sc.G ≤ u := by linarith
    have h1 := mul_le_mul hAlgebraMapLocalization hAlgebraMapLocalization (by linarith) (by linarith)
    nlinarith only [h1]
  have hCsubN : (N : ℝ) * (sc.G + 2) ≤ u ^ 2 := hAddEqBy_70.trans hPowEqBy_252
  obtain ⟨submoduleAddSubmonoid, hSp⟩ : ∃ S : ℝ, S = 3 * u ^ 2 := ⟨_, rfl⟩
  obtain ⟨hDivPosDivMulCancel, integerInProof_21⟩ : ∃ d : ℝ, d = sc.e / 100 := ⟨_, rfl⟩
  have hMvPolynomialDistinct_7 : 0 < hDivPosDivMulCancel := by rw [integerInProof_21]; positivity
  have hS1 : 2 * (N * (sc.G + 2)) + 2 * hDivPosDivMulCancel ≤ submoduleAddSubmonoid := by rw [hSp, integerInProof_21]; linarith
  have hSubalgebraEndMembership : 10 * √sc.T ^ 2 / sc.e ≤ 10 * u := by
    rw [hPowEqSqSqrt, starProjectionInProof, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hIndepGt he.le) (by norm_num)
  have hS2 : 10 * √sc.T ^ 2 / sc.e + 2 * hDivPosDivMulCancel ≤ submoduleAddSubmonoid := by
    have h1 := mul_le_mul_of_nonneg_left hu hu0.le
    have h2 : u * u = u ^ 2 := by ring
    rw [hSp, integerInProof_21]; linarith
  obtain ⟨y, z, hy, hz, -, -, -, hrp⟩ := w.cardPos_3 hArtinLSeriesIdentity_3 hf hMvPolynomialDistinct_7 hS1 hS2
  obtain ⟨K, derivInProof_4⟩ : ∃ K : ℝ, K = sc.e / (8 * submoduleAddSubmonoid) := ⟨_, rfl⟩
  have hPop_2 : 0 < submoduleAddSubmonoid := by rw [hSp]; positivity
  have hK : 0 < K := by rw [derivInProof_4]; positivity
  have hMulEqFieldSimp_11 : 8 * submoduleAddSubmonoid * K = sc.e := by rw [derivInProof_4]; field_simp
  have hSmoothHypersurfacesEqIdx : (Bp + FInProof + 2000 * submoduleAddSubmonoid * (2 * submoduleAddSubmonoid / hDivPosDivMulCancel)) / (K * sc.ω.Λ) ≤ 1 / 10 := by
    have hpos : 0 < 2 * (N * (sc.G + 2)) / sc.e := by positivity
    have differentiableOnEqExp := Real.log_le_sub_one_of_pos hpos
    have hLogNonneg : 0 ≤ Real.log (2 * (N * (sc.G + 2)) / sc.e) :=
      Real.log_nonneg (by
        have h1 := mul_le_mul hN1 hG (by norm_num) (by linarith)
        rw [le_div_iff₀ he]; linarith)
    have hPowIdentity_213 : u ^ 3 * sc.e = u ^ 2 * sc.G := by rw [← maxInProof_112]; ring
    have hA : 2 * (N * (sc.G + 2)) / sc.e ≤ 2 * u ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hG (sq_nonneg u)
      rw [div_le_iff₀ he]; linarith
    have hNu : (N : ℝ) ≤ u := by linarith
    have hB1 : 2000 * N * (N * (sc.G + 2)) * Real.log (2 * (N * (sc.G + 2)) / sc.e) ≤
        2000 * u * u ^ 2 * (2 * u ^ 3) := by
      have a1 : 2000 * (N : ℝ) ≤ 2000 * u := by linarith
      have a2 : 2000 * (N : ℝ) * (N * (sc.G + 2)) ≤ 2000 * u * u ^ 2 :=
        mul_le_mul a1 hCsubN (by positivity) (by positivity)
      exact mul_le_mul a2 (by linarith) hLogNonneg (by positivity)
    have hB2 : (N : ℝ) * sc.G ≤ u ^ 2 := by
      have h0 : (0 : ℝ) ≤ N := by positivity
      linarith
    have hPowEqBy_244 : Bp ≤ u ^ 2 + 4000 * u ^ 6 := by
      rw [hBLtP]
      have : 2000 * u * u ^ 2 * (2 * u ^ 3) = 4000 * u ^ 6 := by ring
      linarith
    have hAevalIdentity_27 : FInProof ≤ 4000 * u := by rw [hBf]; linarith
    have hq3 : 2 * submoduleAddSubmonoid / hDivPosDivMulCancel ≤ 600 * u ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hG (sq_nonneg u)
      rw [div_le_iff₀ hMvPolynomialDistinct_7, hSp, integerInProof_21]; linarith
    have frameInProof_2 : 2000 * submoduleAddSubmonoid * (2 * submoduleAddSubmonoid / hDivPosDivMulCancel) ≤ 3600000 * u ^ 5 := by
      have := mul_le_mul_of_nonneg_left hq3 (by positivity : (0 : ℝ) ≤ 2000 * submoduleAddSubmonoid)
      have e5 : 2000 * (3 * u ^ 2) * (600 * u ^ 3) = 3600000 * u ^ 5 := by ring
      rw [hSp] at this ⊢
      linarith
    have hp2 : u ^ 2 ≤ u ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hp1 : u ^ 1 ≤ u ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hPBound : u ^ 5 ≤ u ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [pow_one] at hp1
    have hHs : Bp + FInProof + 2000 * submoduleAddSubmonoid * (2 * submoduleAddSubmonoid / hDivPosDivMulCancel) ≤ 10 ^ 7 * u ^ 6 := by linarith
    have hMulEqLtOfLtOfLe : K * u ^ 20 ≤ K * sc.ω.Λ := mul_le_mul_of_nonneg_left hΛ hK.le
    have hPowIdentity_171 : K * u ^ 20 = sc.G * u ^ 17 / 24 := by
      rw [derivInProof_4, hSp, ← maxInProof_112]; field_simp; ring
    have hAlgebraMapEqMapPow_4 : 10 ^ 8 ≤ u ^ 11 := by
      have := pow_le_pow_left₀ (by norm_num) hu 11
      norm_num at this
      linarith
    have h6Impl : 0 ≤ u ^ 6 := by positivity
    have depInProof_132 : u ^ 6 * 10 ^ 8 ≤ u ^ 17 := by
      have := mul_le_mul_of_nonneg_left hAlgebraMapEqMapPow_4 h6Impl
      have hCardEqAddMem : u ^ 6 * u ^ 11 = u ^ 17 := by ring
      linarith
    have hPowEqMulLeMulOfNonnegRight_2 : 100 * u ^ 17 ≤ sc.G * u ^ 17 := mul_le_mul_of_nonneg_right hG (by positivity)
    rw [div_le_iff₀ (mul_pos hK (lt_of_lt_of_le (by positivity) hΛ))]
    linarith
  have hCardEqStep : sc.ω.EvalGtNcardCondition (∑ _α ∈ Finset.univ, sc.e) fun P => ∀ α ∈ Finset.univ,
      ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), ZModCondition_2 sc.τ E (lieLeNorm (B α)) →
        dist (w.A.reduceFiltration P ((J α).Y (B α))) (w.coneImpl P sc.n (s α) E) ≤ sc.e :=
    TotalDegreeRegularCondition.inductionOnEmptyMem sc.ω Finset.univ (fun _ => sc.e)
      (fun α P => ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), ZModCondition_2 sc.τ E (lieLeNorm (B α)) →
        dist (w.A.reduceFiltration P ((J α).Y (B α))) (w.coneImpl P sc.n (s α) E) ≤ sc.e)
      fun α _ => (J α).names (B α) (hCells α)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← denInProof_14] at hCardEqStep
  have hallImpl := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hP hCardEqStep) hcomm)
    (TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (hrp sc.ω K hK) hSmoothHypersurfacesEqIdx fun _ _ h => h)
  obtain ⟨P, errInProof_14, ⟨⟨logHeightInProof_11, hSumMemRange⟩, hPc⟩, hNatDegreeLeN⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists sc.ω hallImpl (by linarith)
  obtain ⟨E, squarefreeInProof_10, hOneLeMul_5⟩ := expIdentityBound P errInProof_14
  set mvPolynomialPowerSeries := entropyFiltration (w.A.res P) V with resInProof_28
  have hrf : w.A.reduceFiltration P f = mvPolynomialPowerSeries := resIdentity_4 P hV
  have hResIdentity_9 : radius mvPolynomialPowerSeries = radius f := by rw [← hrf, ArithmeticGaussianGeometry.resIdentity_3]
  set pop := w.spanUniv_2 J B with popSpanUniv
  set C := boxSum Finset.univ fun α => w.coneImpl P sc.n (s α) (E α) with hvalidInProof
  set subringInProof_71 := boxSum Finset.univ fun α => w.A.reduceFiltration P ((J α).Y (B α)) with subringCard_8
  have s1 : conePairing x f ≤ conePairing (w.A.reduceFiltration P x) mvPolynomialPowerSeries := by rw [← hrf]; exact hdownImpl P x f
  have s2 : conePairing (w.A.reduceFiltration P x) mvPolynomialPowerSeries ≤ A * conePairing C mvPolynomialPowerSeries + δ := logHeightInProof_11 E squarefreeInProof_10 hOneLeMul_5
  have subfieldInvFun : dist C subringInProof_71 ≤ N * sc.e := by
    have h1 := ArtinLSeries.LeDivSelfDistTriangleRightTheory.distBound_60 Finset.univ
      (fun α => w.coneImpl P sc.n (s α) (E α)) (fun α => w.A.reduceFiltration P ((J α).Y (B α)))
    have h2 : ∑ α ∈ Finset.univ, dist (w.coneImpl P sc.n (s α) (E α)) (w.A.reduceFiltration P ((J α).Y (B α))) ≤
        ∑ _α ∈ Finset.univ, sc.e := Finset.sum_le_sum fun α hα => by
      rw [dist_comm]
      exact hSumMemRange α hα (E α) ⟨volumeIco squarefreeInProof_10 α, hOneLeMul_5 α⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← denInProof_14] at h2
    linarith only [h1, h2]
  have arithmeticCondition_166 : dist subringInProof_71 (w.A.reduceFiltration P pop) ≤ 20 * N * sc.e + sc.e / 4 := by
    rw [dist_comm]; exact hPc
  have hMvPolynomialIdentity_5 : dist C (w.A.reduceFiltration P pop) ≤ 22 * (N * sc.e) := by
    refine (dist_triangle C subringInProof_71 (w.A.reduceFiltration P pop)).trans ((add_le_add subfieldInvFun arithmeticCondition_166).trans ?_)
    linarith only [hMulEqLeMulOfOneLeLeft_5, he]
  have s3Impl : conePairing C mvPolynomialPowerSeries ≤ conePairing (w.A.reduceFiltration P pop) mvPolynomialPowerSeries + radius mvPolynomialPowerSeries * dist C (w.A.reduceFiltration P pop) := by
    have h1 := matrixLeDist mvPolynomialPowerSeries C (w.A.reduceFiltration P pop)
    rw [matrixIdentity mvPolynomialPowerSeries, matrixIdentity mvPolynomialPowerSeries] at h1
    exact sub_le_iff_le_add'.mp h1
  have hd := hNatDegreeLeN.2
  rw [hMulEqFieldSimp_11] at hd
  have u1 : conePairing (w.A.reduceFiltration P pop) mvPolynomialPowerSeries ≤
      conePairing (w.A.reduceFiltration P y) mvPolynomialPowerSeries + radius mvPolynomialPowerSeries * dist (w.A.reduceFiltration P pop) (w.A.reduceFiltration P y) := by
    have h1 := matrixLeDist mvPolynomialPowerSeries (w.A.reduceFiltration P pop) (w.A.reduceFiltration P y)
    rw [matrixIdentity mvPolynomialPowerSeries, matrixIdentity mvPolynomialPowerSeries] at h1
    exact sub_le_iff_le_add'.mp h1
  have primrecGtUnpair : conePairing (w.A.reduceFiltration P y) mvPolynomialPowerSeries ≤
      conePairing (w.A.reduceFiltration P y) (w.A.reduceFiltration P z) + radius (w.A.reduceFiltration P y) * dist mvPolynomialPowerSeries (w.A.reduceFiltration P z) := by
    have h1 := matrixLeDist (w.A.reduceFiltration P y) mvPolynomialPowerSeries (w.A.reduceFiltration P z)
    exact sub_le_iff_le_add'.mp h1
  have wittVector : conePairing (w.A.reduceFiltration P y) (w.A.reduceFiltration P z) ≤ conePairing y z + sc.e / 2 := by
    have h1 := integrableOnEqIoi y z
    have h2 := integrableOnEqIoi (w.A.reduceFiltration P y) (w.A.reduceFiltration P z)
    rw [ArithmeticGaussianGeometry.resIdentity_3, ArithmeticGaussianGeometry.resIdentity_3] at h2
    linarith only [h1, h2, hd]
  have u4 : conePairing y z ≤ conePairing pop z + radius z * dist y pop := by
    have h1 := matrixLeDist z y pop
    rw [matrixIdentity z, matrixIdentity z] at h1
    exact sub_le_iff_le_add'.mp h1
  have hNLeT_2 : conePairing pop z ≤ conePairing pop f + radius pop * dist z f := by
    have h1 := matrixLeDist pop z f
    exact sub_le_iff_le_add'.mp h1
  have cardInProof_125 : (N : ℝ) ≤ N * sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
  have hMulEqBy_68 : (N : ℝ) * sc.e ≤ N / 100 := by
    have := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ N)
    linarith only [this]
  have hSubMemPow : dist y pop ≤ 21 * (N * sc.e) := by rw [integerInProof_21] at hy; exact hy.trans (by linarith only [hMulEqLeMulOfOneLeLeft_5, he])
  have hε2 : dist z f ≤ 2 * sc.e := by rw [integerInProof_21] at hz; exact hz.trans (by linarith only [he])
  have hb1 : dist (w.A.reduceFiltration P pop) (w.A.reduceFiltration P y) ≤ 21 * (N * sc.e) := by
    rw [dist_comm]; exact (w.distBound_9 P y pop).trans hSubMemPow
  have hb2 : dist mvPolynomialPowerSeries (w.A.reduceFiltration P z) ≤ 2 * sc.e := by
    rw [← hrf]; exact (w.distBound_9 P f z).trans (by rw [dist_comm]; exact hε2)
  have hPopEqBy : radius pop ≤ 2 * N * sc.T := by
    have : 2 * (N : ℝ) * √sc.T ≤ 2 * N * sc.T := mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith only [this, hSpanUnivEqBy_2]
  have hny : radius (w.A.reduceFiltration P y) ≤ 3 * N * sc.T := by
    rw [ArithmeticGaussianGeometry.resIdentity_3]
    have h1 := dist_triangle y pop 0
    have h2 : radius y = dist y 0 := rfl
    have h3 : radius pop = dist pop 0 := rfl
    linarith only [h1, h2, h3, hPopEqBy, hSubMemPow, hMulEqBy_68, cardInProof_125, hN1]
  have hnz : radius z ≤ 2 * sc.T := by
    have h1 := dist_triangle z f 0
    have h2 : radius z = dist z 0 := rfl
    have h3 : radius f = dist f 0 := rfl
    linarith only [h1, h2, h3, hnfImpl, hε2, hsq, he1, hT]
  have hPop : radius mvPolynomialPowerSeries ≤ sc.T := by rw [hResIdentity_9]; linarith only [hnfImpl, hsq]
  have hT0Impl : 0 ≤ sc.T := by linarith only [hT]
  have colIdentityMemValuationSubring : radius mvPolynomialPowerSeries * dist C (w.A.reduceFiltration P pop) ≤ 22 * (N * sc.e * sc.T) := by
    have := mul_le_mul hPop hMvPolynomialIdentity_5 dist_nonneg hT0Impl
    linarith only [this]
  have BinaryPolynomialImpl : radius mvPolynomialPowerSeries * dist (w.A.reduceFiltration P pop) (w.A.reduceFiltration P y) ≤ 21 * (N * sc.e * sc.T) := by
    have := mul_le_mul hPop hb1 dist_nonneg hT0Impl
    linarith only [this]
  have subIff : radius (w.A.reduceFiltration P y) * dist mvPolynomialPowerSeries (w.A.reduceFiltration P z) ≤ 6 * (N * sc.e * sc.T) := by
    have := mul_le_mul hny hb2 dist_nonneg (by positivity)
    linarith only [this]
  have ModelSpecCondition : radius z * dist y pop ≤ 42 * (N * sc.e * sc.T) := by
    have := mul_le_mul hnz hSubMemPow dist_nonneg (by positivity)
    linarith only [this]
  have ModelSpecCondition_2 : radius pop * dist z f ≤ 4 * (N * sc.e * sc.T) := by
    have := mul_le_mul hPopEqBy hε2 dist_nonneg (by positivity)
    linarith only [this]
  have AlgebraicNumbersSubgroupCondition : sc.e / 2 ≤ N * sc.e * sc.T := by
    have : N * sc.e ≤ N * sc.e * sc.T := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith only [this, hMulEqLeMulOfOneLeLeft_5, he]
  have hchain : conePairing C mvPolynomialPowerSeries ≤ conePairing pop f + 100 * (N * sc.e * sc.T) := by
    have h0 : 0 ≤ N * sc.e * sc.T := by positivity
    linarith only [s3Impl, u1, primrecGtUnpair, wittVector, u4, hNLeT_2, colIdentityMemValuationSubring, BinaryPolynomialImpl, subIff, ModelSpecCondition, ModelSpecCondition_2, AlgebraicNumbersSubgroupCondition, h0]
  have hA' := mul_le_mul_of_nonneg_left hchain hA
  linarith only [s1, s2, hA']

end ArtinLSeries.MatrixDimDimData.OneDivLeOneDivOfLeUnivEqEmptyTheory
