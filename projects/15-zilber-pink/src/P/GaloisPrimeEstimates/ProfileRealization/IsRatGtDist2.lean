module
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.GaloisPrimeEstimates.ProfileRealization.IsRatLePrimes
public import P.GaloisPrimeEstimates.ProfileRealization.IsRatLeDist
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem polynomialIdentityIdentity_34 (w : PairMemDomUpperData L) (P : Nat.Primes) (c : ℝ≥0) (y : w.W.M.F) :
    w.polynomialIdentity P (c • y) = c • w.polynomialIdentity P y := by
  unfold PairMemDomUpperData.polynomialIdentity
  split_ifs with hP
  · exact DepSubalgebraEndDegreeDepData.resIdentity _ c y
  · simp

private theorem oneLePow_10 {S G : ℝ} (hS : 100 ≤ S) (hG : S ^ 9 ≤ G) :
    1 ≤ G ∧ 1000 * S ^ 3 ≤ G ^ 2 ∧ 2 * S ^ 3 ≤ G ^ 2 ∧ 3 * G + 4 * 10 ^ 5 * S ^ 5 ≤ G ^ 2 := by
  have hS1 : 1 ≤ S := by linarith
  have hMulLeMulOfNonnegLeftIdentity_5 : S ^ 5 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have pointsInProof_15 : S ^ 3 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have h6Impl : (10 : ℝ) ^ 6 ≤ S ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 3
    norm_num at this ⊢
    linarith
  have hG1Impl : 1 ≤ G := by linarith
  have liftInProof_38 : 10 ^ 6 * G ≤ G ^ 2 := by nlinarith
  refine ⟨hG1Impl, by linarith, by linarith, by linarith⟩

private theorem logNonneg_30 {S c : ℝ} (hS : 100 ≤ S) (hc0 : 0 ≤ c) :
    0 ≤ 20 * S * (1 + Real.log (S / S⁻¹ ^ 10)) ∧ S * (20 * S * (1 + Real.log (S / S⁻¹ ^ 10))) ≤ 240 * S ^ 3 ∧
      0 ≤ c * (S + 1) ∧ S * (c * (S + 1)) ≤ 2 * c * S ^ 2 := by
  have hS0 : 0 < S := by linarith
  have he : S / S⁻¹ ^ 10 = S ^ 11 := by field_simp
  have hl : Real.log (S / S⁻¹ ^ 10) = 11 * Real.log S := by rw [he, Real.log_pow]; norm_num
  have hAlgebraMapNeZero : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hl1Impl : Real.log S ≤ S := by linarith [Real.log_le_sub_one_of_pos hS0]
  rw [hl]
  have extInProof_4 : S ≤ S ^ 2 := by nlinarith
  refine ⟨by positivity, ?_, by positivity, by nlinarith [mul_le_mul_of_nonneg_left extInProof_4 hc0]⟩
  have : 1 + 11 * Real.log S ≤ 12 * S := by linarith
  have memComplSingletonIff : 0 ≤ 20 * S * S := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this memComplSingletonIff]

private theorem isRatLeMul (w : PairMemDomUpperData L) {a : w.W.M.F} {R mvPolynomialInProof_1023 S δ : ℝ} (ha : w.IsRat a R mvPolynomialInProof_1023) (hR : 0 ≤ R)
    (coeffInProof_57 : 0 ≤ mvPolynomialInProof_1023) {v : ∀ P : Nat.Primes, (w.A.res P).M.F} (hvImpl : ∀ P ∈ w.submoduleAddSubmonoid, dist (w.polynomialIdentity P a) (v P) ≤ δ)
    {c : ℝ≥0} (hc : (c : ℝ) ≤ S) :
    w.IsRat (c • a) (S * R) (S * mvPolynomialInProof_1023) ∧ ∀ P ∈ w.submoduleAddSubmonoid, dist (w.polynomialIdentity P (c • a)) (c • v P) ≤ S * δ := by
  refine ⟨(ha.smul c).mono (mul_le_mul_of_nonneg_right hc hR) (mul_le_mul_of_nonneg_right hc coeffInProof_57),
    fun P hP => ?_⟩
  rw [polynomialIdentityIdentity_34, RadialMetricAction.distIdentity]
  exact mul_le_mul hc (hvImpl P hP) dist_nonneg ((NNReal.coe_nonneg c).trans hc)

private theorem stepEqIcc (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (hω : w.subalgebraInProof ω) {Q δ : ℝ} (hQ : 100 ≤ Q) (hBoundedDegreeIdentity_3 : w.algebraMapInProof ≤ Q)
    (hδ : 1 / Q ≤ δ) (hδ₁ : δ ≤ 1) (hΛ : Q ^ 10 ≤ ω.Λ) {c b : w.W.M.F} {unpairPair realInProof_84 Bc BbImpl : ℝ} (houseCoeff : unpairPair ≤ Q)
    (hRb : realInProof_84 ≤ Q) (hBc : Bc ≤ Q) (hBBound_6 : BbImpl ≤ Q) (hc : w.IsRat c unpairPair Bc) (hb : w.IsRat b realInProof_84 BbImpl)
    {t u : ∀ P : Nat.Primes, (w.A.res P).M.F} {ε e e' : ℝ}
    (hct : ω.EvalGtNcardCondition ε fun P => dist (w.polynomialIdentity P c) (t P) ≤ e) (hbu : ∀ P ∈ w.submoduleAddSubmonoid, dist (w.polynomialIdentity P b) (u P) ≤ e') :
    ∃ c', w.IsRat c' (unpairPair + realInProof_84 + δ) (Bc + BbImpl + 10 * w.algebraMapInProof * (unpairPair + realInProof_84 + 1) * Real.log Q) ∧
      ω.EvalGtNcardCondition (ε + δ) fun P => dist (w.polynomialIdentity P c') (t P ⊞₂ u P) ≤ e + e' + δ := by
  obtain ⟨c', hc', -, hm⟩ := isRatLeDist w ω hω hQ hBoundedDegreeIdentity_3 hδ hδ₁ houseCoeff hRb hBc hBBound_6 hΛ hc hb
  refine ⟨c', hc', TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω hct hm) le_rfl fun P hP h => ?_⟩
  obtain ⟨h1, h2, -⟩ := h
  have h3 := distBound (w.polynomialIdentity P c) (w.polynomialIdentity P b) (t P) (u P)
  have h4 := dist_triangle (w.polynomialIdentity P c') (w.polynomialIdentity P c ⊞₂ w.polynomialIdentity P b) (t P ⊞₂ u P)
  linarith [hbu P (hω hP)]

private theorem topNonneg {S L δ B R H k c : ℝ} (hS : 100 ≤ S) (hL0Impl : 0 ≤ L) (hL : L ≤ 2 * S) (hδ : δ ≤ 1)
    (hk3 : k ≤ 3) (hc0 : 0 ≤ c) (hR : R ≤ (1 + 250 * k) * S ^ 3) (hH : H ≤ B + k * (10 ^ 5 * c) * S ^ 4) :
    R + 240 * S ^ 3 + δ ≤ (1 + 250 * (k + 1)) * S ^ 3 ∧
      H + 2 * c * S ^ 2 + 10 * c * (R + 240 * S ^ 3 + 1) * L ≤ B + (k + 1) * (10 ^ 5 * c) * S ^ 4 := by
  have frameInProof_2 : 1 ≤ S ^ 3 := one_le_pow₀ (by linarith)
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  have hk' := mul_le_mul_of_nonneg_right hk3 (by positivity : (0 : ℝ) ≤ S ^ 3)
  have hX : R + 240 * S ^ 3 + 1 ≤ 992 * S ^ 3 := by nlinarith
  have derivInProof_3 : (R + 240 * S ^ 3 + 1) * L ≤ 992 * S ^ 3 * (2 * S) :=
    (mul_le_mul_of_nonneg_right hX hL0Impl).trans (mul_le_mul_of_nonneg_left hL (by positivity))
  have h10Impl : 10 * c * ((R + 240 * S ^ 3 + 1) * L) ≤ 10 * c * (992 * S ^ 3 * (2 * S)) :=
    mul_le_mul_of_nonneg_left derivInProof_3 (by positivity)
  have aevalEqEvalEval : 2 * S ^ 2 + 10 * (992 * S ^ 3 * (2 * S)) ≤ 10 ^ 5 * S ^ 4 := by
    have : S ^ 3 * S = S ^ 4 := by ring
    have zModCastHom_3 : S ^ 2 ≤ S ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hcp := mul_le_mul_of_nonneg_left aevalEqEvalEval hc0
  have e1 : 10 * c * (R + 240 * S ^ 3 + 1) * L = 10 * c * ((R + 240 * S ^ 3 + 1) * L) := by ring
  rw [e1]
  nlinarith

private theorem isRatGtDist_4 (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (hω : w.subalgebraInProof ω) {S G B k : ℝ} (hS : 100 ≤ S)
    (hcSImpl : w.algebraMapInProof ≤ S) (frameInProof_17 : S ^ 9 ≤ G) (hB : B ≤ 3 * G) (differentiableOnEqExp : Real.log G ≤ S) (hΛ : G ^ 1000 ≤ ω.Λ)
    (hk3 : k ≤ 3) {c b : w.W.M.F}
    (hc : w.IsRat c ((1 + 250 * k) * S ^ 3) (B + k * (10 ^ 5 * w.algebraMapInProof) * S ^ 4))
    (hb : w.IsRat b (240 * S ^ 3) (2 * w.algebraMapInProof * S ^ 2)) {t u : ∀ P : Nat.Primes, (w.A.res P).M.F} {ε e e' : ℝ}
    (hct : ω.EvalGtNcardCondition ε fun P => dist (w.polynomialIdentity P c) (t P) ≤ e) (hbu : ∀ P ∈ w.submoduleAddSubmonoid, dist (w.polynomialIdentity P b) (u P) ≤ e') :
    ∃ c', w.IsRat c' ((1 + 250 * (k + 1)) * S ^ 3) (B + (k + 1) * (10 ^ 5 * w.algebraMapInProof) * S ^ 4) ∧
      ω.EvalGtNcardCondition (ε + S⁻¹ ^ 10) fun P => dist (w.polynomialIdentity P c') (t P ⊞₂ u P) ≤ e + e' + S⁻¹ ^ 10 := by
  obtain ⟨hG1Impl, hHbasisApplyFrame, hHbasisApplyFrame_2, hbasisApply⟩ := oneLePow_10 hS frameInProof_17
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hc0 : 0 ≤ w.algebraMapInProof := by have := w.algebraMapInProof_5.hundred; linarith
  have hδ1 : S⁻¹ ^ 10 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1)
  have frameInProof_2 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ hS1
  have hQ : 100 ≤ G ^ 2 := by linarith
  have hPowEqLeSelfPow_48 : S ≤ S ^ 3 := le_self_pow₀ hS1 (by norm_num)
  have hBoundedDegreeIdentity_3 : w.algebraMapInProof ≤ G ^ 2 := by linarith
  have hPowEqBy_52 : 1 / G ^ 2 ≤ S⁻¹ ^ 10 := by
    have h10Impl : S ^ 10 ≤ G ^ 2 := by
      calc S ^ 10 = (S ^ 5) ^ 2 := by ring
        _ ≤ G ^ 2 := pow_le_pow_left₀ (by positivity)
          ((pow_le_pow_right₀ hS1 (by norm_num : 5 ≤ 9)).trans frameInProof_17) 2
    rw [inv_pow, one_div]
    exact inv_anti₀ (by positivity) h10Impl
  have hPowEqBy_23 : (G ^ 2) ^ 10 ≤ ω.Λ := by
    calc (G ^ 2) ^ 10 = G ^ 20 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ hG1Impl (by norm_num)
      _ ≤ ω.Λ := hΛ
  have hL0Impl : 0 ≤ Real.log (G ^ 2) := Real.log_nonneg (by nlinarith)
  have hL : Real.log (G ^ 2) ≤ 2 * S := by rw [Real.log_pow]; push_cast; linarith
  have hPowIdentity_53 : (0 : ℝ) ≤ S ^ 3 := by positivity
  have mvPolynomialInProof_11 : (0 : ℝ) ≤ S ^ 4 := by positivity
  have hPowEqMulLeMulOfNonnegRight_10 : w.algebraMapInProof * S ^ 4 ≤ S ^ 5 := by
    have : S ^ 5 = S * S ^ 4 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hcSImpl mvPolynomialInProof_11
  have hk0Impl : k * (10 ^ 5 * w.algebraMapInProof) * S ^ 4 ≤ 3 * 10 ^ 5 * S ^ 5 ∨ k * (10 ^ 5 * w.algebraMapInProof) * S ^ 4 ≤ 0 := by
    rcases le_or_gt 0 k with hk | hk
    · left
      have h1 : k * (w.algebraMapInProof * S ^ 4) ≤ 3 * S ^ 5 :=
        (mul_le_mul_of_nonneg_left hPowEqMulLeMulOfNonnegRight_10 hk).trans (mul_le_mul_of_nonneg_right hk3 (by positivity))
      nlinarith
    · right
      have : 0 ≤ 10 ^ 5 * w.algebraMapInProof * S ^ 4 := by positivity
      nlinarith
  have houseCoeff : (1 + 250 * k) * S ^ 3 ≤ G ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hk3 hPowIdentity_53]
  have hBc : B + k * (10 ^ 5 * w.algebraMapInProof) * S ^ 4 ≤ G ^ 2 := by
    have h5 : 0 ≤ S ^ 5 := by positivity
    rcases hk0Impl with h | h <;> nlinarith
  have hBBound_6 : 2 * w.algebraMapInProof * S ^ 2 ≤ G ^ 2 := by
    have : w.algebraMapInProof * S ^ 2 ≤ S * S ^ 2 := mul_le_mul_of_nonneg_right hcSImpl (by positivity)
    have e : S * S ^ 2 = S ^ 3 := by ring
    linarith
  obtain ⟨c', hc', hm⟩ :=
    stepEqIcc w ω hω hQ hBoundedDegreeIdentity_3 hPowEqBy_52 hδ1 hPowEqBy_23 houseCoeff (by linarith) hBc hBBound_6 hc hb hct hbu
  obtain ⟨h1, h2⟩ := topNonneg (B := B) (c := w.algebraMapInProof) hS hL0Impl hL hδ1 hk3 hc0 le_rfl le_rfl
  refine ⟨c', hc'.mono h1 ?_, hm⟩
  linarith

private theorem powLeMax_2 {S c : ℝ} (hS : 100 ≤ S) (hcSImpl : c ≤ S) :
    1001 * S ^ 3 ≤ S ^ 7 ∧ 4 * (10 ^ 5 * c) * S ^ 4 ≤ S ^ 30 ∧ 4 * S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 ∧
      4 * (S * S⁻¹ ^ 10 + S⁻¹ ^ 10) ≤ S⁻¹ ^ 8 := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by nlinarith
  have h4 : (10 : ℝ) ^ 8 ≤ S ^ 4 := by
    have : S ^ 4 = S ^ 2 * S ^ 2 := by ring
    nlinarith
  have h5 : (10 : ℝ) ^ 10 ≤ S ^ 5 := by
    have : S ^ 5 = S ^ 4 * S := by ring
    nlinarith
  have hPowEqPowLePowRight_108 : S ^ 5 ≤ S ^ 25 := pow_le_pow_right₀ hS1 (by norm_num)
  have hu0 : 0 < S⁻¹ := by positivity
  have hu : S⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have factInProof_2 : S * S⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hCardEqBy_14 : 0 ≤ S⁻¹ ^ 8 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : S ^ 7 = S ^ 3 * S ^ 4 := by ring
    nlinarith [(by positivity : (0 : ℝ) ≤ S ^ 3)]
  · have hPowEqMulLeMulOfNonnegRight_10 : c * S ^ 4 ≤ S * S ^ 4 := mul_le_mul_of_nonneg_right hcSImpl (by positivity)
    have e5 : S * S ^ 4 = S ^ 5 := by ring
    have : S ^ 30 = S ^ 5 * S ^ 25 := by ring
    nlinarith [(by positivity : (0 : ℝ) ≤ S ^ 5)]
  · have : S⁻¹ ^ 10 = S⁻¹ ^ 9 * S⁻¹ := by ring
    nlinarith [(by positivity : (0 : ℝ) ≤ S⁻¹ ^ 9)]
  · have e1 : S * S⁻¹ ^ 10 = S⁻¹ ^ 8 * S⁻¹ := by
      calc S * S⁻¹ ^ 10 = (S * S⁻¹) * (S⁻¹ ^ 8 * S⁻¹) := by ring
        _ = S⁻¹ ^ 8 * S⁻¹ := by rw [factInProof_2, one_mul]
    have e2 : S⁻¹ ^ 10 = S⁻¹ ^ 8 * (S⁻¹ * S⁻¹) := by ring
    rw [e1, e2]
    have : S⁻¹ * S⁻¹ ≤ S⁻¹ := by nlinarith
    nlinarith

theorem PairMemDomUpperData.isRatGtDist (w : PairMemDomUpperData L) {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {y₀ : w.W.M.F}
    {B : ℝ} (hy₀ : w.IsRat y₀ (S ^ 3) B) (hB : B ≤ 3 * G) {Γ Γ' : Type} {Z : MixedSampleSpace → Γ} {X' : MixedSampleSpace → Γ'}
    (hZImpl : Loc Z) (hX' : Loc X') (hHZ : H Z ≤ S ^ 2) (hHLeAdd : H X' ≤ S ^ 2) {I I' : Finset MixedAlphabetIndex}
    (hI : H (submoduleSize I) ≤ S ^ 2) (hI' : H (submoduleSize I') ≤ S ^ 2) {θ T : ℝ≥0} (hθ : (θ : ℝ) ≤ S) (hT : (T : ℝ) ≤ S) :
    ∃ y, w.IsRat y (S ^ 7) (B + S ^ 30) ∧ ω.EvalGtNcardCondition (S⁻¹ ^ 9) fun P =>
      dist (w.polynomialIdentity P y) ((((w.polynomialIdentity P y₀ ⊞₂ θ • entropyFiltration (w.A.res P) X') ⊞₂ T • entropyFiltration (w.A.res P) Z) ⊞₂
        T • negCoordinateFiltration (w.A.res P) I) ⊞₂ θ • negCoordinateFiltration (w.A.res P) I') ≤ S⁻¹ ^ 8 := by
  obtain ⟨⟨hS, hSLeSubmoduleCompletion, hLogLeS_2, hΛ⟩, hω, hC1Nonneg⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hLeTransIdentity_13 := w.algebraMapInProof_5.hundred
  have hc0 : 0 ≤ w.algebraMapInProof := by linarith
  have hcSImpl : w.algebraMapInProof ≤ S := (le_self_pow₀ (by linarith) (by norm_num)).trans hC1Nonneg
  have frameInProof_17 : S ^ 9 ≤ G := (pow_le_pow_right₀ hS1 (by norm_num : 9 ≤ 50)).trans hSLeSubmoduleCompletion
  obtain ⟨hr0, hr, listHeightLog, hh⟩ := logNonneg_30 hS hc0
  have hValueNonneg : 0 < S⁻¹ ^ 10 := by positivity
  have hδ1 : S⁻¹ ^ 10 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1)
  have hn : ∀ J : Finset MixedAlphabetIndex, H (submoduleSize J) ≤ S ^ 2 → radius (negCoordinateFiltration w.W J) ≤ S := fun J hJImpl => by
    have h := (powEqSubmoduleSize (W := w.W) J).2
    nlinarith [valueNonneg (negCoordinateFiltration w.W J)]
  obtain ⟨a1, ha1Impl, -, hv1⟩ := isRatLePrimes w hX' hS1 hValueNonneg hδ1 hHLeAdd
  obtain ⟨a2, ha2Impl, -, hv2Impl⟩ := isRatLePrimes w hZImpl hS1 hValueNonneg hδ1 hHZ
  obtain ⟨a3, ha3Impl, -, hOneIdentity_14⟩ := isRatLePrimes_3 w I hS1 hValueNonneg hδ1 (hn I hI)
  obtain ⟨a4Impl, ha4, -, hPowEqAlgebraMap⟩ := isRatLePrimes_3 w I' hS1 hValueNonneg hδ1 (hn I' hI')
  obtain ⟨hb1, hHbound_9⟩ := isRatLeMul w ha1Impl hr0 listHeightLog hv1 hθ
  obtain ⟨hb2, hHbound_8⟩ := isRatLeMul w ha2Impl hr0 listHeightLog hv2Impl hT
  obtain ⟨coeffInProof_53, hIsRat_8⟩ := isRatLeMul w ha3Impl hr0 listHeightLog hOneIdentity_14 hT
  obtain ⟨realInProof_35, hIsRat_7⟩ := isRatLeMul w ha4 hr0 listHeightLog hPowEqAlgebraMap hθ
  have hy : w.IsRat y₀ ((1 + 250 * 0) * S ^ 3) (B + 0 * (10 ^ 5 * w.algebraMapInProof) * S ^ 4) :=
    hy₀.mono (by norm_num) (by norm_num)
  have m0 : ω.EvalGtNcardCondition 0 fun P => dist (w.polynomialIdentity P y₀) (w.polynomialIdentity P y₀) ≤ 0 :=
    TotalDegreeRegularCondition.arithmeticInProof_4 ω fun P _ => by simp
  obtain ⟨c1, hc1, m1⟩ := isRatGtDist_4 w ω hω hS hcSImpl frameInProof_17 hB hLogLeS_2 hΛ (by norm_num) hy (hb1.mono hr hh) m0 hHbound_9
  obtain ⟨c2, hc2Impl, prodEqMul⟩ :=
    isRatGtDist_4 w ω hω hS hcSImpl frameInProof_17 hB hLogLeS_2 hΛ (by norm_num) hc1 (hb2.mono hr hh) m1 hHbound_8
  obtain ⟨c3Impl, hc3, maxLeMaxRightMap⟩ :=
    isRatGtDist_4 w ω hω hS hcSImpl frameInProof_17 hB hLogLeS_2 hΛ (by norm_num) hc2Impl (coeffInProof_53.mono hr hh) prodEqMul hIsRat_8
  obtain ⟨ofNatCond, hc4Impl, modelInProof⟩ :=
    isRatGtDist_4 w ω hω hS hcSImpl frameInProof_17 hB hLogLeS_2 hΛ (by norm_num) hc3 (realInProof_35.mono hr hh) maxLeMaxRightMap hIsRat_7
  obtain ⟨f1, f2, f3Impl, f4⟩ := powLeMax_2 hS hcSImpl
  refine ⟨ofNatCond, hc4Impl.mono (by norm_num; linarith) (by norm_num; linarith), ?_⟩
  exact TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω modelInProof (by linarith) fun P _ h => h.trans (by linarith)

end ZeroFreeHalfPlane.Field.QuantitativeImpl
