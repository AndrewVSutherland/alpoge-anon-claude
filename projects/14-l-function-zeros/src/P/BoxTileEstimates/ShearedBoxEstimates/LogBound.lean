module

public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.BoxTileEstimates.ShearedBoxEstimates.ZModLeErr
public import P.BoxTileEstimates.ShearedBoxEstimates.FamBox
public import P.BoxTileEstimates.ShearedBoxEstimates.LogBound5
public import P.BoxTileEstimates.ShearedBoxEstimates.SubalgebraLeI
public import P.BoxTileEstimates.ShearedBoxEstimates.PowLtOne
public import P.BoxTileEstimates.ShearedBoxEstimates.PowLeMatrix
public import P.BoxTileEstimates.ShearedBoxEstimates.DistLeSum
public import P.BoxTileEstimates.ShearedBoxEstimates.LamGe
public import P.BoxTileEstimates.ShearedBoxEstimates.MeasureTheoryBigOperators
public import P.BoxTileEstimates.ShearedBoxEstimates.PowIdentity
public import P.BoxTileEstimates.ShearedBoxEstimates.LocEqMeasure
public import P.BoxTileEstimates.ShearedBoxEstimates.ExpLePow

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

open Classical ZeroFreeHalfPlane.WiExistsFinSuccTheory in
set_option maxHeartbeats 800000 in
theorem logBound_289 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (CoprimeSupportSupMatrixToEData : ℝ), 2 ≤ CoprimeSupportSupMatrixToEData → ArtinLSeriesCondition_2 e N 1 CoprimeSupportSupMatrixToEData → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D : BinaryForms.Data w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = zMod_9 (ν u)) → (∀ u, D.R u = R) →
      (∀ u : Fin k, D.z u.castSucc = BinaryForms.roundedTruncation R (σ' • (famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z))) →
      D.g (Fin.last k) = zMod_9 v →
      D.z (Fin.last k) = BinaryForms.roundedTruncation R (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v Z) ⊞₂
        lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v B')) →
      k * σ' * rangeIoi_4 sc.n st - rangeIoi_10 e sc.n st + lo * rangeIoi_13 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤
        conePairing (D.saturatedFiltration.fiber ((s : ℚ), 1)) ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o))) := by
  obtain ⟨countableMvPolynomial, hM⟩ := SubLeSubLeftLeOneTheory.logBound_386 hS (c₁ + 10)
  obtain ⟨isAdicCompleteIdeal_2, hA⟩ := DivInvEqMulInvLeOneOfOneLeTheory.neZeroLeRationalPoint_2 hS (c₁ + 10)
  obtain ⟨cBImpl, hB⟩ := DivInvEqMulInvLeOneOfOneLeTheory.neZeroLeRationalPoint hS (c₁ + 10)
  obtain ⟨cN, hN⟩ := IntegralIccEqIntegralIocSetTheory.boxGt_3 hS (c₁ + 10)
  obtain ⟨cUImpl, hU⟩ := IntegralIccEqIntegralIocSetTheory.lamGe
  refine ⟨countableMvPolynomial + isAdicCompleteIdeal_2 + cBImpl + cN + cUImpl + 10 * c₁ + 400, ?_⟩
  intro c hc w sc g invLeInv hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hsetImpl lo hi hsupp hhi hlh CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound Θ hMBound_6 hΘ
    J k ν injectiveInProof_270 hk hkT realInProof_57 σ' hσ1 realInProof_65 hMulLeCard hΛ R hR1 ofComplexInProof_7 hR2Impl B' Z hBZ s realInProof_43 zMod_271 v hvImpl hVDistinct hsvImpl D hCastSuccIdentity hRMembership hDz lastCasesInProof_2 lastCasesInProof_3
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hG1Impl : (1 : ℝ) ≤ sc.G := by linarith
  have hLastCases : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1Impl : (1 : ℝ) ≤ k := by linarith
  have hPowIdentity_730 : 1 + sc.T ≤ sc.T ^ 2 := by nlinarith
  have hLastCases_3 : (k : ℝ) ≤ sc.T := hkT.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hPowEqPowLePowRight_80 : 2 * (k : ℝ) + 2 ≤ sc.T := by
    have h1 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have h2 : sc.T ^ ((1 : ℝ) / 2) = √sc.T := (Real.sqrt_eq_rpow sc.T).symm
    have h3 : √sc.T * √sc.T = sc.T := Real.mul_self_sqrt (by linarith)
    have h4 : (10 : ℝ) ≤ √sc.T := by
      rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hT
    have h5 : (k : ℝ) ≤ √sc.T := by rw [← h2]; exact hkT.trans h1
    nlinarith
  have hUX : IsUniformLocal fun o => zMod_2 (B' o) (Z o) := IsUniformLocal.comp hBZ boxGtZMod
  set J' := fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl with hJ'
  set y := (famBox e J' s).Y (fun o => zMod_2 (B' o) (Z o)) with hydef
  set X : Fin k → w.A.M.F := fun u => (famBox_4 e J' (ν u) N).Y (pairVariables B' Z) with hAlgebraMapEqEval
  set X₀ : w.A.M.F := entropyFiltration w.A.toGaussianGeometry (pairVariables (submoduleZMod_36 e v Z) (submoduleZMod_36 e v B')) with hFderivCondition
  set o : ℝ := (sc.T ^ (c₁ + 10))⁻¹ with inlLogInr
  set g₄ : ℝ := (sc.G ^ 4)⁻¹ with lastCasesInProof_9
  have hONonneg_2 : 0 < o := inv_pos.2 (pow_pos (by linarith) _)
  have hPrimrecSuccIdentity : o ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
  have hPowBound_115 : o * sc.T ^ 10 ≤ (sc.T ^ c₁)⁻¹ := by
    have hT0Impl : sc.T ≠ 0 := by positivity
    rw [inlLogInr, pow_add]
    field_simp
    rfl
  have hg0 : 0 ≤ g₄ := by positivity
  have hAddBound_15 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) invLeInv.2.2.2.1
  have hPowEqLeTrans_51 : sc.T ^ c ≤ sc.G := le_trans (pow_le_pow_left₀ (by linarith) (by nlinarith) c) hG
  have evalEvalInProof_15 : g₄ ≤ o := by
    rw [lastCasesInProof_9, inlLogInr]
    refine inv_anti₀ (pow_pos (by linarith) _) ?_
    calc sc.T ^ (c₁ + 10) ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
      _ ≤ sc.G := hPowEqLeTrans_51
      _ ≤ sc.G ^ 4 := le_self_pow₀ hG1Impl (by norm_num)
  have hValueNeZero_16 : 0 ≤ √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) := Real.sqrt_nonneg _
  have hw0 : 0 ≤ hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) := mul_nonneg (by linarith) hValueNeZero_16
  have hOneLeLo : (1 : ℝ) ≤ lo := hLastCases.trans realInProof_65
  have hLoNonneg_2 : (0 : ℝ) ≤ lo := by linarith
  have hSubringMembershipIdentity : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hLoNonneg_2
  have hMulBound_60 : 4 * lo ≤ k * σ' := by linarith
  have eqvInProof_52 : ∀ u, w.IsHomogeneousSubalgebraCondition (X u) (sc.G ^ 4) (sc.G ^ 20) o := fun u =>
    hB c (by omega) w sc g invLeInv hG e st m l L q₀ N Q H hsetImpl J (ν u) (realInProof_57 u) _ hBZ
  obtain ⟨hToNNReal_22, hToNNReal_19⟩ := hU c (by omega) w sc g invLeInv hG e st m l L q₀ N Q H hsetImpl B' Z hBZ v hvImpl lo.toNNReal
  let elimInProof_4 : Fin (k + 1) → w.A.M.F := Fin.snoc (α := fun _ => w.A.M.F) X X₀
  let existsSubalgebraIsAlgebraic : Fin (k + 1) → ℝ≥0 := Fin.snoc (α := fun _ => ℝ≥0) (fun _ => σ') lo.toNNReal
  let mvPolynomialInProof_19 : Fin (k + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun _ => sc.G ^ 4) (sc.G / 2)
  let BsImpl : Fin (k + 1) → ℝ := fun _ => sc.G ^ 20
  let hMap_291 : Fin (k + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun _ => o) g₄
  have hXs : ∀ u, w.IsHomogeneousSubalgebraCondition (elimInProof_4 u) (mvPolynomialInProof_19 u) (BsImpl u) (hMap_291 u) := by
    intro u
    induction u using Fin.lastCases with
    | last => simpa [elimInProof_4, mvPolynomialInProof_19, BsImpl, hMap_291] using hToNNReal_19
    | cast u => simpa [elimInProof_4, mvPolynomialInProof_19, BsImpl, hMap_291] using eqvInProof_52 u
  have htsImpl : ∀ u, 1 ≤ existsSubalgebraIsAlgebraic u := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      simp only [existsSubalgebraIsAlgebraic, Fin.snoc_last]
      rw [← NNReal.coe_le_coe, hSubringMembershipIdentity]; exact_mod_cast hOneLeLo
    | cast u => simpa [existsSubalgebraIsAlgebraic] using hσ1
  have hg1 : g₄ ≤ 1 := evalEvalInProof_15.trans hPrimrecSuccIdentity
  have hAddLeFoldl : ∀ u, (existsSubalgebraIsAlgebraic u : ℝ) * (mvPolynomialInProof_19 u + hMap_291 u) + 4 ≤ R := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      simp only [existsSubalgebraIsAlgebraic, mvPolynomialInProof_19, hMap_291, Fin.snoc_last, hSubringMembershipIdentity]
      have h1 : lo * (sc.G / 2 + g₄) ≤ lo * (sc.G / 2 + 1) := by gcongr
      have h2 : (2 : ℝ) ≤ σ' * sc.G := by nlinarith
      nlinarith
    | cast u =>
      simp only [existsSubalgebraIsAlgebraic, mvPolynomialInProof_19, hMap_291, Fin.snoc_castSucc]
      have h1 : (σ' : ℝ) * (sc.G ^ 4 + o) ≤ σ' * (sc.G ^ 4 + 1) := by gcongr
      have h2 : sc.G ^ 4 * 99 ≤ sc.G ^ 5 := by
        have : sc.G ^ 5 = sc.G ^ 4 * sc.G := by ring
        rw [this]; gcongr; linarith
      have h3 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ hG1Impl
      nlinarith
  have hzs : ∀ u, D.z u = BinaryForms.roundedTruncation R (existsSubalgebraIsAlgebraic u • elimInProof_4 u) := by
    intro u
    induction u using Fin.lastCases with
    | last => simp only [existsSubalgebraIsAlgebraic, elimInProof_4, Fin.snoc_last]; rw [lastCasesInProof_3, hToNNReal_22]
    | cast u => simp only [existsSubalgebraIsAlgebraic, elimInProof_4, Fin.snoc_castSucc]; exact hDz u
  obtain ⟨D', hHC_2, hLastCases_5, hfin, hLastCases_4, padicNormInProof_2, hSLeUniv⟩ :=
    DistCommDistTheory.distLeSum_5 w D R hRMembership elimInProof_4 existsSubalgebraIsAlgebraic htsImpl mvPolynomialInProof_19 BsImpl hMap_291 hXs hAddLeFoldl hzs
  have hg' : ∀ u, D'.g u = zMod_9 (ExistsFinSuccSumImageLeOfNonnegTheory.rangeBound ν v u) := by
    intro u
    rw [hHC_2]
    induction u using Fin.lastCases with
    | last => rw [ExistsFinSuccSumImageLeOfNonnegTheory.rangeBoundIdentity_3]; exact lastCasesInProof_2
    | cast u => rw [ExistsFinSuccSumImageLeOfNonnegTheory.rangeBoundIdentity_4]; exact hCastSuccIdentity u
  have hDistIdentity_22 : ∀ u : Fin k, dist (D'.z u.castSucc) (σ' • X u) ≤ σ' * o + 4 := fun u => by
    have := padicNormInProof_2 u.castSucc; simpa [existsSubalgebraIsAlgebraic, elimInProof_4, hMap_291] using this
  have hDistEqBy_46 : dist (D'.z (Fin.last k)) (lo.toNNReal • X₀) ≤ lo * g₄ + 4 := by
    have := padicNormInProof_2 (Fin.last k); simpa [existsSubalgebraIsAlgebraic, elimInProof_4, hMap_291, hSubringMembershipIdentity] using this
  have hValueNonneg : 0 ≤ σ' * o + 4 + lo * g₄ := by positivity
  have hOrderEqAdd : 0 ≤ (σ' : ℝ) * o := by positivity
  have hLogNonneg : 0 ≤ lo * g₄ := by positivity
  have hDepGtIdentity := hM c (by omega) w sc g invLeInv hG e st m l L q₀ N Q H hsetImpl lo hi hsupp hhi hlh CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound Θ hΘ J ν
    injectiveInProof_270 hk hkT realInProof_57 σ' hσ1 realInProof_65 hMulLeCard hΛ B' Z hBZ s realInProof_43 zMod_271 v hvImpl hVDistinct hsvImpl D' (σ' * o + 4 + lo * g₄) hValueNonneg
    (fun u => (hDistIdentity_22 u).trans (by linarith)) (hDistEqBy_46.trans (by linarith))
  rw [← inlLogInr] at hDepGtIdentity
  have sqrtLog_7 := fun (u : ℤ) (hu : (|u| : ℝ) ≤ H) =>
    hN c (by omega) w sc g invLeInv hG e st m l L q₀ N Q H hsetImpl J u hu B' Z hBZ
  have hRangeIoiIdentity : radius y ^ 2 ≤ rangeIoi_4 sc.n st + o := by rw [inlLogInr]; exact (sqrtLog_7 s realInProof_43).1
  have hLogIdentity_196 : ∀ u, radius (X u) ^ 2 ≤ 2 * rangeIoi_4 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * o := fun u => by
    rw [inlLogInr]; exact (sqrtLog_7 (ν u) (realInProof_57 u)).2.1
  have hLogEqBy_212 : radius X₀ ^ 2 ≤ 2 * ∑ α, Real.log (Q α) := by
    rcases hvImpl with rfl | rfl
    · exact (sqrtLog_7 s realInProof_43).2.2.1
    · exact (sqrtLog_7 s realInProof_43).2.2.2
  obtain ⟨hsq, -, hPl, hLogLePow_12⟩ := RevMeasureTheoryTheory.rangeIoiLeCard (by omega : 1 ≤ c) hsetImpl hsupp hOneLeLo hhi
  have hcardTImpl : (Fintype.card σ : ℝ) ≤ sc.T := hsetImpl.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hSumMemUniv : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hsetImpl.hLogBound_3 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have hLogIdentity_3 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hRangeEqSumNonneg : 0 ≤ ∑ α, Real.log (Q α) := Finset.sum_nonneg fun α _ =>
    (add_nonneg (mul_nonneg hm0 (Real.log_nonneg one_le_two)) zero_le_one).trans (hLogLePow_12 α)
  have hcaseImpl : (Fintype.card σ : ℝ) = 0 ∨ (1 ≤ (Fintype.card σ : ℝ) ∧ 1 ≤ Θ ∧ (m : ℝ) ≤ sc.T / 69) := by
    rcases isEmpty_or_nonempty σ with valuationCondition_93 | ⟨⟨α₀⟩⟩
    · left; simp
    · right
      have h1 := (hLogLePow_12 α₀).trans (hsetImpl.hLogBound_3 α₀)
      have h2 : (m : ℝ) * 0.69 ≤ (m : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hLogIdentity_3.le hm0
      refine ⟨by exact_mod_cast Fintype.card_pos_iff.2 ⟨α₀⟩, ?_, by linarith⟩
      have h3 := (hLogLePow_12 α₀).trans (hΘ α₀)
      have h4 : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg hm0 (Real.log_nonneg one_le_two)
      linarith
  have hPowEqLeSelfPow_7 : sc.T ^ 2 = sc.T * sc.T := by ring
  have hTT : sc.T * 100 ≤ sc.T * sc.T := mul_le_mul_of_nonneg_left hT (by linarith)
  have hSqrtEqMulSelfSqrt : rangeIoi_4 sc.n st + Fintype.card σ ≤ sc.T ^ 2 / 4 := by
    rcases hcaseImpl with h0 | ⟨h1, -, hm⟩
    · rw [h0] at hsq ⊢; simp only [zero_mul] at hsq; linarith
    · have h2 : (Fintype.card σ : ℝ) * m ≤ sc.T * (sc.T / 69) :=
        mul_le_mul hcardTImpl hm hm0 (by linarith)
      have h3 : sc.T * (sc.T / 69) = sc.T ^ 2 / 69 := by ring
      linarith
  have sqrtLeT : ∀ a b : ℝ, 0 ≤ b → a ≤ b ^ 2 → √a ≤ b := fun a b hb h =>
    (Real.sqrt_le_sqrt h).trans (le_of_eq (Real.sqrt_sq hb))
  set Yb := √(rangeIoi_4 sc.n st + Fintype.card σ) with hYbEqLam
  set realInProof_139 := √(2 * rangeIoi_4 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) with rangeIoiLog
  set Xb := √(2 * rangeIoi_4 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ + 2) with eqnsInProof_3
  set NumberFieldHeightOneSpectrum_36 := √(2 * ∑ α, Real.log (Q α)) with hVarsX
  have hSqrtEqMulNonneg : 0 ≤ rangeIoi_4 sc.n st := by
    unfold rangeIoi_4 rangeIoi
    refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ => setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    have : (0 : ℝ) < μ := hμ
    positivity
  have hYBound_3 : radius y ≤ Yb := by
    rcases isEmpty_or_nonempty σ with valuationCondition_93 | hOrderOfIdentity
    · have hy0 : y = 0 := by
        show FamImpl.spanUniv_5 J' _ = 0
        simp [FamImpl.spanUniv_5, boxSum, Finset.univ_eq_empty]
      rw [hy0, valueEqZero_8]; exact Real.sqrt_nonneg _
    · have h1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact Real.le_sqrt_of_sq_le (by linarith)
  have hTBound_10 : Yb ≤ sc.T := sqrtLeT _ _ (by linarith) (by linarith)
  have hByIdentity_277 : Xb ≤ sc.T := by
    apply sqrtLeT _ _ (by linarith)
    have h1 : ∑ α, Real.log (Q α) ≤ sc.T * (sc.T / 100) :=
      hSumMemUniv.trans (mul_le_mul_of_nonneg_right hcardTImpl (by positivity))
    have h3 : sc.T * (sc.T / 100) = sc.T ^ 2 / 100 := by ring
    linarith
  have hTBound_12 : NumberFieldHeightOneSpectrum_36 ≤ sc.T := by
    apply sqrtLeT _ _ (by linarith)
    have h1 : ∑ α, Real.log (Q α) ≤ sc.T * (sc.T / 100) :=
      hSumMemUniv.trans (mul_le_mul_of_nonneg_right hcardTImpl (by positivity))
    have h3 : sc.T * (sc.T / 100) = sc.T ^ 2 / 100 := by ring
    linarith
  have hXLePow : realInProof_139 ≤ Xb := Real.sqrt_le_sqrt (by linarith)
  have hLeSqrtOfSqLeIdentity : ∀ u, radius (X u) ≤ Xb := fun u => Real.le_sqrt_of_sq_le (by
    have := hLogIdentity_196 u
    have : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    linarith)
  have hLeSqrtOfSqLeIdentity_2 : radius X₀ ≤ NumberFieldHeightOneSpectrum_36 := Real.le_sqrt_of_sq_le hLogEqBy_212
  have hPowLeMul_6 : Yb ^ 2 ≤ 2 * Fintype.card σ * Θ := by
    rw [hYbEqLam, Real.sq_sqrt (by positivity)]
    rcases hcaseImpl with h0 | ⟨h1, hOneStrictBound_2, -⟩
    · rw [h0] at hsq ⊢; simp only [zero_mul] at hsq ⊢; linarith
    · have h2 : (Fintype.card σ : ℝ) * m ≤ Fintype.card σ * Θ := mul_le_mul_of_nonneg_left hMBound_6 (by linarith)
      have h5 : (Fintype.card σ : ℝ) ≤ Fintype.card σ * Θ := le_mul_of_one_le_right (by linarith) hOneStrictBound_2
      linarith
  set lastCasesInProof_4 := D'.saturatedFiltration.fiber ((s : ℚ), 1) with hCountSizeIdentity
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hNF : radius lastCasesInProof_4 ≤ k * (σ' * Xb + σ' * o + 4) + (lo * NumberFieldHeightOneSpectrum_36 + lo * g₄ + 4) := by
    refine (CardEqZeroIffUnivEqEmptyTheory.sumBound_58 D' hp0).trans ?_
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ u : Fin k, radius (D'.z u.castSucc) ≤ k * (σ' * Xb + σ' * o + 4) := by
      calc ∑ u : Fin k, radius (D'.z u.castSucc) ≤ ∑ _u : Fin k, (σ' * o + 4 + σ' * Xb) :=
            Finset.sum_le_sum fun u _ => CardEqZeroIffUnivEqEmptyTheory.addBound_216 (hDistIdentity_22 u) (hLeSqrtOfSqLeIdentity u)
        _ = k * (σ' * Xb + σ' * o + 4) := by simp; ring
    have h2 := CardEqZeroIffUnivEqEmptyTheory.addBound_216 hDistEqBy_46 hLeSqrtOfSqLeIdentity_2
    rw [hSubringMembershipIdentity] at h2
    linarith
  have hMulIdentity_86 : lo ≤ k * σ' / 4 := by linarith
  have hIdealInclusionIdentity_3 : radius lastCasesInProof_4 ≤ (2 * k + 2) * (σ' * sc.T + σ' + 4) :=
    DivLeDivOfNonnegRightMulNonnegTheory.finrankBound_30 (by linarith) (by positivity) (by linarith) hByIdentity_277 (Real.sqrt_nonneg _) hTBound_12 hPrimrecSuccIdentity hg0 hg1 hLoNonneg_2
      hMulIdentity_86 hNF
  have hymImpl : y.firstMoment = 0 := (famBox e J' s).mean _ hUX
  have hyA : w.IsHomogeneousSubalgebraCondition y (sc.G ^ 4) (sc.G ^ 20) o :=
    hA c (by omega) w sc g invLeInv hG e st m l L q₀ N Q H hsetImpl J s realInProof_43 _ hUX
  have expInProof_149 := hsetImpl.oneBound_4
  have hLogEqBy_169 : Real.log (2 * H) ≤ 1 + sc.T := by
    have h2 : Real.log (2 * H) = Real.log 2 + Real.log H := Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h4 : Real.log H ≤ sc.T := hsetImpl.hLogLePow_5.trans (by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
        _ = sc.T := Real.rpow_one _)
    linarith
  have hLogEqLogNonneg_72 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have logInProof_157 : ∀ x : ℝ, |x| ≤ H → Real.log (1 + |x|) ≤ sc.T ^ 2 := by
    intro x hx
    have h1 : Real.log (1 + |x|) ≤ Real.log (2 * H) := Real.log_le_log (by positivity) (by linarith)
    exact h1.trans (hLogEqBy_169.trans hPowIdentity_730)
  have hLogLeAdd_2 : ∀ u, Real.log (1 + |((ExistsFinSuccSumImageLeOfNonnegTheory.rangeBound ν v u : ℤ) : ℝ)|) ≤ sc.T ^ 2 := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [ExistsFinSuccSumImageLeOfNonnegTheory.rangeBoundIdentity_3]; exact logInProof_157 _ (by rcases hvImpl with rfl | rfl <;> simp <;> linarith)
    | cast u => rw [ExistsFinSuccSumImageLeOfNonnegTheory.rangeBoundIdentity_4]; exact logInProof_157 _ (realInProof_57 u)
  have hs' : ∀ u, s ≠ ExistsFinSuccSumImageLeOfNonnegTheory.rangeBound ν v u := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [ExistsFinSuccSumImageLeOfNonnegTheory.rangeBoundIdentity_3]; exact hsvImpl
    | cast u => rw [ExistsFinSuccSumImageLeOfNonnegTheory.rangeBoundIdentity_4]; exact zMod_271 u
  set dEqAdd : ℝ := (D'.sumR : ℝ) with hSumIdentity_11
  set S : ℝ := dEqAdd + radius lastCasesInProof_4 + sc.G ^ 4 + 2 with hSdef
  set K : ℝ := o ^ 2 / (8 * S + 4 * dEqAdd + 1) with hLogIdentity_4
  have dirInProof_9 : 0 ≤ dEqAdd := Nat.cast_nonneg _
  have subgroupInProof_13 : 0 ≤ sc.G ^ 4 := by positivity
  have hS2 : 2 ≤ S := by have := valueNonneg lastCasesInProof_4; linarith
  have hden : 0 < 8 * S + 4 * dEqAdd + 1 := by linarith
  have hK : 0 < K := div_pos (by positivity) hden
  have hPowEqAdd_3 : o ^ 2 = 8 * (S * K) + 4 * (dEqAdd * K) + K := by
    have : K * (8 * S + 4 * dEqAdd + 1) = o ^ 2 := div_mul_cancel₀ _ hden.ne'
    rw [← this]; ring
  have hS : dEqAdd + |lastCasesInProof_4.firstMoment| + 2 * o ≤ S := by
    have := L2Filtration.sqEqSqValueNonnegLe (subEqOne w.A) lastCasesInProof_4
    linarith
  have hS' : sc.G ^ 4 + 2 * o ≤ S := by linarith [valueNonneg lastCasesInProof_4]
  have hCardLeR : dEqAdd ≤ sc.T * sc.G ^ 7 := by
    have h1 : D'.sumR ≤ (k + 1) * R := by
      unfold BinaryForms.Data.sumR
      calc ∑ u, D'.R u ≤ ∑ _u : Fin (k + 1), R := Finset.sum_le_sum fun u _ => by rw [hLastCases_5]; exact (hRMembership u).le
        _ = (k + 1) * R := by simp
    have h2 : dEqAdd ≤ ((k : ℝ) + 1) * R := by rw [hSumIdentity_11]; exact_mod_cast h1
    exact h2.trans (mul_le_mul (by linarith) hR2Impl (Nat.cast_nonneg _) (by linarith))
  have hValueNonneg_125 : 0 ≤ ∑ u, w.d.D (D'.z u) := Finset.sum_nonneg fun u _ => ArakelovDegree.valueNonneg_4 w.d (hfin u)
  have hSLeMul_2 : ∑ u, w.d.D (D'.z u) ≤ (2 * k + 2) * (σ' * sc.G ^ 20) := by
    rw [Fin.sum_univ_castSucc]
    refine DivLeDivOfNonnegRightMulNonnegTheory.addBound_287 (by linarith) (by positivity) (by positivity) hMulIdentity_86 ?_ ?_
    · calc ∑ u : Fin k, w.d.D (D'.z u.castSucc) ≤ ∑ _u : Fin k, (σ' : ℝ) * sc.G ^ 20 :=
            Finset.sum_le_sum fun u _ => by have := hLastCases_4 u.castSucc; simpa [existsSubalgebraIsAlgebraic, BsImpl] using this
        _ = k * (σ' * sc.G ^ 20) := by simp
    · have := hLastCases_4 (Fin.last k); simpa [existsSubalgebraIsAlgebraic, BsImpl, hSubringMembershipIdentity] using this
  have hValueNonneg_23 : 0 < sc.ω.Λ := sc.ω.hValuePos_5
  have hsh : o + ((k : ℝ) + 2) ^ 2 * Real.log (2 * H) / sc.ω.Λ ≤
      (sc.T ^ (c₁ + 10))⁻¹ + (sc.T + 1) ^ 2 * (1 + sc.T) / sc.ω.Λ :=
    DivLeDivOfNonnegRightMulNonnegTheory.expLePow (by linarith) (by linarith) hLogEqLogNonneg_72 hLogEqBy_169 hValueNonneg_23
  have hε := DivDivEqMulDivInvEqOneDivTheory.powLtOne_3 (o := o) (T := sc.T) (G := sc.G) (σ' := σ') (k := 2 * k + 2) (dEqAdd := dEqAdd)
    (NF := radius lastCasesInProof_4) (S := S) (K := K) (Λ := sc.ω.Λ) (hSumEqBy := ∑ u, w.d.D (D'.z u)) (existsLinearMapMkContinuous := SubmoduleSystemSubCondition.existsLinearMapMkContinuous w D' sc.T)
    (frameIsForm := SubmoduleSystemSubCondition.logInProof_47 w D' sc.T) c₁ c hT hIndepGt hLastCases (by positivity) hPowEqPowLePowRight_80 inlLogInr dirInProof_9 hCardLeR (valueNonneg _) hIdealInclusionIdentity_3
    rfl rfl hValueNonneg_125 hSLeMul_2 rfl rfl (by omega) hΛ hsh
  have hfin' := OnePointCoreTheory.powLeMatrix_16 w sc.ω D' (ExistsFinSuccSumImageLeOfNonnegTheory.rangeBound ν v) hg' hfin hLogLeAdd_2 s hs' (logInProof_157 _ realInProof_43) hymImpl hyA hONonneg_2
    hS hS' hK hDepGtIdentity hε
  rw [← hSumIdentity_11, ← hCountSizeIdentity] at hfin'
  clear_value K S dEqAdd
  have hr : √(4 * dEqAdd * K) ≤ o := by
    apply sqrtLeT _ _ hONonneg_2.le
    have : 0 ≤ S * K := by positivity
    linarith [hK.le]
  have he₀ : 2 * (o + 4 * o) + √(8 * S * K) ≤ 11 * o := by
    have : √(8 * S * K) ≤ o := by
      apply sqrtLeT _ _ hONonneg_2.le
      have : 0 ≤ dEqAdd * K := by positivity
      linarith [hK.le]
    linarith
  have hdist : dist (D.saturatedFiltration.fiber ((s : ℚ), 1)) lastCasesInProof_4 ≤ k * (3 * (σ' * o) + 10) + (3 * (lo * g₄) + 10) := by
    have h := hSLeUniv ((s : ℚ), 1) hp0
    rw [Fin.sum_univ_castSucc] at h
    simp [existsSubalgebraIsAlgebraic, hMap_291, hSubringMembershipIdentity] at h
    exact h.trans (le_of_eq (by ring))
  have hI : conePairing lastCasesInProof_4 y - (k * (3 * (σ' * o) + 10) + (3 * (lo * g₄) + 10)) * radius y ≤ conePairing (D.saturatedFiltration.fiber ((s : ℚ), 1)) y := by
    have h1 := matrixLeDist_2 y (D.saturatedFiltration.fiber ((s : ℚ), 1)) lastCasesInProof_4
    rw [matrixIdentity y, matrixIdentity y] at h1
    have h2 := (abs_le.mp h1).1
    have h3 := mul_le_mul_of_nonneg_left hdist (valueNonneg y)
    linarith
  have hfinalImpl := OneLeSqrtHITheory.subalgebraLeI (k := k) (σ' := σ') (Y := radius y) (Yb := Yb) (Xb := Xb) (realInProof_139 := realInProof_139)
    (xNeZeroIsHomogeneousXNotMem := NumberFieldHeightOneSpectrum_36) (NF := radius lastCasesInProof_4) (o := o) (ε := (sc.T ^ c₁)⁻¹) (T := sc.T) (M := Fintype.card σ) (Θ := Θ) (c := c)
    (Pl := Fintype.card Pl) (lo := lo) (hi := hi) (ϖ := √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData))
    (q := √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData)) (g := g₄) (subalgebraInProof_3 := rangeIoi_4 sc.n st)
    (Dg := rangeIoi_10 e sc.n st - lo * rangeIoi_13 e sc.n st) (I := conePairing (D.saturatedFiltration.fiber ((s : ℚ), 1)) y) (I' := conePairing lastCasesInProof_4 y)
    (r := √(4 * dEqAdd * K)) (e₀ := 2 * (o + 4 * o) + √(8 * S * K))
    hk3 hLastCases_3 hLastCases hT hONonneg_2.le hPrimrecSuccIdentity hPowBound_115 (valueNonneg _) hYBound_3 hTBound_10 (Real.sqrt_nonneg _) hByIdentity_277 (Real.sqrt_nonneg _) hXLePow
    (Real.sqrt_nonneg _) hTBound_12 (hcaseImpl.imp id fun h => ⟨h.1, h.2.1⟩) hPowLeMul_6 (Nat.cast_nonneg _) hPl
    (by exact_mod_cast (by omega : 200 ≤ c)) hValueNeZero_16 hOneLeLo hlh hMulBound_60 rfl hg0 evalEvalInProof_15 (valueNonneg _) hNF (Real.sqrt_nonneg _) hr
    (by positivity) he₀ (by ring_nf; ring_nf at hfin'; linarith) hI
  linarith

end ArtinLSeries.BoxTileEstimates.BoxNeZeroTheory
