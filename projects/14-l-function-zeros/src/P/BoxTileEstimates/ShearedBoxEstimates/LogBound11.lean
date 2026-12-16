module

public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.BoxTileEstimates.ShearedBoxEstimates.ZModLeErr
public import P.BoxTileEstimates.ShearedBoxEstimates.FamBox
public import P.BoxTileEstimates.ShearedBoxEstimates.InjectiveLePow
public import P.BoxTileEstimates.ShearedBoxEstimates.LogBound2
public import P.BoxTileEstimates.ShearedBoxEstimates.PowLtOne
public import P.BoxTileEstimates.ShearedBoxEstimates.PowLeMatrix
public import P.BoxTileEstimates.ShearedBoxEstimates.DistLeSum
public import P.BoxTileEstimates.ShearedBoxEstimates.LamGe
public import P.BoxTileEstimates.ShearedBoxEstimates.MeasureTheoryBigOperators
public import P.BoxTileEstimates.ShearedBoxEstimates.PowIdentity
public import P.BoxTileEstimates.ShearedBoxEstimates.LocEqMeasure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

set_option maxHeartbeats 800000 in
theorem logBound_349 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (CoprimeSupportSupMatrixToEData : ℝ), 2 ≤ CoprimeSupportSupMatrixToEData → ArtinLSeriesCondition_2 e N 1 CoprimeSupportSupMatrixToEData → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : BinaryForms.Data w.A.M k, (∀ u, D.g u = zMod_9 (ν u)) → (∀ u, D.R u = R) →
      (∀ u, D.z u = BinaryForms.roundedTruncation R (σ' • (famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z))) →
      k * σ' * rangeIoi_4 sc.n st - rangeIoi_10 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤
        conePairing (D.saturatedFiltration.fiber ((s : ℚ), 1)) ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o))) := by
  obtain ⟨countableMvPolynomial, hM⟩ := IntCastEqIntCastIffDvdSubLeOneTheory.injectiveLePow_4 hS (c₁ + 10)
  obtain ⟨isAdicCompleteIdeal_2, hA⟩ := DivInvEqMulInvLeOneOfOneLeTheory.neZeroLeRationalPoint_2 hS (c₁ + 10)
  obtain ⟨cBImpl, hB⟩ := DivInvEqMulInvLeOneOfOneLeTheory.neZeroLeRationalPoint hS (c₁ + 10)
  obtain ⟨cN, hN⟩ := IntegralIccEqIntegralIocSetTheory.boxGt_3 hS (c₁ + 10)
  refine ⟨countableMvPolynomial + isAdicCompleteIdeal_2 + cBImpl + cN + 10 * c₁ + 400, ?_⟩
  intro c hc w sc g invLeInv hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hsetImpl lo hi hsupp hhi hlh CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound Θ hMBound_6 hΘ
    J k ν injectiveInProof_270 hk hkT realInProof_57 σ' hσ1 realInProof_65 hMulLeCard hΛ R hR1 ofComplexInProof_7 hR2Impl B' Z hBZ s realInProof_43 zMod_271 D hCastSuccIdentity hRMembership hDz
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hG1Impl : (1 : ℝ) ≤ sc.G := by linarith
  have hLastCases : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hLastCases_3 : (k : ℝ) ≤ sc.T := hkT.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hUX : IsUniformLocal fun o => zMod_2 (B' o) (Z o) := IsUniformLocal.comp hBZ boxGtZMod
  set J' := fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl with hJ'
  set y := (famBox e J' s).Y (fun o => zMod_2 (B' o) (Z o)) with hydef
  set X : Fin k → w.A.M.F := fun u => (famBox_4 e J' (ν u) N).Y (pairVariables B' Z) with hAlgebraMapEqEval
  set o : ℝ := (sc.T ^ (c₁ + 10))⁻¹ with inlLogInr
  have hONonneg_2 : 0 < o := inv_pos.2 (pow_pos (by linarith) _)
  have hPrimrecSuccIdentity : o ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
  have hPowBound_115 : o * sc.T ^ 10 ≤ (sc.T ^ c₁)⁻¹ := by
    have hT0Impl : sc.T ≠ 0 := by positivity
    rw [inlLogInr, pow_add]
    field_simp
    rfl
  have hw0 : 0 ≤ hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have eqvInProof_52 : ∀ u, w.IsHomogeneousSubalgebraCondition (X u) (sc.G ^ 4) (sc.G ^ 20) o := fun u =>
    hB c (by omega) w sc g invLeInv hG e st m l L q₀ N Q H hsetImpl J (ν u) (realInProof_57 u) _ hBZ
  have hAddLeFoldl : ∀ u : Fin k, ((fun _ => σ') u : ℝ) * ((fun _ => sc.G ^ 4) u + (fun _ => o) u) + 4 ≤ R := by
    intro u
    have h1 : (σ' : ℝ) * (sc.G ^ 4 + o) ≤ σ' * (sc.G ^ 4 + 1) := by gcongr
    have h2 : sc.G ^ 4 * 99 ≤ sc.G ^ 5 := by
      have : sc.G ^ 5 = sc.G ^ 4 * sc.G := by ring
      rw [this]; gcongr; linarith
    have h3 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ hG1Impl
    show (σ' : ℝ) * (sc.G ^ 4 + o) + 4 ≤ R
    nlinarith
  obtain ⟨D', hHC_2, hLastCases_5, hfin, hLastCases_4, padicNormInProof_2, hSLeUniv⟩ :=
    DistCommDistTheory.distLeSum_5 w D R hRMembership X (fun _ => σ') (fun _ => hσ1) (fun _ => sc.G ^ 4) (fun _ => sc.G ^ 20)
      (fun _ => o) eqvInProof_52 hAddLeFoldl hDz
  have hg' : ∀ u, D'.g u = zMod_9 (ν u) := fun u => by rw [hHC_2]; exact hCastSuccIdentity u
  have hDistIdentity_26 : ∀ u, dist (D'.z u) (σ' • X u) ≤ σ' * o + 4 := fun u => padicNormInProof_2 u
  have hValueNonneg : (0 : ℝ) ≤ σ' * o + 4 := by positivity
  have hDepGtIdentity := hM c (by omega) w sc g invLeInv hG e st m l L q₀ N Q H hsetImpl lo hi hsupp hhi hlh J ν injectiveInProof_270 hkT realInProof_57
    σ' hσ1 realInProof_65 hMulLeCard hΛ B' Z hBZ s realInProof_43 zMod_271 D' (σ' * o + 4) hValueNonneg hDistIdentity_26
  rw [← inlLogInr] at hDepGtIdentity
  have sqrtLog_7 := fun (u : ℤ) (hu : (|u| : ℝ) ≤ H) =>
    hN c (by omega) w sc g invLeInv hG e st m l L q₀ N Q H hsetImpl J u hu B' Z hBZ
  have hRangeIoiIdentity : radius y ^ 2 ≤ rangeIoi_4 sc.n st + o := by rw [inlLogInr]; exact (sqrtLog_7 s realInProof_43).1
  have hLogIdentity_196 : ∀ u, radius (X u) ^ 2 ≤ 2 * rangeIoi_4 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * o := fun u => by
    rw [inlLogInr]; exact (sqrtLog_7 (ν u) (realInProof_57 u)).2.1
  have hOneLeLo : (1 : ℝ) ≤ lo := hLastCases.trans realInProof_65
  obtain ⟨hsq, -, hPl, hLogLePow_12⟩ := RevMeasureTheoryTheory.rangeIoiLeCard (by omega : 1 ≤ c) hsetImpl hsupp hOneLeLo hhi
  have hcardTImpl : (Fintype.card σ : ℝ) ≤ sc.T := hsetImpl.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hSumMemUniv : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hsetImpl.hLogBound_3 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have hLogIdentity_3 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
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
  have hTT : sc.T ≤ sc.T ^ 2 / 100 := by nlinarith
  have hT2Impl : 0 ≤ sc.T ^ 2 := sq_nonneg _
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
  have hXLePow : realInProof_139 ≤ Xb := Real.sqrt_le_sqrt (by linarith)
  have hLeSqrtOfSqLeIdentity : ∀ u, radius (X u) ≤ Xb := fun u => Real.le_sqrt_of_sq_le (by
    have := hLogIdentity_196 u
    have : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    linarith)
  have hMulBound_54 : Yb ≤ 2 * Fintype.card σ * Θ := by
    rcases hcaseImpl with h0 | ⟨h1, hOneStrictBound_2, -⟩
    · have hs0 : rangeIoi_4 sc.n st ≤ 0 := by rw [h0] at hsq; simpa using hsq
      rw [h0]; simp only [mul_zero, zero_mul]
      rw [hYbEqLam, h0, add_zero]
      exact Real.sqrt_eq_zero'.2 hs0 |>.le
    · apply sqrtLeT _ _ (by positivity)
      have h2 : (Fintype.card σ : ℝ) * m ≤ Fintype.card σ * Θ := mul_le_mul_of_nonneg_left hMBound_6 (by linarith)
      have h3 : (1 : ℝ) ≤ 2 * Fintype.card σ * Θ := by
        have := one_le_mul_of_one_le_of_one_le h1 hOneStrictBound_2
        linarith
      have h4 : 2 * Fintype.card σ * Θ ≤ (2 * Fintype.card σ * Θ) ^ 2 := le_self_pow₀ h3 (by norm_num)
      have h5 : (Fintype.card σ : ℝ) ≤ Fintype.card σ * Θ := le_mul_of_one_le_right (by linarith) hOneStrictBound_2
      linarith
  set lastCasesInProof_4 := D'.saturatedFiltration.fiber ((s : ℚ), 1) with hCountSizeIdentity
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hNF : radius lastCasesInProof_4 ≤ k * (σ' * Xb + σ' * o + 4) := by
    refine (CardEqZeroIffUnivEqEmptyTheory.sumBound_58 D' hp0).trans ?_
    calc ∑ v, radius (D'.z v) ≤ ∑ _v : Fin k, (σ' * o + 4 + σ' * Xb) :=
          Finset.sum_le_sum fun v _ => CardEqZeroIffUnivEqEmptyTheory.addBound_216 (hDistIdentity_26 v) (hLeSqrtOfSqLeIdentity v)
      _ = k * (σ' * Xb + σ' * o + 4) := by simp; ring
  have hIdealInclusionIdentity_3 : radius lastCasesInProof_4 ≤ k * (σ' * sc.T + σ' + 4) := by
    refine hNF.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have h1 : (σ' : ℝ) * Xb ≤ σ' * sc.T := mul_le_mul_of_nonneg_left hByIdentity_277 (by positivity)
    have h2 : (σ' : ℝ) * o ≤ σ' := by
      have := mul_le_mul_of_nonneg_left hPrimrecSuccIdentity (by positivity : (0 : ℝ) ≤ σ'); simpa using this
    linarith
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
    have h1 : Real.log (1 + |x|) ≤ Real.log (2 * H) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have hLogBound_73 : ∀ v, Real.log (1 + |(ν v : ℝ)|) ≤ sc.T ^ 2 := fun v => logInProof_157 _ (realInProof_57 v)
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
    have h1 : D'.sumR ≤ k * R := by
      unfold BinaryForms.Data.sumR
      calc ∑ v, D'.R v ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => by rw [hLastCases_5]; exact (hRMembership v).le
        _ = k * R := by simp
    have h2 : dEqAdd ≤ (k : ℝ) * R := by rw [hSumIdentity_11]; exact_mod_cast h1
    exact h2.trans (mul_le_mul hLastCases_3 hR2Impl (Nat.cast_nonneg _) (by linarith))
  have hValueNonneg_125 : 0 ≤ ∑ v, w.d.D (D'.z v) := Finset.sum_nonneg fun v _ => ArakelovDegree.valueNonneg_4 w.d (hfin v)
  have hSLeMul_2 : ∑ v, w.d.D (D'.z v) ≤ k * (σ' * sc.G ^ 20) := by
    calc ∑ v, w.d.D (D'.z v) ≤ ∑ _v : Fin k, (σ' : ℝ) * sc.G ^ 20 := Finset.sum_le_sum fun v _ => hLastCases_4 v
      _ = k * (σ' * sc.G ^ 20) := by simp
  have hValueNonneg_23 : 0 < sc.ω.Λ := sc.ω.hValuePos_5
  have hsh : o + ((k : ℝ) + 1) ^ 2 * Real.log (2 * H) / sc.ω.Λ ≤
      (sc.T ^ (c₁ + 10))⁻¹ + (sc.T + 1) ^ 2 * (1 + sc.T) / sc.ω.Λ := by
    rw [← inlLogInr]
    have h1 : ((k : ℝ) + 1) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : ((k : ℝ) + 1) ^ 2 * Real.log (2 * H) ≤ (sc.T + 1) ^ 2 * (1 + sc.T) :=
      mul_le_mul h1 hLogEqBy_169 hLogEqLogNonneg_72 (by positivity)
    have h3 := div_le_div_of_nonneg_right h2 hValueNonneg_23.le
    linarith
  have hε := DivDivEqMulDivInvEqOneDivTheory.powLtOne_3 (o := o) (T := sc.T) (G := sc.G) (σ' := σ') (k := k) (dEqAdd := dEqAdd) (NF := radius lastCasesInProof_4)
    (S := S) (K := K) (Λ := sc.ω.Λ) (hSumEqBy := ∑ v, w.d.D (D'.z v)) (existsLinearMapMkContinuous := SubmoduleSystemSubCondition.existsLinearMapMkContinuous w D' sc.T)
    (frameIsForm := SubmoduleSystemSubCondition.logInProof_47 w D' sc.T) c₁ c hT hIndepGt hLastCases (Nat.cast_nonneg _) hLastCases_3 inlLogInr dirInProof_9 hCardLeR (valueNonneg _) hIdealInclusionIdentity_3
    rfl rfl hValueNonneg_125 hSLeMul_2 rfl rfl (by omega) hΛ hsh
  have hfin' := OnePointCoreTheory.powLeMatrix_16 w sc.ω D' ν hg' hfin hLogBound_73 s zMod_271 (logInProof_157 _ realInProof_43) hymImpl hyA hONonneg_2 hS hS' hK hDepGtIdentity hε
  clear_value K S dEqAdd
  rw [← hSumIdentity_11, ← hCountSizeIdentity] at hfin'
  have hr : √(4 * dEqAdd * K) ≤ o := by
    apply sqrtLeT _ _ hONonneg_2.le
    have : 0 ≤ S * K := by positivity
    linarith [hK.le]
  have he₀ : 2 * (o + 4 * o) + √(8 * S * K) ≤ 11 * o := by
    have : √(8 * S * K) ≤ o := by
      apply sqrtLeT _ _ hONonneg_2.le
      have : 0 ≤ dEqAdd * K := by positivity
      linarith [hK.le]
    linarith only [this]
  have hdist : dist (D.saturatedFiltration.fiber ((s : ℚ), 1)) lastCasesInProof_4 ≤ k * (3 * (σ' * o) + 10) := by
    have h := hSLeUniv ((s : ℚ), 1) hp0
    beta_reduce at h
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h
  have hI : conePairing lastCasesInProof_4 y - k * (3 * (σ' * o) + 10) * radius y ≤ conePairing (D.saturatedFiltration.fiber ((s : ℚ), 1)) y := by
    have h1 := matrixLeDist_2 y (D.saturatedFiltration.fiber ((s : ℚ), 1)) lastCasesInProof_4
    rw [matrixIdentity y, matrixIdentity y] at h1
    have h2 := (abs_le.mp h1).1
    have h3 : radius y * dist (D.saturatedFiltration.fiber ((s : ℚ), 1)) lastCasesInProof_4 ≤ radius y * (k * (3 * (σ' * o) + 10)) :=
      mul_le_mul_of_nonneg_left hdist (valueNonneg _)
    linarith only [h2, h3]
  exact HIOneLeMulOfOneLeOfOneLeTheory.logBound_55 (k := k) (σ' := σ') (Y := radius y) (Yb := Yb) (Xb := Xb) (NF := radius lastCasesInProof_4) (o := o)
    (T := sc.T) (M := Fintype.card σ) (Θ := Θ) (c := c) (Pl := Fintype.card Pl)
    (hw := hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData)) (subalgebraInProof_3 := rangeIoi_4 sc.n st) (Dg := rangeIoi_10 e sc.n st) (realInProof_139 := realInProof_139)
    hk1Impl hLastCases hT hONonneg_2.le hPrimrecSuccIdentity hPowBound_115 (valueNonneg _) hYBound_3 hTBound_10 (Real.sqrt_nonneg _) hByIdentity_277 (Real.sqrt_nonneg _) hXLePow
    (hcaseImpl.imp id fun h => ⟨h.1, h.2.1⟩) hMulBound_54 (Nat.cast_nonneg _) hPl (by exact_mod_cast (by omega : 60 ≤ c)) hw0
    (valueNonneg _) hNF (Real.sqrt_nonneg _) hr (by positivity) he₀ hfin' hI

end ArtinLSeries.BoxTileEstimates.BoxNeZeroTheory
