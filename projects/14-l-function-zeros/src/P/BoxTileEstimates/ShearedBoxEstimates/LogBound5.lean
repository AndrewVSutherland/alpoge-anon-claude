module

public import P.BoxTileEstimates.ShearedBoxEstimates.FamBox
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.BoxTileEstimates.ShearedBoxEstimates.RangeBound
public import P.BoxTileEstimates.ShearedBoxEstimates.ExistsNeZeroLog
public import P.BoxTileEstimates.ShearedBoxEstimates.ExistsNeZeroSubmodule2
public import P.BoxTileEstimates.ShearedBoxEstimates.LamGe
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound
public import P.GaloisPrimeEstimates.ParameterInequalities.CardGtInjOn
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone
public import P.RationalPointApproximation.RationalPointSteps.OnePoint
public import P.BoxTileEstimates.ShearedBoxEstimates.LogLePow2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.BoxTileEstimates.SubLeSubLeftLeOneTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArtinLSeries.BoxTileEstimates.BoxNeZeroTheory ZeroFreeHalfPlane.WiExistsFinSuccTheory
set_option maxHeartbeats 800000 in
open Classical in
theorem logBound_386 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (CoprimeSupportSupMatrixToEData : ℝ), 2 ≤ CoprimeSupportSupMatrixToEData → ArtinLSeriesCondition_2 e N 1 CoprimeSupportSupMatrixToEData → ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo →
      4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ (D : BinaryForms.Data w.A.M (k + 1)) (δ : ℝ), 0 ≤ δ →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z)) ≤ δ) →
      dist (D.z (Fin.last k)) (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (pairVariables (submoduleZMod_36 e v Z) (submoduleZMod_36 e v B'))) ≤ δ →
      sc.ω.EvalGtNcardCondition ((sc.T ^ c₁)⁻¹ + ((k : ℝ) + 2) ^ 2 * Real.log (2 * H) / sc.ω.Λ) fun P =>
        Function.Injective (fun u => ((ExistsFinSuccSumImageLeOfNonnegTheory.rangeBound ν v u : ℤ) : ZMod (P : ℕ))) ∧
        (∀ u, ((ExistsFinSuccSumImageLeOfNonnegTheory.rangeBound ν v u : ℤ) : ZMod (P : ℕ)) ≠ ((s : ℤ) : ZMod (P : ℕ))) ∧
        ∀ z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F,
          (∀ u, z (onePoint_8 P (ExistsFinSuccSumImageLeOfNonnegTheory.rangeBound ν v) u) = w.A.reduceFiltration P (D.z u)) →
          k * σ' * rangeIoi_4 sc.n st - rangeIoi_10 e sc.n st + lo * rangeIoi_13 e sc.n st - 2 * Fintype.card Pl -
              ((((k + 1) * δ + k * σ' * (sc.T ^ c₁)⁻¹ +
                    lo * (√(Fintype.card σ : ℝ) * Θ * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + (sc.T ^ c₁)⁻¹)) *
                  √(rangeIoi_4 sc.n st + Fintype.card σ)) +
                (sc.T ^ c₁)⁻¹ * (k * (σ' * (√(2 * rangeIoi_4 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
                    (sc.T ^ c₁)⁻¹)) + lo * (√(2 * ∑ α, Real.log (Q α)) +
                    √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + (sc.T ^ c₁)⁻¹))) ≤
            conePairing (frobeniusLimit (P : ℕ) (Finset.univ.image (onePoint_8 P (ExistsFinSuccSumImageLeOfNonnegTheory.rangeBound ν v))) z ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)))
              (w.A.reduceFiltration P ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o)))) := by
  obtain ⟨algebraMapInProof, hL⟩ := MulInvLeIffDenseTheory.existsNeZeroSubmodule_2 hS (c₁ + 1)
  obtain ⟨matrixInProof_11, hR⟩ := ProdShearFilterFalseOfMemTheory.existsNeZeroLog_10 hS (c₁ + 1)
  obtain ⟨cN, hN⟩ := IntegralIccEqIntegralIocSetTheory.boxGt_3 hS c₁
  obtain ⟨cUImpl, hU⟩ := IntegralIccEqIntegralIocSetTheory.lamGe
  refine ⟨algebraMapInProof + matrixInProof_11 + cN + cUImpl + 20, ?_⟩
  intro c hc w sc g invLeInv hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hsetImpl lo hi hsupp hhi hlh
    CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound Θ hΘ J k ν injectiveInProof_270 hk3 hkT realInProof_57 σ' hσ1 realInProof_65 hMulLeCard hWithTopIdentity_2 B' Z hBZ s realInProof_43 zMod_271 v hvImpl hVDistinct hsvImpl D δ hδ hD hFactorialIdentity
  have hT := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hIndepGt := sc.maxBound
  have hε0 : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := inv_nonneg.2 (pow_nonneg hT0Impl.le _)
  have hSubMemPow : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
  have hε'0 : (0 : ℝ) ≤ (sc.T ^ (c₁ + 1))⁻¹ := inv_nonneg.2 (pow_nonneg hT0Impl.le _)
  have hTi : sc.T⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hT0Impl (by norm_num)]
    linarith
  have hε2 : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have := mul_le_mul_of_nonneg_left hTi hε0
    linarith
  have hOneLeMul_9 : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by linarith
  have hSubMemPow_2 : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := hOneLeMul_9.trans hSubMemPow
  have hR' := invLeInv
  unfold ParWidthFactorialBoundTestData SubringOrderExponentTestData at hR'
  obtain ⟨⟨-, -⟩, -, -, hPowBound_72, -, -, -, -, hOneIdentity_12⟩ := hR'
  have filterInProof_54 := g.hValuePos
  have isPreconnectedInProof_12 : sc.T ≤ sc.T ^ c := le_self_pow₀ coefficientNormInProof (by omega)
  have hAddBound_15 : 1 < g.β := by linarith
  have hTBound_2 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 : ℝ) / 100 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hExpEqBy_9 : (k : ℝ) ≤ sc.T := hkT.trans hTBound_2
  have hCardEqCardLeOfInjective : (Fintype.card σ : ℝ) ≤ sc.T := hsetImpl.card_le.trans hTBound_2
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have algebraMapInProof_146 : (0 : ℝ) ≤ σ' := σ'.2
  have hEquivMapDomain : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hOneLeLo : (1 : ℝ) ≤ lo := le_trans hEquivMapDomain realInProof_65
  have hLoNonneg_2 : (0 : ℝ) ≤ lo := by linarith
  have hHiNonneg : (0 : ℝ) ≤ hi := by linarith
  set X : ℝ := (σ' : ℝ) * sc.G * sc.T with hAlgebraMapEqEval
  have hClosedBallMembership : 0 ≤ X := mul_nonneg (mul_nonneg algebraMapInProof_146 (by linarith)) hT0Impl.le
  have hNormLeT : sc.T ^ 2 ≤ X := by
    have : sc.T * sc.T ≤ X := by
      rw [hAlgebraMapEqEval]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hEquivMapDomain, hIndepGt, hT0Impl]) hT0Impl.le
    linarith only [this]
  have hHomogeneous_2 : (σ' : ℝ) * sc.T ≤ X := by
    have : (σ' : ℝ) * 1 ≤ σ' * sc.G := mul_le_mul_of_nonneg_left (by linarith) algebraMapInProof_146
    rw [hAlgebraMapEqEval]
    exact mul_le_mul_of_nonneg_right (by linarith only [this]) hT0Impl.le
  have hX1 : (1 : ℝ) ≤ X := by nlinarith only [hNormLeT, coefficientNormInProof]
  have varsX : (σ' : ℝ) * sc.T * sc.T ^ 4 ≤ X ^ 3 := by
    have h1 : sc.T ^ 4 ≤ X ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hNormLeT 2
      rwa [← pow_mul] at this
    calc (σ' : ℝ) * sc.T * sc.T ^ 4 ≤ X * X ^ 2 := mul_le_mul hHomogeneous_2 h1 (by positivity) hClosedBallMembership
      _ = X ^ 3 := by ring
  have expInProof_149 := hsetImpl.oneBound_4
  have hLogNonneg : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hΛ := sc.ω.hValuePos_5
  have hInjectiveGt := LastCasesLastTheory.logNeZMod sc.ω ν injectiveInProof_270 expInProof_149 realInProof_57 s realInProof_43 zMod_271 v hvImpl hVDistinct hsvImpl
  have hCarrierBound : ∀ α, Real.log (Q α) ≤ min Θ sc.T := fun α =>
    le_min (hΘ α) ((hsetImpl.hLogBound_3 α).trans (by linarith))
  have hM1 := hL c (by omega) w sc g invLeInv hG e st m l L q₀ N Q H hsetImpl J ν hkT realInProof_57 s realInProof_43 B' Z hBZ
  have hM2 := hR c (by omega) w sc g invLeInv hG e st m l L q₀ N Q H hsetImpl CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound (min Θ sc.T) hCarrierBound B' Z hBZ v hvImpl
  obtain ⟨heq1, -⟩ := hU c (by omega) w sc g invLeInv hG e st m l L q₀ N Q H hsetImpl B' Z hBZ v hvImpl 1
  simp only [one_smul] at heq1
  clear hL hR hU
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hM1 hM2) hInjectiveGt) ?_ ?_
  · linarith
  rintro P errInProof_14 ⟨⟨m1, prodEqMul⟩, hinj, hNeInProof⟩
  refine ⟨hinj, hNeInProof, fun z hz => ?_⟩
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have naturalInProof_35 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P errInProof_14
  have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have hYBound : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P errInProof_14).2
  have hPropDecidable : sc.lo ≤ ((P : ℕ) : ℝ) := (sc.existsComputableEffectiveCase P errInProof_14).1
  have finsuppSingle_53 : ∀ A : ℝ, 0 ≤ A → 2 * A ≤ X ^ 3 → A ≤ ((P : ℕ) : ℝ) := by
    intro A hA h
    have h1 : (2 * A) ^ 2 ≤ (X ^ 3) ^ 2 := pow_le_pow_left₀ (by linarith) h 2
    have h2 : (X ^ 3) ^ 2 ≤ X ^ c := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hX1 (by omega)
    have h3 : sc.Y ^ 2 ≤ (2 * ((P : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h4 := sc.powBoundInProof_91
    nlinarith only [h1, h2, h3, h4, hWithTopIdentity_2, hA, hP0]
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have hUX : IsUniformLocal fun o => zMod_2 (B' o) (Z o) := IsUniformLocal.comp hBZ boxGtZMod
  have inlInProof_57 := sc.valuePos_2
  have hτ1 : sc.τ ≤ 1 := by
    have he := sc.valuePos
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le hT0Impl.le
    have h1Impl : 1 / sc.T ≤ 1 := by rw [div_le_one hT0Impl]; linarith
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one hT0Impl]; linarith [sc.addLeLog]
    exact sc.hPowBound_2.trans (pow_le_one₀ h0 h1)
  have hle : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.τ * Q α := fun α => by
    have h10Impl := (J α).hat
    have h2 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 hYBound _
    have hY0Impl : 0 ≤ sc.Y ^ sc.n := le_trans (pow_nonneg hP0 _) h2
    push_cast
    linarith
  have hm : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
    have h1 := hle α
    have hq0Impl : (0 : ℝ) ≤ Q α := Nat.cast_nonneg _
    have h2 : sc.τ * Q α ≤ Q α := mul_le_of_le_one_left hq0Impl hτ1
    exact_mod_cast h1.trans h2
  obtain ⟨E, squarefreeInProof_10, hOneLeMul_5⟩ := zModLePow_2 (X := fun α o => zMod_2 (B' o) (Z o) α) hUX hm
  have idealSpan_49 : SubmoduleCondition_2 sc.τ E (fun α => lieLeNorm fun o => zMod_2 (B' o) (Z o) α) := by
    refine ⟨squarefreeInProof_10, fun α => (hOneLeMul_5 α).trans ?_⟩
    have hq0Impl : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    rw [div_le_iff₀ hq0Impl]
    exact hle α
  obtain ⟨hx, -, hy⟩ := m1 naturalInProof_35 E idealSpan_49
  obtain ⟨ev, logHeightLeFinrank, hDerivativeEqEvalEval⟩ := prodEqMul naturalInProof_35 E idealSpan_49
  rw [heq1] at hDerivativeEqEvalEval
  have hst : ∀ α, MeasurableCondition sc.n (st α) := fun α => by
    obtain ⟨h1, h2, h3, h4⟩ := hsetImpl.of_applyInProof α
    exact ⟨h1, h2, h3, fun j hj => h4 j (le_trans hsetImpl.depth hj)⟩
  have hs1' : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < hi + 1 := by
    intro α j μ hNeInProof
    obtain ⟨i, -, hi'⟩ := hsetImpl.supp α j μ hNeInProof
    simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hi'
    have hexpImpl : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.hValuePos_2.le)
    have h1 : g.β * 1 ≤ g.β * Real.exp (i * g.η) := mul_le_mul_of_nonneg_left hexpImpl filterInProof_54.le
    exact ⟨by linarith [hi'.1], by linarith [(hsupp α j μ hNeInProof).2]⟩
  have hn0Impl : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.nBound
  have hHahnSeriesIdentity : 1 ≤ Real.log sc.Y := by
    have h3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have hdimLe : (3 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ (P : ℕ) by omega)
    have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ sc.Y by linarith)
    rwa [Real.log_exp] at this
  have hLogBound_39 : (sc.n : ℝ) ≤ sc.T := by nlinarith only [sc.hLogLeT, hHahnSeriesIdentity, hn0Impl]
  have hLogLeT_2 : hi ≤ σ' * sc.T / 4 := by
    have := mul_le_mul_of_nonneg_right hExpEqBy_9 algebraMapInProof_146
    linarith only [this, hMulLeCard]
  have hp : 16 * (sc.n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ) := by
    refine finsuppSingle_53 _ (mul_nonneg (by positivity) hHiNonneg) ?_
    have a1 : 16 * (sc.n : ℝ) ^ 2 ≤ 16 * sc.T ^ 2 := by nlinarith only [hLogBound_39, hn0Impl]
    have a2 : 16 * (sc.n : ℝ) ^ 2 * (k + 2) ≤ 16 * sc.T ^ 2 * (3 * sc.T) :=
      mul_le_mul a1 (by linarith) (by linarith) (by positivity)
    have a3 := mul_le_mul a2 hLogLeT_2 hHiNonneg (mul_nonneg (by positivity) (by linarith))
    have e3Impl : 16 * sc.T ^ 2 * (3 * sc.T) * (σ' * sc.T / 4) = 12 * (σ' * sc.T ^ 4) := by ring
    have e4 : (σ' : ℝ) * sc.T * sc.T ^ 4 = sc.T * (σ' * sc.T ^ 4) := by ring
    have h5 : 0 ≤ (σ' : ℝ) * sc.T ^ 4 := by positivity
    nlinarith only [a3, e3Impl, e4, h5, varsX, hT]
  have hAddEqBy_49 : hi + 1 ≤ ((P : ℕ) : ℝ) := by
    have h1 : (32 : ℝ) ≤ 16 * (sc.n : ℝ) ^ 2 * (k + 2) := by
      nlinarith only [hn1, hk0Impl, mul_nonneg (sq_nonneg (sc.n : ℝ)) hk0Impl]
    have h2 := mul_le_mul_of_nonneg_right h1 hHiNonneg
    linarith
  have hsq : rangeIoi_4 sc.n st ≤ Fintype.card σ * m :=
    IntegralIccEqIntegralIocSetTheory.cardBound_112 hsetImpl.of_applyInProof hsetImpl.le_one (by linarith : (0 : ℝ) < lo) hsupp hhi
  have hMulLeT : (m : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hsetImpl.depth) hLogBound_39
  have hSqrtEqMulSelfSqrt : rangeIoi_4 sc.n st ≤ sc.T ^ 2 := by
    have := mul_le_mul hCardEqCardLeOfInjective hMulLeT (Nat.cast_nonneg _) hT0Impl.le
    nlinarith only [this, hsq]
  have hLogLePow_12 : ∑ α, Real.log (Q α) ≤ sc.T ^ 2 := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hsetImpl.hLogBound_3 α
      _ = Fintype.card σ * (sc.T / 100) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ 2 := by nlinarith only [hCardEqCardLeOfInjective, hT0Impl, hT]
  have haN : √(2 * rangeIoi_4 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) ≤ 3 * sc.T := by
    calc √(2 * rangeIoi_4 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) ≤ √((3 * sc.T) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [hSqrtEqMulSelfSqrt, hLogLePow_12, hCardEqCardLeOfInjective, coefficientNormInProof])
      _ = 3 * sc.T := Real.sqrt_sq (by linarith)
  have fixInProof_2 : √(2 * ∑ α, Real.log (Q α)) ≤ 2 * sc.T := by
    calc √(2 * ∑ α, Real.log (Q α)) ≤ √((2 * sc.T) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [hLogLePow_12, coefficientNormInProof])
      _ = 2 * sc.T := Real.sqrt_sq (by linarith)
  have hnx : ∀ u, radius (w.A.reduceFiltration P ((famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z))) ≤
      √(2 * rangeIoi_4 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) := by
    intro u
    rw [ArithmeticGaussianGeometry.resIdentity_3]
    rcases isEmpty_or_nonempty σ with valuationCondition_93 | valuationCondition_93
    · have hQs : Subsingleton (Box Q) := ⟨fun a b => funext fun α => isEmptyElim α⟩
      have h1 : (fun o => (pairVariables B' Z o).1) = fun _ => (fun α => isEmptyElim α : Box Q) := by
        funext o
        exact Subsingleton.elim _ _
      have h0 : (famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z) = 0 := by
        show (FamilyOperations.comapSubmodule (fun V : Box Q × Box N => zMod_2 V.1 V.2) boxGtZMod
            (famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u))).Y (pairVariables B' Z) ⊞₂
            (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => (pairVariables B' Z o).1) = 0
        rw [h1, valueEqZero_20, RadialMetricAction.valueEqZero_10, boxEqTop]
        show FamImpl.spanUniv_5 _ _ = 0
        simp [FamImpl.spanUniv_5, boxSum, Finset.univ_eq_empty]
      rw [h0]
      simp [radius]
    · have h := (hN c (by omega) w sc g invLeInv hG e st m l L q₀ N Q H hsetImpl J (ν u) (realInProof_57 u) B' Z hBZ).2.1
      have hc1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have hynImpl : radius (w.A.reduceFiltration P ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o)))) ≤
      √(rangeIoi_4 sc.n st + Fintype.card σ) := by
    rw [ArithmeticGaussianGeometry.resIdentity_3]
    rcases isEmpty_or_nonempty σ with valuationCondition_93 | valuationCondition_93
    · have h0 : (famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o)) = 0 := by
        show FamImpl.spanUniv_5 _ _ = 0
        simp [FamImpl.spanUniv_5, boxSum, Finset.univ_eq_empty]
      rw [h0]
      simp [radius]
    · have h := (hN c (by omega) w sc g invLeInv hG e st m l L q₀ N Q H hsetImpl J s realInProof_43 B' Z hBZ).1
      have hc1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have hResBound : radius (w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry (pairVariables (submoduleZMod_36 e v Z) (submoduleZMod_36 e v B')))) ≤
      √(2 * ∑ α, Real.log (Q α)) := by
    rw [ArithmeticGaussianGeometry.resIdentity_3]
    obtain ⟨-, -, h0, h1⟩ := hN c (by omega) w sc g invLeInv hG e st m l L q₀ N Q H hsetImpl J s realInProof_43 B' Z hBZ
    rcases hvImpl with rfl | rfl
    · exact (le_abs_self _).trans (Real.abs_le_sqrt h0)
    · exact (le_abs_self _).trans (Real.abs_le_sqrt h1)
  clear hN
  have hValueNeZero_16 : 0 ≤ √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) := Real.sqrt_nonneg _
  have hLogEqBy_136 : √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) ≤ 4 := by
    have hJ0Impl : (0 : ℝ) < CoprimeSupportSupMatrixToEData := by linarith
    have h1 : Real.log CoprimeSupportSupMatrixToEData ≤ CoprimeSupportSupMatrixToEData := (Real.log_le_sub_one_of_pos hJ0Impl).trans (by linarith)
    have h2 : 10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData ≤ 4 ^ 2 := by
      rw [div_le_iff₀ hJ0Impl]; nlinarith
    calc √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) ≤ √(4 ^ 2) := Real.sqrt_le_sqrt h2
      _ = 4 := Real.sqrt_sq (by norm_num)
  have hSBound_9 : √(Fintype.card σ : ℝ) ≤ sc.T := by
    calc √(Fintype.card σ : ℝ) ≤ √(sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hCardEqCardLeOfInjective, coefficientNormInProof])
      _ = sc.T := Real.sqrt_sq hT0Impl.le
  have hCardEqBy_162 : 0 ≤ √(Fintype.card σ : ℝ) * Θ := by
    rcases isEmpty_or_nonempty σ with valuationCondition_93 | valuationCondition_93
    · simp [Fintype.card_eq_zero]
    · obtain ⟨α⟩ := valuationCondition_93
      have hq : (1 : ℝ) ≤ Q α := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (Q α))
      exact mul_nonneg (Real.sqrt_nonneg _) ((Real.log_nonneg hq).trans (hΘ α))
  have hCardIdentity_85 : 0 ≤ √(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + (sc.T ^ (c₁ + 1))⁻¹ :=
    dist_nonneg.trans hDerivativeEqEvalEval
  have hCardBound_24 : √(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + (sc.T ^ (c₁ + 1))⁻¹ ≤
      √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + (sc.T ^ c₁)⁻¹ := by
    have h1 : √(Fintype.card σ : ℝ) * min Θ sc.T ≤ √(Fintype.card σ : ℝ) * Θ :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.sqrt_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right h1 hValueNeZero_16
    linarith
  have hCardBound_22 : √(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + (sc.T ^ (c₁ + 1))⁻¹ ≤
      5 * sc.T ^ 2 := by
    have a1 : √(Fintype.card σ : ℝ) * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) ≤ sc.T * 4 :=
      mul_le_mul hSBound_9 hLogEqBy_136 hValueNeZero_16 hT0Impl.le
    have a2 : (√(Fintype.card σ : ℝ) * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData)) * min Θ sc.T ≤
        (√(Fintype.card σ : ℝ) * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData)) * sc.T :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg (Real.sqrt_nonneg _) hValueNeZero_16)
    have a3 := mul_le_mul_of_nonneg_right a1 hT0Impl.le
    have e1 : √(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) =
        (√(Fintype.card σ : ℝ) * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData)) * min Θ sc.T := by ring
    nlinarith only [a2, a3, e1, hSubMemPow_2, coefficientNormInProof]
  have hbig : 8 * √(sc.n : ℝ) * (σ' * ∑ u, (radius (w.A.reduceFiltration P ((famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y
      (pairVariables B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) + lo * (radius (w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry
      (pairVariables (submoduleZMod_36 e v Z) (submoduleZMod_36 e v B')))) + (√(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) +
      (sc.T ^ (c₁ + 1))⁻¹))) ≤ (P : ℕ) := by
    have hclosedInProof : ∑ u, (radius (w.A.reduceFiltration P ((famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y
        (pairVariables B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) ≤ 4 * sc.T ^ 2 := by
      have h1 : ∑ u, (radius (w.A.reduceFiltration P ((famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y
          (pairVariables B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) ≤ ∑ _u : Fin k, (3 * sc.T + 1) :=
        Finset.sum_le_sum fun u _ => add_le_add ((hnx u).trans haN) hSubMemPow_2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_right hExpEqBy_9 (show (0 : ℝ) ≤ 3 * sc.T + 1 by linarith)
      have e1 : sc.T * (3 * sc.T + 1) = 3 * sc.T ^ 2 + sc.T := by ring
      have h3 : sc.T ≤ sc.T ^ 2 := by nlinarith only [coefficientNormInProof]
      linarith
    have hT2Impl : 2 * sc.T ≤ sc.T ^ 2 := by nlinarith only [hT]
    have hLogLeLx : radius (w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry (pairVariables (submoduleZMod_36 e v Z) (submoduleZMod_36 e v B')))) +
        (√(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + (sc.T ^ (c₁ + 1))⁻¹) ≤ 6 * sc.T ^ 2 := by
      linarith only [hResBound, fixInProof_2, hCardBound_22, hT2Impl]
    have hsn : √(sc.n : ℝ) ≤ sc.T := by
      calc √(sc.n : ℝ) ≤ √(sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hLogBound_39, coefficientNormInProof])
        _ = sc.T := Real.sqrt_sq hT0Impl.le
    exact LastCasesLastTheory.logLePow_3 hT algebraMapInProof_146 hLoNonneg_2 (hlh.trans hLogLeT_2) hsn hclosedInProof hLogLeLx varsX (Real.sqrt_nonneg _) finsuppSingle_53
  have hzx : ∀ u : Fin k, dist (z (onePoint_8 P (ExistsFinSuccSumImageLeOfNonnegTheory.rangeBound ν v) u.castSucc))
      (σ' • w.A.reduceFiltration P ((famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z))) ≤ δ := by
    intro u
    rw [hz u.castSucc, ← ArithmeticGaussianGeometry.resIdentity]
    exact (w.distBound_9 P _ _).trans (hD u)
  have hz₀ : dist (z (onePoint_8 P (ExistsFinSuccSumImageLeOfNonnegTheory.rangeBound ν v) (Fin.last k)))
      (lo.toNNReal • w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry (pairVariables (submoduleZMod_36 e v Z) (submoduleZMod_36 e v B')))) ≤ δ := by
    rw [hz (Fin.last k), ← ArithmeticGaussianGeometry.resIdentity]
    exact (w.distBound_9 P _ _).trans hFactorialIdentity
  have key := ExistsFinSuccSumImageLeOfNonnegTheory.cardLeMatrix_8 w e st sc.n hst hsetImpl.finsuppEqAdd hsetImpl.le_one hsupp hOneLeLo hlh hhi hs1' P naturalInProof_35 hAddEqBy_49
    E squarefreeInProof_10 hk3 ν v hinj s (fun u h => hNeInProof u h.symm) σ' hσ1 realInProof_65
    (fun u => w.A.reduceFiltration P ((famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z)))
    (w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry (pairVariables (submoduleZMod_36 e v Z) (submoduleZMod_36 e v B'))))
    (w.A.reduceFiltration P ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o))))
    (δ := δ) hx ⟨ev, logHeightLeFinrank, hDerivativeEqEvalEval⟩ hy z hzx hz₀ hp hbig
  refine le_trans (sub_le_sub_left (add_le_add ?_ ?_) _) key
  · have hC0Impl : 0 ≤ ((k : ℝ) + 1) * δ + k * σ' * (sc.T ^ (c₁ + 1))⁻¹ + lo *
        (√(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + (sc.T ^ (c₁ + 1))⁻¹) :=
      add_nonneg (add_nonneg (mul_nonneg (by positivity) hδ) (mul_nonneg (mul_nonneg hk0Impl algebraMapInProof_146) hε'0))
        (mul_nonneg hLoNonneg_2 hCardIdentity_85)
    refine (mul_le_mul_of_nonneg_left hynImpl hC0Impl).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have h1 := mul_le_mul_of_nonneg_left hOneLeMul_9 (mul_nonneg hk0Impl algebraMapInProof_146)
    have h2 := mul_le_mul_of_nonneg_left hCardBound_24 hLoNonneg_2
    linarith
  · have hS : σ' * ∑ u, (radius (w.A.reduceFiltration P ((famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y
        (pairVariables B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) ≤
        k * (σ' * (√(2 * rangeIoi_4 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) + (sc.T ^ c₁)⁻¹)) := by
      have h1 : ∑ u, (radius (w.A.reduceFiltration P ((famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y
          (pairVariables B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) ≤
          k * (√(2 * rangeIoi_4 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) + (sc.T ^ c₁)⁻¹) := by
        calc _ ≤ ∑ _u : Fin k, (√(2 * rangeIoi_4 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
              (sc.T ^ c₁)⁻¹) := Finset.sum_le_sum fun u _ => add_le_add (hnx u) hOneLeMul_9
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 := mul_le_mul_of_nonneg_left h1 algebraMapInProof_146
      have e1 : (σ' : ℝ) * (k * (√(2 * rangeIoi_4 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
          (sc.T ^ c₁)⁻¹)) = k * (σ' * (√(2 * rangeIoi_4 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
          (sc.T ^ c₁)⁻¹)) := by ring
      linarith
    have hL2 := mul_le_mul_of_nonneg_left (add_le_add hResBound hCardBound_24) hLoNonneg_2
    have hS0 : 0 ≤ k * (σ' * (√(2 * rangeIoi_4 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
        (sc.T ^ c₁)⁻¹)) + lo * (√(2 * ∑ α, Real.log (Q α)) +
        √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + (sc.T ^ c₁)⁻¹) := by
      have h1 : 0 ≤ √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) := mul_nonneg hCardEqBy_162 hValueNeZero_16
      have h2 : 0 ≤ √(2 * ∑ α, Real.log (Q α)) := Real.sqrt_nonneg _
      have h3 : 0 ≤ √(2 * rangeIoi_4 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) := Real.sqrt_nonneg _
      exact add_nonneg (mul_nonneg hk0Impl (mul_nonneg algebraMapInProof_146 (by linarith))) (mul_nonneg hLoNonneg_2 (by linarith))
    have e2 : lo * (√(2 * ∑ α, Real.log (Q α)) + (√(Fintype.card σ : ℝ) * Θ * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) +
        (sc.T ^ c₁)⁻¹)) = lo * (√(2 * ∑ α, Real.log (Q α)) +
        √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + (sc.T ^ c₁)⁻¹) := by ring
    refine (mul_le_mul_of_nonneg_left ?_ hε'0).trans (mul_le_mul_of_nonneg_right hOneLeMul_9 hS0)
    linarith

end ArtinLSeries.BoxTileEstimates.SubLeSubLeftLeOneTheory
