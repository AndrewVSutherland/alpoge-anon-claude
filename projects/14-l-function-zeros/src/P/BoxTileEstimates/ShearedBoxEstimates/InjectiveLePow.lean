module

public import P.BoxTileEstimates.ShearedBoxEstimates.RangeIoiLeMatrix
public import P.BoxTileEstimates.ShearedBoxEstimates.UnivLeMatrix
public import P.BoxTileEstimates.ShearedBoxEstimates.ExistsNeZeroSubmodule2
public import P.BoxTileEstimates.ShearedBoxEstimates.LamGe
public import P.BoxTileEstimates.ShearedBoxEstimates.ResLeMatrix
public import P.RationalPointApproximation.RationalPointSteps.OnePoint
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.IntCastEqIntCastIffDvdSubLeOneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArtinLSeries.BoxTileEstimates.BoxNeZeroTheory ZeroFreeHalfPlane.WiExistsFinSuccTheory

set_option maxHeartbeats 800000 in
open Classical in
theorem injectiveLePow_4 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ (D : BinaryForms.Data w.A.M k) (δ : ℝ), 0 ≤ δ →
      (∀ u, dist (D.z u) (σ' • (famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z)) ≤ δ) →
      sc.ω.EvalGtNcardCondition ((sc.T ^ c₁)⁻¹ + ((k : ℝ) + 1) ^ 2 * Real.log (2 * H) / sc.ω.Λ) fun P =>
        Function.Injective (fun v => (ν v : ZMod P)) ∧ (∀ v, (ν v : ZMod P) ≠ (s : ZMod P)) ∧
        ∀ z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F, (∀ v, z (onePoint_8 P ν v) = w.A.reduceFiltration P (D.z v)) →
          k * σ' * rangeIoi_4 sc.n st - rangeIoi_10 e sc.n st - 2 * Fintype.card Pl -
              (k * (δ + σ' * (sc.T ^ c₁)⁻¹) * √(rangeIoi_4 sc.n st + Fintype.card σ) +
                (sc.T ^ c₁)⁻¹ * (k * (σ' * (√(2 * rangeIoi_4 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
                  (sc.T ^ c₁)⁻¹)))) ≤
            conePairing (frobeniusLimit (P : ℕ) (Finset.univ.image (onePoint_8 P ν)) z ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)))
              (w.A.reduceFiltration P ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o)))) := by
  obtain ⟨algebraMapInProof, hL⟩ := MulInvLeIffDenseTheory.existsNeZeroSubmodule_2 hS c₁
  obtain ⟨cN, hN⟩ := IntegralIccEqIntegralIocSetTheory.boxGt_3 hS c₁
  refine ⟨algebraMapInProof + cN + 20, ?_⟩
  intro c hc w sc g invLeInv hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hsetImpl lo hi hsupp hhi hlh
    J k ν injectiveInProof_270 hkT realInProof_57 σ' hσ1 realInProof_65 hMulLeCard hWithTopIdentity_2 B' Z hBZ s realInProof_43 zMod_271 D δ hδ hD
  have hT := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hIndepGt := sc.maxBound
  have hε0 : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := inv_nonneg.2 (pow_nonneg hT0Impl.le _)
  have hSubMemPow : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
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
  have hLogEqDivNonneg : 0 ≤ Real.log (2 * H) / sc.ω.Λ := div_nonneg hLogNonneg hΛ.le
  have hdiff : ∀ a b : ℤ, (|a| : ℝ) ≤ H → (|b| : ℝ) ≤ H → a ≠ b →
      sc.ω.EvalGtNcardCondition (Real.log (2 * H) / sc.ω.Λ) fun P => ¬ ((P : ℕ) : ℤ) ∣ (a - b) := by
    intro a b ha hb hab
    have hNeInProof : a - b ≠ 0 := sub_ne_zero.mpr hab
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (ZeroFreeHalfPlane.ProdPrimesDvdProdImageTheory.logLeSubmodule_2 sc.ω hNeInProof) ?_ (fun P _ h => h)
    have h1 : (0 : ℝ) < |((a - b : ℤ) : ℝ)| := abs_pos.mpr (by exact_mod_cast hNeInProof)
    have h2 : |((a - b : ℤ) : ℝ)| ≤ 2 * H := by
      push_cast
      calc |(a : ℝ) - b| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_sub _ _
        _ ≤ 2 * H := by linarith
    exact div_le_div_of_nonneg_right (Real.log_le_log h1 h2) hΛ.le
  have hM2 := TotalDegreeRegularCondition.inductionOnEmptyMem sc.ω (Finset.univ.filter fun i : Fin k × Fin k => i.1 ≠ i.2)
    (fun _ => Real.log (2 * H) / sc.ω.Λ) (fun i P => ¬ ((P : ℕ) : ℤ) ∣ (ν i.1 - ν i.2))
    fun i hi => hdiff _ _ (realInProof_57 _) (realInProof_57 _) fun h => (Finset.mem_filter.1 hi).2 (injectiveInProof_270 h)
  have hM3 := TotalDegreeRegularCondition.inductionOnEmptyMem sc.ω (Finset.univ : Finset (Fin k))
    (fun _ => Real.log (2 * H) / sc.ω.Λ) (fun u P => ¬ ((P : ℕ) : ℤ) ∣ (s - ν u))
    fun u _ => hdiff _ _ realInProof_43 (realInProof_57 u) (zMod_271 u)
  have hM1 := hL c (by omega) w sc g invLeInv hG e st m l L q₀ N Q H hsetImpl J ν hkT realInProof_57 s realInProof_43 B' Z hBZ
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hM1 hM2) hM3) ?_ ?_
  · rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter fun i : Fin k × Fin k => i.1 ≠ i.2).card : ℝ) ≤ (k : ℝ) * k := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin k × Fin k)) (fun i => i.1 ≠ i.2)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
      exact_mod_cast this
    have e1 : ((k : ℝ) + 1) ^ 2 * Real.log (2 * H) / sc.ω.Λ =
        ((k : ℝ) + 1) ^ 2 * (Real.log (2 * H) / sc.ω.Λ) := by ring
    rw [e1]
    nlinarith only [mul_le_mul_of_nonneg_right hcard hLogEqDivNonneg, mul_nonneg (by linarith : (0 : ℝ) ≤ k + 1) hLogEqDivNonneg]
  rintro P errInProof_14 ⟨⟨hlab, hs1⟩, hs2Impl⟩
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have naturalInProof_35 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P errInProof_14
  have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have hinj : Function.Injective fun u => ((ν u : ℤ) : ZMod (P : ℕ)) := by
    intro u v huv
    by_contra hNeInProof
    exact hs1 (v, u) (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hNeInProof h.symm⟩)
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 huv)
  refine ⟨hinj, fun v h => hs2Impl v (Finset.mem_univ v) ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h), ?_⟩
  intro z hz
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
  obtain ⟨hx, -, hy⟩ := hlab naturalInProof_35 E idealSpan_49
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
  have hsize : 8 * √(sc.n : ℝ) * (k * (σ' * (√(2 * rangeIoi_4 sc.n st + 2 * ∑ α, Real.log (Q α) +
      2 * Fintype.card σ) + (sc.T ^ c₁)⁻¹))) ≤ (P : ℕ) := by
    have inlInr : 0 ≤ √(2 * rangeIoi_4 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) + (sc.T ^ c₁)⁻¹ :=
      add_nonneg (Real.sqrt_nonneg _) hε0
    refine finsuppSingle_53 _ (mul_nonneg (by positivity) (mul_nonneg hk0Impl (mul_nonneg algebraMapInProof_146 inlInr))) ?_
    have hsn : √(sc.n : ℝ) ≤ sc.T := by
      calc √(sc.n : ℝ) ≤ √(sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hLogBound_39, coefficientNormInProof])
        _ = sc.T := Real.sqrt_sq hT0Impl.le
    have b1Impl : (σ' : ℝ) * (√(2 * rangeIoi_4 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
        (sc.T ^ c₁)⁻¹) ≤ σ' * (4 * sc.T) := mul_le_mul_of_nonneg_left (by linarith) algebraMapInProof_146
    have b2Impl := mul_le_mul hExpEqBy_9 b1Impl (mul_nonneg algebraMapInProof_146 inlInr) hT0Impl.le
    have b3Impl := mul_le_mul (show 8 * √(sc.n : ℝ) ≤ 8 * sc.T by linarith) b2Impl
      (mul_nonneg hk0Impl (mul_nonneg algebraMapInProof_146 inlInr)) (by linarith)
    have e3Impl : 8 * sc.T * (sc.T * (σ' * (4 * sc.T))) = 32 * (σ' * sc.T ^ 3) := by ring
    have e4 : (σ' : ℝ) * sc.T * sc.T ^ 4 = sc.T ^ 2 * (σ' * sc.T ^ 3) := by ring
    have h5 : 0 ≤ (σ' : ℝ) * sc.T ^ 3 := mul_nonneg algebraMapInProof_146 (pow_nonneg hT0Impl.le 3)
    have h6Impl : 100 * (σ' * sc.T ^ 3) ≤ sc.T ^ 2 * (σ' * sc.T ^ 3) := mul_le_mul_of_nonneg_right (by nlinarith only [hT]) h5
    nlinarith only [b3Impl, e3Impl, e4, h5, h6Impl, varsX]
  have hzr : ∀ u, dist (w.A.reduceFiltration P (D.z u))
      (σ' • w.A.reduceFiltration P ((famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z))) ≤ δ := by
    intro u
    rw [← ArithmeticGaussianGeometry.resIdentity]
    exact (w.distBound_9 P _ _).trans (hD u)
  have key := ArtinLSeries.OnePointCoreTheory.resLeMatrix w e st sc.n hst hsetImpl.finsuppEqAdd hsetImpl.le_one hsupp hOneLeLo hlh hhi hs1' P naturalInProof_35 hAddEqBy_49
    E squarefreeInProof_10 ν hinj σ' realInProof_65
    (fun u => w.A.reduceFiltration P ((famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z)))
    (t := (sc.T ^ c₁)⁻¹) (δ₁ := δ)
    (rangeIoiDivisorsImage_2 := √(2 * rangeIoi_4 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ)) hε0 hx hnx s
    (w.A.reduceFiltration P ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o)))) hy
    (fun u => w.A.reduceFiltration P (D.z u)) hzr hp hsize z hz
  refine le_trans ?_ key
  have hc0 : (0 : ℝ) ≤ k * (δ + σ' * (sc.T ^ c₁)⁻¹) :=
    mul_nonneg hk0Impl (add_nonneg hδ (mul_nonneg algebraMapInProof_146 hε0))
  have t1 := mul_le_mul_of_nonneg_left hynImpl hc0
  linarith

end ArtinLSeries.BoxTileEstimates.IntCastEqIntCastIffDvdSubLeOneTheory
