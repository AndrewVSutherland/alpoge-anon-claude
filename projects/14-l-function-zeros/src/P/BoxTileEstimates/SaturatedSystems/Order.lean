module
public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.BoxTileEstimates.SaturatedSystems.TransitionMap
public import P.BoxTileEstimates.SaturatedSystems.ExistsLogExp3
public import P.ResidueBoxFamilies.RationalPointProperty.ExistsLogExp
public import P.BoxTileEstimates.SaturatedSystems.ExistsLogExp
public import P.BoxTileEstimates.SaturatedSystems.RationalPointFromBlocks
public import P.ResidueBoxProfiles.RampProfileBounds.FullGtCore
public import P.BoxTileEstimates.SaturatedSystems.ZModGtCone
public import P.BoxTileEstimates.SaturatedSystems.IsSaturatedPolynomial
public import P.BoxTileEstimates.SaturatedSystems.NeZeroLeLog
public import P.BoxTileEstimates.SaturatedSystems.MvPolynomial
public import P.ResidueBoxFamilies.UniformVariables.ZModGtCard2
public import P.BoxTileEstimates.SaturatedSystems.PowBound3
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono
public import P.GaloisPrimeEstimates.ScaleParameters.ExistsNeZeroMeasurableCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.HQQHchainTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FullImpl

set_option maxHeartbeats 800000 in
theorem order (hTS : CoefficientNets.ArtinLSeriesCondition) (hdropHyp : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ,
    ∃ A' c : ℕ,
    ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c₀ sc g →
    SubringOrderExponentTestData c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r k : ℕ), 1 ≤ r → k ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendstoGtElimDistinct i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      (sc.ω.EvalGtNcardCondition (Θ ^ (-(A' : ℝ))) fun P =>
        DistSubmoduleCondition (Θ ^ (-(A' : ℝ))) (coreInProof_17 (w := w) sc.n (IsSaturatedImpl.centerInvariantNeNoneIffExists r k (IsSaturatedImpl.polynomialInProof_3 r (r - k) k (rangeInProof_7 g f))) P)
          (fun E => coreInProof sc.n ϖ (r - k) k g f P (submoduleZMod_63 k (r - k) E))) →
      sc.ω.EvalGtNcardCondition (Θ ^ (-(A : ℝ))) fun P =>
        DistSubmoduleCondition (Θ ^ (-(A : ℝ))) (coreInProof_17 (w := w) sc.n (IsSaturatedImpl.centerInvariantNeNoneIffExists r k (IsSaturatedImpl.polynomialInProof_3 r (r - k) k (rangeInProof_7 g f))) P)
          (coreInProof sc.n ϖ r 0 g f P) := by
  obtain ⟨cS, extInProof_4⟩ := existsLogExp_3
  obtain ⟨cBImpl, hSB⟩ := existsLogExp_2
  obtain ⟨cH, hHQQ_6⟩ := existsLogExp
  refine ⟨cS + cBImpl + cH, fun ce _ A => ?_⟩
  obtain ⟨subringInProof_20, K, -, hJImpl⟩ := LtIffAddOneLeMeasurableZeroTheory.neZeroLeLog_2 hdropHyp ce
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = cS + cBImpl + cH + subringInProof_20 + 729 * (A + 5) + 1000000 * (K + 2) + 20 * ce + 10000 :=
    ⟨_, rfl⟩
  refine ⟨A + 5, c, ?_⟩
  intro w sc g hR hW hG hT hΛ he Θ r k h1 hk hrn realInProof_61 hmarkedImpl hPowLeT logInProof_151 hβ hη ϖ i₀ hK hϖ f hf ht hHyp
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hAddBound_15 : (1 : ℝ) ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hW.2.2.1
  have logInProof_149 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hG1Impl : (1 : ℝ) ≤ sc.G := (one_le_pow₀ logInProof_149).trans hG
  have maxInProof_2 : ∀ c' : ℕ, c' ≤ c → SubringOrderExponentTestData c' sc g sc.T := fun c' h => SubringOrderExponentTestData.oneLePowOneLeMulOfOneLeOfOneLe hW coefficientNormInProof h
  have mG : ∀ c' : ℕ, c' ≤ c → (g.β * sc.T) ^ c' ≤ sc.G := fun c' h => (pow_le_pow_right₀ logInProof_149 h).trans hG
  have hSubsetAdjoinIdentity_3 : ∀ c' : ℕ, c' ≤ c → sc.G ^ c' ≤ sc.ω.Λ := fun c' h => (pow_le_pow_right₀ hG1Impl h).trans hΛ
  have mΘ : ∀ c' : ℕ, c' ≤ c → Θ ^ c' ≤ sc.T := fun c' h => (pow_le_pow_right₀ hOneStrictBound_2 h).trans hPowLeT
  have hRS : ParWidthFactorialBoundTestData cS sc g := ParWidthFactorialBoundTestData.mono (by omega) hR
  have hAlgebraMapMemO : ParWidthFactorialBoundTestData cBImpl sc g := ParWidthFactorialBoundTestData.mono (by omega) hR
  have nhdsInProof : ParWidthFactorialBoundTestData cH sc g := ParWidthFactorialBoundTestData.mono (by omega) hR
  have hmkImpl : r - k + k = r := Nat.sub_add_cancel hk
  have hPowBound_3 : Θ ≤ sc.T := by simpa using mΘ 1 (by omega)
  obtain ⟨q', q, Q', Q, q₀, _, _, _, _, _, hPowEqBy_51, hMulEqLinearCombination, hHQQ_12, hQq, hQQ', hq₀, frameIterateAddApply, lq, hHQQ_11, hLogBound_58, hHQQ_9, ⟨J⟩, ⟨J₁⟩,
      ⟨fromBlocksInProof⟩, ⟨J'⟩⟩ := hJImpl w sc g hR.1.2 (maxInProof_2 subringInProof_20 (by omega)) (mG subringInProof_20 (by omega)) hT he Θ r k h1 hk hrn realInProof_61 hmarkedImpl
    (mΘ subringInProof_20 (by omega)) logInProof_151 hβ f hf
  have hPowEqBy_32 : (K : ℝ) ≤ Θ ^ K := by
    calc (K : ℝ) ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self.le
      _ ≤ Θ ^ K := pow_le_pow_left₀ (by norm_num) (by linarith) K
  have hK0 : (0 : ℝ) ≤ K * Θ := mul_nonneg (Nat.cast_nonneg K) hFrameIdentity_4.le
  obtain ⟨Z, spaceInProof_38⟩ : ∃ Z : ℝ, Z = Θ ^ (K + 2) := ⟨_, rfl⟩
  have hMulEqBy_223 : 2 * K * Θ ≤ Z := by
    have h2 : (2 : ℝ) * K ≤ Θ * Θ ^ K := mul_le_mul (by linarith) hPowEqBy_32 (Nat.cast_nonneg K) hFrameIdentity_4.le
    calc 2 * K * Θ ≤ Θ * Θ ^ K * Θ := mul_le_mul_of_nonneg_right h2 hFrameIdentity_4.le
      _ = Z := by rw [spaceInProof_38]; ring
  have hPowEqPowLePowRight_138 : Θ ^ 2 ≤ Z := spaceInProof_38 ▸ pow_le_pow_right₀ hOneStrictBound_2 (by omega)
  have hTBound_3 : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hmarkedImpl hFrameIdentity_4.le
  have hZBound_4 : 100 ≤ Z := by linarith
  have hPowEqPowMul_3 : Z ^ 1000000 ≤ sc.T := by rw [spaceInProof_38, ← pow_mul]; exact mΘ _ (by omega)
  have hMem_26 : Z ≤ sc.T ^ (1 / 1000 : ℝ) :=
    ContainsSpecialLinearImpl.nLePow_3 (N := 1000) (by norm_num) (by linarith) coefficientNormInProof
      (by rw [spaceInProof_38, ← pow_mul]; exact mΘ _ (by omega)) (by norm_num)
  have hLogEqLogLeSubOneOfPos_2 : ∀ x : ℝ, x ≤ K * Θ → x ≤ Z := fun x hx => by linarith
  have logInProof_150 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hLogLePow_12 : Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hLogIdentity_320 : Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have realInProof_42 : (r : ℝ) ≤ Z := by linarith
  have hr4 : (r : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hσ : (Fintype.card (Unit × Fin (r + 1)) : ℝ) = r + 1 := by simp
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hσ]; linarith
  have hLocEqZ : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ Z := by rw [hσ]; linarith
  have hc' : ((10 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith
  have hLogIdentity_198 : sc.n * Real.log sc.Y ≤ Z := by linarith
  have hPowIdentity_953 : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ := hSubsetAdjoinIdentity_3 _ (by omega)
  have hPowEqLeTrans_57 : sc.G ^ 100 ≤ sc.ω.Λ := hSubsetAdjoinIdentity_3 _ (by omega)
  obtain ⟨hLe_57, realInProof_86, R, hR1, hR2Impl⟩ := RpowLeRpowOfNonposRpowMulNatCastTheory.powBoundInProof_648 hW (by omega) hG hK hϖ
  have asIdealInProof_4 := RpowLeRpowOfNonposRpowMulNatCastTheory.rStrictBound_3 hW (by omega) (realInProof_61.trans hPowBound_3)
  let derivationGtGt_2 : ∀ P : Nat.Primes, (MixedSampleSpace → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F :=
    fun P E => if r < (P : ℕ) then coreInProof sc.n ϖ (r - k) k g f P (submoduleZMod_63 k (r - k) E) else 0
  have hyS : ∀ P ∈ sc.ω.S, derivationGtGt_2 P = fun E => coreInProof sc.n ϖ (r - k) k g f P (submoduleZMod_63 k (r - k) E) := by
    intro P hP
    funext E
    simp only [derivationGtGt_2, if_pos (asIdealInProof_4 P hP)]
  have hEqvEqBy : ∀ P, Eqv (derivationGtGt_2 P) := by
    intro P
    by_cases hP : r < (P : ℕ)
    · have hy : derivationGtGt_2 P = fun E => coreInProof sc.n ϖ (r - k) k g f P (submoduleZMod_63 k (r - k) E) := by
        funext E
        simp only [derivationGtGt_2, if_pos hP]
      rw [hy]
      exact ChooseMulFactorialMulFactorialTheory.zModGtCore sc.n ϖ hmkImpl g hf P hP
    · have hy : derivationGtGt_2 P = fun _ => 0 := by
        funext E
        simp only [derivationGtGt_2, if_neg hP]
      rw [hy]
      intro γ E _
      exact valueEqZero_4 γ
  have hτ1 : sc.τ ≤ 1 := by
    have he1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hT0Impl]
      have := sc.addLeLog
      have : 1 / sc.T ≤ 1 := by rw [div_le_one hT0Impl]; exact coefficientNormInProof
      linarith
    exact sc.hPowBound_2.trans (pow_le_one₀ (div_nonneg sc.valuePos.le hT0Impl.le) he1)
  have inlInProof_57 := sc.valuePos_2
  have realInProof_164 : (q' : ℝ) ≤ Q' := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ coefficientNormInProof)) hHQQ_12
  have hPowEqMulLeMulOfNonnegLeft_29 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' := hPowEqBy_51.trans (mul_le_mul_of_nonneg_left realInProof_164 inlInProof_57.le)
  have hPowEqBy_520 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q₀ := by
    have hLogLePow_11 : (Q' : ℝ) ≤ Q' * sc.T := le_mul_of_one_le_right (by positivity) coefficientNormInProof
    have hAlgebraMapIdentity_16 : sc.τ * Q' ≤ Q' := mul_le_of_le_one_left (by positivity) hτ1
    linarith
  have hMulBound_29 : 0 < sc.τ / sc.T := div_pos inlInProof_57 hT0Impl
  have tendstoAtTop_25 : sc.τ / sc.T ≤ sc.τ := div_le_self inlInProof_57.le coefficientNormInProof
  have hdivImpl : ∀ x y : ℝ, x * sc.T ≤ sc.τ * y → x ≤ sc.τ / sc.T * y := fun x y h => by
    rw [div_mul_eq_mul_div, le_div_iff₀ hT0Impl]
    exact h
  have hE0 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  obtain ⟨hMatrixHc, subsetInsert⟩ := ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2.fullGtCore (Φ := Unit) (r := r) hT q₀ (10 * r) hc'
    (ToListSingletonMeasurableFromNatTheory.measurableCondition_37 k g hf) (ToListSingletonMeasurableFromNatTheory.oneBound_115 h1 hk g f) J' hnm hPowEqBy_520
    (fun _ => hLogIdentity_320)
  have hRingHomIdentity_11 : ArithmeticSearchHeightsCondition sc (sc.τ / sc.T) (FamImpl.smul (10 * r : ℝ≥0) (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl))
      (coreInProof_17 (w := w) sc.n (IsSaturatedImpl.centerInvariantNeNoneIffExists r k (IsSaturatedImpl.polynomialInProof_3 r (r - k) k (rangeInProof_7 g f)))) (20 * ResidueFamilyEstimates.oneInProof sc 6) :=
    RpowLeRpowOfNonposRpowMulNatCastTheory.monoInProof_17 (RpowLeRpowOfNonposRpowMulNatCastTheory.monoLeRfl_9 hMatrixHc fun P E hE =>
      ToListSingletonMeasurableFromNatTheory.mulGeMatrix h1 hk g hf P hE) (by linarith)
  have sY := extInProof_4 w sc g hRS (mG cS (by omega)) hT (hSubsetAdjoinIdentity_3 cS (by omega)) Θ r (r - k) k h1 hmkImpl hrn realInProof_61 hmarkedImpl
    (mΘ cS (by omega)) logInProof_151 hβ hη ϖ i₀ hK hϖ f hf ht R hR1 hR2Impl Q Q' hQQ' hLogLePow_12 hPowEqMulLeMulOfNonnegLeft_29 J₁ fromBlocksInProof
  have hHQQ_2 := RpowLeRpowOfNonposRpowMulNatCastTheory.monoLeRfl_7 sY hyS
  have onePointValuationBound := hHQQ_6 w sc g nhdsInProof (mG cH (by omega)) hT (hSubsetAdjoinIdentity_3 cH (by omega)) Θ r r 0 h1 (by omega) hrn realInProof_61 hmarkedImpl
    (mΘ cH (by omega)) logInProof_151 hβ hη ϖ i₀ hK hϖ f hf ht R hR1 hR2Impl q q' hMulEqLinearCombination logInProof_150 hPowEqBy_51 J
  obtain ⟨hOLePow, hLeTransIdentity_29, hHQQ_8⟩ := RpowLeRpowOfNonposRpowMulNatCastTheory.mulLePow_68 hT
  have hRationalPointIdentity_3 := FamilyOperations.rationalPoint subsetInsert (pow_le_pow_right₀ hG1Impl (by norm_num : 4 ≤ 5))
    (pow_le_pow_right₀ hG1Impl (by norm_num : 30 ≤ 31)) hHQQ_8
  have cardInProof_8 := (rationalPointFromBlocks hT hf hr4 J₁ fromBlocksInProof (by linarith [hQQ']) hLogLePow_12 hPowEqMulLeMulOfNonnegLeft_29 hPowEqLeTrans_57 hLe_57 realInProof_86 hR1 hR2Impl).1
  have mvPolynomialSupport := (coeffConditionBound hT (m := r) (k := 0) (by rw [Nat.cast_zero, add_zero]; exact hr4)
    (ToListSingletonMeasurableFromNatTheory.measurableConditionRangeIndicator_2 g hf) (ToListSingletonMeasurableFromNatTheory.oneBound_39 g f) J (by linarith [hMulEqLinearCombination]) logInProof_150
    hPowEqBy_51 hPowEqLeTrans_57 hLe_57 realInProof_86 hR1 hR2Impl).1
  have hVolumeBound : ResidueFamilyEstimates.oneInProof sc 6 ≤ Θ ^ (-((A + 5 : ℕ) : ℝ)) := RpowLeRpowOfNonposRpowMulNatCastTheory.powBoundInProof_437 hOneStrictBound_2 (mΘ _ (by omega))
  obtain ⟨hvu, hu1⟩ := RpowLeRpowOfNonposRpowMulNatCastTheory.powBoundInProof_704 hmarkedImpl A
  have hv0Impl : 0 ≤ Θ ^ (-((A + 5 : ℕ) : ℝ)) := by positivity
  have hD : sc.ω.EvalGtNcardCondition (1 / 4) fun P => DistSubmoduleCondition (Θ ^ (-((A + 5 : ℕ) : ℝ)))
      (coreInProof_17 (w := w) sc.n (IsSaturatedImpl.centerInvariantNeNoneIffExists r k (IsSaturatedImpl.polynomialInProof_3 r (r - k) k (rangeInProof_7 g f))) P) (derivationGtGt_2 P) :=
    TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hHyp (by linarith) fun P hP h => by
      rw [hyS P hP]
      exact h
  have hUp := ContainsSpecialLinearImpl.up (σ := Unit × Fin (r + 1)) (Q := fun _ => q₀) (q := fun _ => Q') hT he hPowIdentity_953 hZBound_4 hPowEqPowMul_3 hLogIdentity_198
    hMulBound_29 tendstoAtTop_25 hLocEqZ (fun _ => hdivImpl _ _ (by linarith)) (fun _ => hLogEqLogLeSubOneOfPos_2 _ hHQQ_11) (fun _ => hdivImpl _ _ hq₀)
    (fun _ => hLogEqLogLeSubOneOfPos_2 _ hHQQ_9) (by linarith) hOLePow hRationalPointIdentity_3 cardInProof_8
    (fun P => ToListSingletonMeasurableFromNatTheory.eqvCore_2 g hf P) hEqvEqBy hRingHomIdentity_11 hHQQ_2 hD
  have hSub := hSB w sc g hAlgebraMapMemO (mG cBImpl (by omega)) hT (hSubsetAdjoinIdentity_3 cBImpl (by omega)) Θ r (r - k) k h1 hmkImpl hrn realInProof_61 hmarkedImpl
    (mΘ cBImpl (by omega)) logInProof_151 hβ hη ϖ i₀ hK hϖ f hf ht R hR1 hR2Impl Q Q' q q' hHQQ_12 hQq hQQ' hMulEqLinearCombination hLogLePow_12 logInProof_150 hPowEqBy_51
    J₁ fromBlocksInProof J
  have pderivInProof_11 := CardFiberEqOfMemRangeSumConstNatTheory.zModGtCard_2 hT hnm hHQQ_12 hLogIdentity_320 J' (10 * r) hUp hSub
  have hsq : √((Fintype.card (Unit × Fin (r + 1)) : ℝ)) ≤ Z := by
    rw [hσ]
    have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hle : (r : ℝ) + 1 ≤ ((r : ℝ) + 1) ^ 2 := by
      have h01Impl : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith
      calc (r : ℝ) + 1 = ((r : ℝ) + 1) * 1 := (mul_one _).symm
        _ ≤ ((r : ℝ) + 1) * ((r : ℝ) + 1) := mul_le_mul_of_nonneg_left h01Impl (by linarith)
        _ = ((r : ℝ) + 1) ^ 2 := (sq _).symm
    have hs : √((r : ℝ) + 1) ≤ (r : ℝ) + 1 := (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by linarith))
    linarith
  have hchain := RpowLeRpowOfNonposRpowMulNatCastTheory.mulBoundInProof_231 hT hMem_26 realInProof_42 (Real.sqrt_nonneg _) hsq
  have hAlgebraMapIdentity_52 := FamilyOperations.actInProof pderivInProof_11 (show _ ≤ 2 * Θ ^ (-((A + 5 : ℕ) : ℝ)) + 300 * ResidueFamilyEstimates.oneInProof sc 6 by linarith)
  have hDn := ContainsSpecialLinearImpl.transitionMapImpl (σ := Unit × Fin (r + 1)) (Q := fun _ => q₀) (q := fun _ => q') hT he hPowIdentity_953 hZBound_4 hPowEqPowMul_3
    hLogIdentity_198 hMulBound_29 tendstoAtTop_25 hLocEqZ (fun _ => hdivImpl _ _ (by linarith)) (fun _ => hLogEqLogLeSubOneOfPos_2 _ frameIterateAddApply)
    (fun _ => hdivImpl _ _ ((mul_le_mul_of_nonneg_right realInProof_164 hT0Impl.le).trans hq₀)) (fun _ => hLogEqLogLeSubOneOfPos_2 _ hHQQ_9) hAlgebraMapIdentity_52 hOLePow hRationalPointIdentity_3 mvPolynomialSupport
    (fun P => ToListSingletonMeasurableFromNatTheory.eqvCore_2 g hf P) (fun P => SysMeasurableSumTheory.eqvCore sc.n ϖ r 0 g hf P) hRingHomIdentity_11 onePointValuationBound
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hDn (by linarith) fun P _ hP => ?_
  intro E E' hE
  exact (hP E E' hE).trans (by linarith)

end ArtinLSeries.FullImpl.HQQHchainTheory
