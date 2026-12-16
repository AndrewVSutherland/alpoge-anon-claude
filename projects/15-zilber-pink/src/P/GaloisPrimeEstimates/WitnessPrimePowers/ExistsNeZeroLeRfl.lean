module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.MeasurableConditionAlgebraic
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisPrimeEstimates.WitnessUpdates.SubEqSubmoduleSystem
public import P.GaloisPrimeEstimates.WitnessPrimePowers.ExistsLogLab
public import P.GaloisPrimeEstimates.WitnessPrimePowers.CardBound2
public import P.GaloisPrimeEstimates.WitnessPrimePowers.MeasurableConditionLeOne

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.OneLtPowTwoLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

theorem measurableCondition_13 {n n' : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (h : n ≤ n') : MeasurableCondition n' a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (le_trans h hm)⟩

theorem indicatorInProof_12 (g : TendstoFinsetSumCondition) (s : Finset ℕ) {i : ℕ} {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct i) :
    ∑ j ∈ s, (g.tendstoGtElimDistinct j).indicator (1 : ℝ → ℝ≥0) μ = if i ∈ s then 1 else 0 := by
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single_of_mem i hi fun j _ hj =>
      Set.indicator_of_notMem (fun h' => Set.disjoint_left.mp (g.disjointInProof_10 hj) h' hμ) _]
    simp [hi, Set.indicator_of_mem hμ]
  · rw [if_neg hi]
    exact Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem
      (fun h' => Set.disjoint_left.mp (g.disjointInProof_10 (by rintro rfl; exact hi hj)) h' hμ) _

theorem indicatorIndicatorOfMem_2 (g : TendstoFinsetSumCondition) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.LamCondition (g.icoIndicator i₀ i₁) := by
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold TendstoFinsetSumCondition.icoIndicator
    split_ifs
    · rw [indicatorInProof_12 g _ hμ, indicatorInProof_12 g _ hμ']
    · rfl
  · unfold TendstoFinsetSumCondition.icoIndicator
    split_ifs
    · refine Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (hμ j ?_) _
      exact lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 h
    · rfl

theorem powBoundInProof_108 {t a : ℝ} (ht : 1 ≤ t) {m k : ℕ} (h : a ≤ t ^ k) :
    a * (t ^ (m + k))⁻¹ ≤ (t ^ m)⁻¹ := by
  have mulIdentity_19 : 0 < t ^ k := pow_pos (by linarith) _
  have htm : 0 < t ^ m := pow_pos (by linarith) _
  rw [pow_add, mul_inv, ← mul_assoc, mul_comm a, mul_assoc]
  exact mul_le_of_le_one_right (inv_nonneg.mpr htm.le)
    (by rw [← div_eq_mul_inv]; exact div_le_one_of_le₀ h mulIdentity_19.le)

theorem xLePow_27 {x T : ℝ} (hT : 1 ≤ T) (h : x ^ 10 ≤ T) : x ≤ T ∧ x ^ 2 ≤ T := by
  constructor
  · by_cases hx : x ≤ 1
    · linarith
    · exact le_trans (le_self_pow₀ (le_of_lt (not_le.mp hx)) (by norm_num)) h
  · by_cases hx : x ^ 2 ≤ 1
    · linarith
    · have : x ^ 2 ≤ (x ^ 2) ^ 5 := le_self_pow₀ (le_of_lt (not_le.mp hx)) (by norm_num)
      calc x ^ 2 ≤ (x ^ 2) ^ 5 := this
        _ = x ^ 10 := by ring
        _ ≤ T := h

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.OneLtPowTwoLeTheory

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existsNeZeroLeRfl_8 (hH : NeZeroMeasurableConditionCondition L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) : ∃ partInProof_3 : ℕ, c₂ ≤ partInProof_3 ∧ ∀ cF : ℕ, partInProof_3 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) (s : κ → valuationSubringInProof L → ℝ),
      NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s →
    ∀ sc₂ : UltrafilterTendstoAtTopRepData, QuantitativeCondition_2 w sc sc₂ g c₂ cF →
      ∀ p ∈ Ps, ∃ K : ValuationSubringLogBoundTEqTEqData w c₂ cF sc₂ (logLeFloor g sc.T) sc.T σ p κ,
        K.iA = iA ∧ K.Γ = findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) ∧
          K.MeasurableConditionAlgebraic (elimFind (Ps := Ps) g sc.T sc.n q) (inlLeRfl g σ sc.n iA tA S) := by
  obtain ⟨cH, hCLeH, hJImpl⟩ := existsLogLab hH c₂ hc₂
  refine ⟨cH + 10, by omega, fun cF hcF => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hJImpl cF hcF
  obtain ⟨c₃, hc₃⟩ := OneLtPowTwoLeTheory.cardBound_86 (L := L) cF
  refine ⟨max c₁ c₃, fun c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s h sc₂ hI p hp => ?_⟩
  obtain ⟨sc₁, ⟨hSubNeSubNeZero_2, hH1NeZero, depthLe_4, hByIdentity_4⟩, hEncardEqLtOfLeOfLt, hFderivLeP, lamInProof_79, hTiles_4, hLeTransIdentity_5, hTiles_7, hTiles_5, sinInProof_4⟩ :=
    hc₁ c (le_of_max_le_left hc) w sc sc₂ g h.logBound h.eta hI
  have hCardBound_12 := hc₃ c (le_of_max_le_right hc) w sc g σ κ iA tA S q X V Ps s h fun α => (J α 1).hCardBound
  obtain ⟨⟨hMultisetMemMap, h2n, xleInProof, hExpEqLogLeIffLeExp, hPowEqLeTrans_3⟩, h2InProof_5, ⟨fderivInProof_24, hTiles_9, hTiles_10⟩, hCardIdentity_14, hTiles_6, hAddLeFoldl⟩ := hI
  obtain ⟨isIntegralInProof_184, hTiles_8, hNatDegreeLeN, -⟩ := h.idealNeZero p hp
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have tendstoFilter_6 : sc.T ≤ sc₂.T := by rw [hPowEqLeTrans_3]; exact le_self_pow₀ coefficientNormInProof (by norm_num)
  have ht1Impl : (1 : ℝ) ≤ sc₂.T := le_trans coefficientNormInProof tendstoFilter_6
  have hLeTransIdentity_19 : (100 : ℝ) ≤ sc₂.T := le_trans hT tendstoFilter_6
  have expInProof_150 : Real.exp (g.K * g.η) ≤ sc.T := h.logBound.2.1.2.1
  have hCStrictBound : sc.T ^ c ≤ g.β := h.logBound.2.1.2.2.1
  have hAddBound_15 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hCStrictBound
  have hAlgebraMapEqLogBound : w.algebraMapInProof ^ 10 ≤ sc.T := h.logBound.2.2.2
  obtain ⟨hcLT, hRestrictNormalEqPowOrderOfEqOne⟩ := OneLtPowTwoLeTheory.xLePow_27 coefficientNormInProof hAlgebraMapEqLogBound
  have hP2 : 2 ≤ quantitativeInProof p := (p.1.P).2.two_le
  have hP1 : (1 : ℝ) ≤ (quantitativeInProof p : ℝ) := by exact_mod_cast le_trans (by norm_num) hP2
  have hDBound : Fintype.card w.D = Module.finrank ℚ L := (Module.finrank_eq_card_basis w.b).symm
  have hd1Impl : 1 ≤ Fintype.card w.D := by rw [hDBound]; exact Module.finrank_pos
  have hPdimT : (quantitativeInProof p : ℝ) ≤ sc.T :=
    le_trans (le_self_pow₀ hP1 (by omega)) hNatDegreeLeN
  have hdT : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h2InProof_3 : (Fintype.card w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card w.D := by
      exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card w.D)).le
    refine le_trans h2InProof_3 (le_trans ?_ hNatDegreeLeN)
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hP2) _
  have schemeInProof_20 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L, ← hDBound]; exact hdT
  have hMulLeOne_3 : (Fintype.card κ : ℝ) ≤ sc.T := h.card
  set Q := quantitativeInProof_2 p with hQ
  have hQ1Impl : 1 ≤ Q := one_le_pow₀ hP1
  have hLogLePow_11 : Q ≤ sc.T := by
    refine le_trans (pow_le_pow_right₀ hP1 ?_) hNatDegreeLeN
    have := (idealEqLogIdeal p).2.2
    rw [← hDBound] at this
    exact le_trans (Nat.sub_le _ _) this
  have htop : ∀ α, logInProof_33 (logLeFloor g sc.T) (iA α) Q ≤ (logLeFloor g sc.T).K := by
    intro α
    have hILeK : iA α ≤ g.K := le_trans (h.tiles α).1 (h.tiles α).2
    have hfl : ⌊Real.log Q / g.η⌋₊ ≤ ⌈Real.log sc.T / g.η⌉₊ :=
      le_trans (Nat.floor_mono (div_le_div_of_nonneg_right
        (Real.log_le_log (by linarith) hLogLePow_11) g.hValuePos_2.le)) (Nat.floor_le_ceil _)
    show iA α + ⌊Real.log Q / g.η⌋₊ - 1 ≤ g.K + ⌈Real.log sc.T / g.η⌉₊
    omega
  have hIsSaturatedIdentity : ∀ α, MeasurableCondition sc.n (icoIndicatorLog (logLeFloor g sc.T) (iA α) Q) := fun α =>
    OneLtPowTwoLeTheory.measurableCondition_13 (expStrictBound (logLeFloor g sc.T) (iA α) hQ1Impl).2.1 sc.nBound
  have hTiles_2 : ∀ α, (logLeFloor g sc.T).LamCondition (icoIndicatorLog (logLeFloor g sc.T) (iA α) Q) := fun α =>
    OneLtPowTwoLeTheory.indicatorIndicatorOfMem_2 _ (htop α)
  have hle1 : ∀ α, ∀ m μ, icoIndicatorLog (logLeFloor g sc.T) (iA α) Q m μ ≤ 1 := fun α =>
    (expStrictBound (logLeFloor g sc.T) (iA α) hQ1Impl).2.2.1
  have hMulEqOneLeMulOfOneLeOfOneLe_10 : (1 : ℝ) ≤ g.β * sc₂.T := one_le_mul_of_one_le_of_one_le hAddBound_15 ht1Impl
  have hadm : ∀ N : ℕ, sc₁.Y ^ sc₁.n * (g.β * sc₁.T) ^ (cF : ℝ) ≤ N →
      sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ N := by
    intro N hN
    rw [hByIdentity_4, hH1NeZero, hEncardEqLtOfLeOfLt, Real.rpow_natCast] at hN
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY0Impl | hY0Impl
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe_10 (by omega)) hY0Impl) hN
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hY0Impl.le (pow_nonneg (by linarith) _))
        (Nat.cast_nonneg _)
  let U : w.NeZeroCardLogPartData sc₁ σ κ (fun α => icoIndicatorLog (logLeFloor g sc.T) (iA α) Q) g.β cF :=
    { idealUpdateMembership := fun α N _ hN differentiableOnEqExp => Classical.choose
        (sinInProof_4 σ (icoIndicatorLog (logLeFloor g sc.T) (iA α) Q) N (hIsSaturatedIdentity α) (hTiles_2 α) (hle1 α) (hadm N hN)
          (by rw [← hEncardEqLtOfLeOfLt]; exact differentiableOnEqExp)) }
  have he₂ : sc₂.e ≤ 1 / 100 := by
    rw [h2InProof_5, one_div]
    exact inv_anti₀ (by norm_num) (le_trans hLeTransIdentity_19 (le_self_pow₀ ht1Impl (by omega)))
  have hMulPosIdentity : 0 ≤ sc₂.e := sc₂.valuePos.le
  have hValueNonneg_22 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have he : 3600 * (Fintype.card κ : ℝ) * sc₁.e ≤ sc₂.e := by
    rw [lamInProof_79, h2InProof_5]
    refine OneLtPowTwoLeTheory.powBoundInProof_108 ht1Impl ?_
    calc 3600 * (Fintype.card κ : ℝ) ≤ sc₂.T ^ 2 * sc₂.T := by
          have pointsInProof_13 : (3600 : ℝ) ≤ sc₂.T ^ 2 :=
            le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hLeTransIdentity_19 2)
          exact mul_le_mul pointsInProof_13 (le_trans hMulLeOne_3 tendstoFilter_6) hValueNonneg_22 (pow_nonneg (by linarith) 2)
      _ = sc₂.T ^ 3 := by ring
      _ ≤ sc₂.T ^ 10 := pow_le_pow_right₀ ht1Impl (by norm_num)
  have hε : (Fintype.card κ : ℝ) * sc₁.e + sc₂.e / 2 ≤ 1 / 10 := by
    have hValuePosIdentity_8 : 0 ≤ sc₁.e := sc₁.valuePos.le
    have : 0 ≤ (Fintype.card κ : ℝ) * sc₁.e := mul_nonneg hValueNonneg_22 hValuePosIdentity_8
    linarith
  have hG : (50 * w.algebraMapInProof * (Fintype.card κ : ℝ) ^ 2 * sc₂.T) ^ 2 * sc₁.G ≤ sc₂.G := by
    have hG0Impl : 0 ≤ sc₁.G := by linarith [sc₁.maxBound, sc₁.tEqLeSelfPowLe]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hG0Impl) hTiles_7
    have hc : 2500 * w.algebraMapInProof ^ 2 * (Fintype.card κ : ℝ) ^ 4 ≤ sc₂.T := by
      calc 2500 * w.algebraMapInProof ^ 2 * (Fintype.card κ : ℝ) ^ 4 ≤ sc.T ^ 2 * sc.T * sc.T ^ 4 := by
            have hT2Impl : (2500 : ℝ) ≤ sc.T ^ 2 :=
              le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 2)
            have e1 : 2500 * w.algebraMapInProof ^ 2 ≤ sc.T ^ 2 * sc.T :=
              mul_le_mul hT2Impl hRestrictNormalEqPowOrderOfEqOne (sq_nonneg _) (pow_nonneg hT0Impl.le 2)
            have e2 : (Fintype.card κ : ℝ) ^ 4 ≤ sc.T ^ 4 := pow_le_pow_left₀ hValueNonneg_22 hMulLeOne_3 4
            exact mul_le_mul e1 e2 (pow_nonneg hValueNonneg_22 4) (mul_nonneg (pow_nonneg hT0Impl.le 2) hT0Impl.le)
        _ = sc.T ^ 7 := by ring
        _ ≤ sc.T ^ 30 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
        _ = sc₂.T := hPowEqLeTrans_3.symm
    calc (50 * w.algebraMapInProof * (Fintype.card κ : ℝ) ^ 2 * sc₂.T) ^ 2
        = (2500 * w.algebraMapInProof ^ 2 * (Fintype.card κ : ℝ) ^ 4) * sc₂.T ^ 2 := by ring
      _ ≤ sc₂.T * sc₂.T ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = sc₂.T ^ 3 := by ring
  have ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₁.e * sc₁.T ^ 2 ≤ (sc₂.T ^ 5)⁻¹ := by
    rw [lamInProof_79, hEncardEqLtOfLeOfLt, show c₂ + 10 = 5 + (c₂ + 5) by omega]
    have hG0Impl : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
    have : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₂.T ^ 2 ≤ sc₂.T ^ (c₂ + 5) := by
      calc 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₂.T ^ 2 ≤ sc₂.T * sc₂.T ^ 2 * sc₂.T ^ 2 := by
            have ht0Impl : (0 : ℝ) ≤ sc₂.T := by linarith
            have hPowEqLeTrans_2 : (1000 : ℝ) ≤ sc₂.T :=
              le_trans (by norm_num) (le_trans (pow_le_pow_left₀ (by norm_num) hT 2)
                (by rw [hPowEqLeTrans_3]; exact pow_le_pow_right₀ coefficientNormInProof (by norm_num)))
            have e1 : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 ≤ sc₂.T * sc₂.T ^ 2 :=
              mul_le_mul hPowEqLeTrans_2 (pow_le_pow_left₀ hG0Impl (le_trans schemeInProof_20 tendstoFilter_6) 2) (pow_nonneg hG0Impl 2) ht0Impl
            exact mul_le_mul e1 le_rfl (pow_nonneg ht0Impl 2) (mul_nonneg ht0Impl (pow_nonneg ht0Impl 2))
        _ = sc₂.T ^ 5 := by ring
        _ ≤ sc₂.T ^ (c₂ + 5) := pow_le_pow_right₀ ht1Impl (by omega)
    calc 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (sc₂.T ^ (5 + (c₂ + 5)))⁻¹ * sc₂.T ^ 2
        = (1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₂.T ^ 2) * (sc₂.T ^ (5 + (c₂ + 5)))⁻¹ := by ring
      _ ≤ (sc₂.T ^ 5)⁻¹ := OneLtPowTwoLeTheory.powBoundInProof_108 ht1Impl this
  have hgood : U.ValuationCondition sc₂ (sc₂.T ^ 5)⁻¹ := by
    refine PairMemDomUpperData.NeZeroCardLogPartData.algebIdentity w U (PairMemDomUpperData.SubalgebraIdealCondition.subalgebraInProof_10 (w := w) hAddLeFoldl.2.2.1) ?_ (hSubNeSubNeZero_2.trans hMultisetMemMap.symm)
      (hH1NeZero.trans h2n.symm) hFderivLeP (hByIdentity_4.trans hExpEqLogLeIffLeExp.symm) (le_of_eq hEncardEqLtOfLeOfLt.symm) ?_ hε he hTiles_5 ?_ hG
      (inv_le_one_of_one_le₀ (one_le_pow₀ ht1Impl)) ho
    · rw [hEncardEqLtOfLeOfLt]; exact le_trans hcLT tendstoFilter_6
    · intro α; rw [h2n]; exact hIsSaturatedIdentity α
    · exact le_trans (le_trans hMulLeOne_3 tendstoFilter_6) (le_trans (by linarith) (Real.add_one_le_exp _))
  have hx1 : 1 < quantitativeInProof_5 g sc.T := by
    unfold quantitativeInProof_5
    have hmarkedImpl := mul_le_mul hAddBound_15 hT (by norm_num) g.hValuePos.le
    have : (1 : ℝ) < g.β * sc.T := by linarith
    exact one_lt_pow₀ this (by norm_num)
  obtain ⟨hTiles_11, hTiles_3, -⟩ := xLeFind hP2 hx1
  have hMaxIdentity_5 : (quantitativeInProof p : ℝ) ≤ g.β * sc.T := le_trans hPdimT (le_mul_of_one_le_left hT0Impl.le hAddBound_15)
  have hTiles : c₂ ≤ cF := by omega
  have hLe_65 : sc.T⁻¹ ≤ (logLeFloor g sc.T).η := h.eta
  have naturalInProof_40 : (sc₂.n : ℝ) * Real.log sc₂.Y ≤ sc.T := by rw [h2n, hExpEqLogLeIffLeExp]; exact sc.hLogLeT
  have hExpBound_16 : ∀ α, (logLeFloor g sc.T).β * Real.exp (iA α * (logLeFloor g sc.T).η) ≤
      (logLeFloor g sc.T).β * sc.T := fun α =>
    mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by exact_mod_cast le_trans (h.tiles α).1 (h.tiles α).2) g.hValuePos_2.le)) expInProof_150) g.hValuePos.le
  have hScNeZero : sc₁.ω = sc₂.ω ∧ sc₁.n = sc₂.n ∧ sc₁.Y = sc₂.Y ∧ sc₁.T = sc₂.T ∧ sc₁.τ = sc₂.τ :=
    ⟨hSubNeSubNeZero_2.trans hMultisetMemMap.symm, hH1NeZero.trans h2n.symm, hByIdentity_4.trans hExpEqLogLeIffLeExp.symm, hEncardEqLtOfLeOfLt, hFderivLeP⟩
  refine ⟨⟨hAddLeFoldl, hTiles, hPowEqLeTrans_3, hT, hLe_65, hAlgebraMapEqLogBound, isIntegralInProof_184, hTiles_8, hNatDegreeLeN, hMulLeOne_3, naturalInProof_40, iA, htop, hExpBound_16, sc₁, hScNeZero,
    U, hgood, findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T), ⟨_, rfl⟩, hTiles_11, ?_⟩, rfl, rfl, ?_, ?_⟩
  · refine le_trans hTiles_3.le ?_
    show (quantitativeInProof p : ℝ) * (g.β * sc.T) ^ 3 ≤ (g.β * sc.T) ^ 4
    rw [pow_succ' (g.β * sc.T) 3]
    exact mul_le_mul_of_nonneg_right hMaxIdentity_5 (pow_nonneg (mul_nonneg g.hValuePos.le hT0Impl.le) 3)
  · intro i
    have := OneLtPowTwoLeTheory.measurableConditionLeOne_3 g sc.T σ sc.n sc.nBound κ Ps iA tA S h.depth h.below i
    rw [h2n]; exact this
  · intro γ
    obtain ⟨h0, hY, differentiableOnEqExp⟩ := hCardBound_12 γ
    refine ⟨h0, ?_, differentiableOnEqExp⟩
    show sc₁.Y ^ sc₁.n * (g.β * sc₁.T) ^ (cF : ℝ) ≤ _
    rw [hByIdentity_4, hH1NeZero, hEncardEqLtOfLeOfLt, hPowEqLeTrans_3]
    exact hY

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
