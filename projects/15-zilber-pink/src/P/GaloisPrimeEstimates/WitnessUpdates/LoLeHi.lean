module
public import P.GaloisPrimeEstimates.WitnessUpdates.LoUpdate
public import P.GaloisPrimeEstimates.WitnessUpdates.SubEqSubmoduleSystem
public import P.GaloisPrimeEstimates.WitnessPrimePowers.OneBound
public import P.GaloisPrimeEstimates.WitnessUpdates.UnfoldIcoIndicatorEq

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqLoLeTheory.MeasurableZeroHijTheory

open ZeroFreeHalfPlane

theorem hijMulLeMulOfNonnegRight (g : TendstoFinsetSumCondition) {i j : ℕ} (hij : i < j) {μ : ℝ} (hi : μ ∈ g.tendstoGtElimDistinct i) (hj : μ ∈ g.tendstoGtElimDistinct j) :
    False := by
  have h1 := hi.2
  have h2 := hj.1
  have hij' : i + 1 ≤ j := hij
  have hc : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij'
  have hle : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := mul_le_mul_of_nonneg_right hc g.hValuePos_2.le
  have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) g.hValuePos.le
  linarith

theorem indicatorInProof_13 (g : TendstoFinsetSumCondition) {j : ℕ} {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct j) (i : ℕ) :
    (g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ≥0) μ = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [hμ]
  · rw [Set.indicator_of_notMem]
    intro hi
    rcases lt_or_gt_of_ne h with h' | h'
    · exact hijMulLeMulOfNonnegRight g h' hi hμ
    · exact hijMulLeMulOfNonnegRight g h' hμ hi

theorem icoIndicatorEqIco (g : TendstoFinsetSumCondition) (i₀ i₁ m : ℕ) {j : ℕ} {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct j) :
    g.icoIndicator i₀ i₁ m μ = if m = 0 ∧ j ∈ Finset.Ico i₀ i₁ then 1 else 0 := by
  unfold TendstoFinsetSumCondition.icoIndicator
  by_cases hm : m = 0
  · simp [hm, indicatorInProof_13 g hμ]
  · simp [hm]

theorem indicatorIndicatorOfMem (g : TendstoFinsetSumCondition) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.LamCondition (g.icoIndicator i₀ i₁) := by
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · rw [icoIndicatorEqIco g i₀ i₁ m hμ, icoIndicatorEqIco g i₀ i₁ m hμ']
  · unfold TendstoFinsetSumCondition.icoIndicator
    split_ifs
    · apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_Ico] at hi
      exact Set.indicator_of_notMem (hμ i (by omega)) _
    · rfl

theorem measurableCondition_54 (g : TendstoFinsetSumCondition) (n : ℕ) :
    MeasurableCondition n (0 : ℕ → ℝ → ℝ≥0) ∧ g.LamCondition (0 : ℕ → ℝ → ℝ≥0) ∧ ∀ m μ, (0 : ℕ → ℝ → ℝ≥0) m μ ≤ 1 :=
  ⟨⟨fun _ => measurable_zero, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
    ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqLoLeTheory.MeasurableZeroHijTheory

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqLoLeTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

variable {ν : Type} [Fintype ν] [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
  {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ} {Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof} {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)}
  {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}

theorem existsDivisorsImageAlgebraicNumbers_2 (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) (hc : c ≤ cF) (hc₂ : 2 ≤ c)
    (I : ValuationSubringAlgebraicNumbersNe_3 K AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi') (hlo : lo ≤ lo') :
    ∃ divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c (TopGoodCutEqnData x y) Unit (ExpIdentityAlgebraicNumbersCarrier w AlgebraicNumbersImpl x y) (expIdentity w.D (AlgebraicNumbersImpl y)) (AlgebraicNumbersImpl x) (rowIdealSpan AlgebraicNumbersImpl x y),
      DivisorsImageMatrixCondition x y I.hxy X (PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K)) σ lo divisorsImage ∧ divisorsImage.AddMonoidAlgebraCondition lo' hi' := by
  classical
  have hx : ∀ m μ, PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K) (x, σ) m μ = icoIndicatorLog g (K.iA α₀) (quantitativeInProof_2 p) m μ := by
    intro m μ
    simp only [PairMemDomUpperData.extendPos]
    rw [if_pos trivial, ← I.hPosEqX, I.aEqB_7.extend_apply]
  have hy : ∀ τ m μ, PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K) (y, τ) m μ = 0 := by
    intro τ m μ
    simp only [PairMemDomUpperData.extendPos]
    split_ifs
    · rw [Function.extend_apply' _ _ _ (fun ⟨α, hα⟩ => I.hYNotMemRange ⟨α, hα⟩)]
      rfl
    · rfl
  have hoff : ∀ γ τ, τ ≠ σ → PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K) (γ, τ) = 0 := by
    intro γ τ h
    simp only [PairMemDomUpperData.extendPos]
    rw [if_neg h]
  have hx1 : ∀ m μ, 1 ≤ m → icoIndicatorLog g (K.iA α₀) (quantitativeInProof_2 p) m μ = 0 := by
    intro m μ hm
    simp [icoIndicatorLog, TendstoFinsetSumCondition.icoIndicator, show m ≠ 0 by omega]
  have coefficientNormInProof : 1 ≤ realInProof := by linarith [K.hRealBound]
  have hMulBound_26 : 1 ≤ sc.T := by rw [K.T_eq]; exact one_le_pow₀ coefficientNormInProof
  have isPreconnectedInProof_12 : sc.T ^ c ≤ g.β := K.logBound.1.2.2.2.1
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ hMulBound_26).trans isPreconnectedInProof_12
  have hΓ : sc.T ^ c ≤ (K.Γ : ℝ) := by
    have h1 : g.β ≤ g.β * realInProof := le_mul_of_one_le_right (by linarith) coefficientNormInProof
    have h2 : 1 ≤ g.β * realInProof := hAddBound_15.trans h1
    have h3 : g.β * realInProof ≤ (g.β * realInProof) ^ 3 := le_self_pow₀ h2 (by norm_num)
    linarith [K.hRealBound_2]
  have hQ : (AlgebraicNumbersImpl y : ℝ) * sc.T ^ c ≤ AlgebraicNumbersImpl x :=
    (mul_le_mul_of_nonneg_left hΓ (Nat.cast_nonneg _)).trans I.ratio
  have hMatrixLePow_2 : lo ≤ g.β * sc.T ^ 2 := by
    have hTLePow_2 : realInProof ≤ sc.T := by rw [K.T_eq]; exact le_self_pow₀ coefficientNormInProof (by norm_num)
    have h2 : realInProof ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ (by linarith) hTLePow_2 2
    calc lo ≤ hi := I.lo_le
      _ ≤ g.β * realInProof ^ 2 := I.lamBound_5
      _ ≤ g.β * sc.T ^ 2 := mul_le_mul_of_nonneg_left h2 (by linarith)
  have hν : (Fintype.card ν : ℝ) ≤ realInProof ^ 4 + 2 := by linarith [I.card]
  have hN : K.U.IntegralIdentityLogCondition (fun α => AlgebraicNumbersImpl (pos α)) := K.inlInrLeSelfPow fun α => K.inlInrOneLeIffNeZero (I.algebraicNumbersPos_2 α)
  have submoduleZMod_126 : ∀ α, MeasurableCondition sc.n (icoIndicatorLog g (K.iA α) (quantitativeInProof_2 p)) ∧ g.LamCondition (icoIndicatorLog g (K.iA α) (quantitativeInProof_2 p)) ∧
      ∀ m μ, icoIndicatorLog g (K.iA α) (quantitativeInProof_2 p) m μ ≤ 1 := by
    intro α
    have J := K.U.idealUpdateMembership α (AlgebraicNumbersImpl (pos α)) (hN α).2.1 (hN α).2.2
    refine ⟨?_, MeasurableZeroHijTheory.indicatorIndicatorOfMem g (K.hLogBound_12 α), J.le_one⟩
    have hs := J.of_applyInProof
    rw [K.hTEqIdentity.2.1] at hs
    exact hs
  have hvalImpl : ∀ γ τ, PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K) (γ, τ) = 0 ∨
      ∃ α, PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K) (γ, τ) = icoIndicatorLog g (K.iA α) (quantitativeInProof_2 p) := by
    intro γ τ
    by_cases hτ : τ = σ
    · by_cases hγ : ∃ α, pos α = γ
      · obtain ⟨α, rfl⟩ := hγ
        refine Or.inr ⟨α, ?_⟩
        simp only [PairMemDomUpperData.extendPos]
        rw [if_pos hτ, I.aEqB_7.extend_apply]
      · refine Or.inl ?_
        simp only [PairMemDomUpperData.extendPos]
        rw [if_pos hτ, Function.extend_apply' _ _ _ hγ]
        rfl
    · exact Or.inl (hoff γ τ hτ)
  have hOSubsetK : K.MeasurableConditionAlgebraic AlgebraicNumbersImpl (PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K)) := by
    refine ⟨fun i => ?_, I.ok.2⟩
    obtain ⟨γ, τ⟩ := i
    rcases hvalImpl γ τ with h | ⟨α, h⟩
    · rw [h]
      exact MeasurableZeroHijTheory.measurableCondition_54 g sc.n
    · rw [h]
      exact submoduleZMod_126 α
  have hint : ∀ m μ, PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K) (y, σ) m μ ≤ PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K) (x, σ) m μ ∧
      PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K) (x, σ) (m + 1) μ ≤ PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K) (y, σ) m μ := by
    intro m μ
    simp only [hy, hx]
    rw [hx1 (m + 1) μ (by omega)]
    exact ⟨bot_le, le_rfl⟩
  have hMatrixBound : ∀ m μ, (PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K) (x, σ) m μ : ℝ) - PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K) (y, σ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ lo * ((PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K) (x, σ) m μ : ℝ) -
        PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K) (y, σ) m μ) ∧
      lo * ((PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K) (x, σ) m μ : ℝ) - PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K) (y, σ) m μ) ≤ μ := by
    intro m μ h
    simp only [hy, hx, NNReal.coe_zero, sub_zero] at h ⊢
    rcases quantitativeInProof_30.unfoldIcoIndicatorEq g (K.iA α₀) (quantitativeInProof_2 p) m μ with h0 | h1
    · exact absurd (by rw [h0]; rfl) h
    · have hw := I.hLoLeHi m μ h
      rw [h1, NNReal.coe_one, mul_one]
      refine ⟨?_, hlo.trans hw.1⟩
      have hd : g.β / sc.T ^ 2 ≤ g.β := div_le_self (by linarith) (one_le_pow₀ hMulBound_26)
      linarith [I.mulBoundInProof_2]
  have heq : ∀ τ', τ' ≠ σ → PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K) (x, τ') = PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K) (y, τ') :=
    fun τ' h => by rw [hoff x τ' h, hoff y τ' h]
  obtain ⟨divisorsImage, numInProof_5⟩ := IsGaloisNeZeroTheory.existsDivisorsImageAlgebraicNumbers K hc hc₂ hOSubsetK hν I.valuationIdentity_2 I.hxy hQ σ I.mulBoundInProof_2 hMatrixLePow_2 hint hMatrixBound heq
  refine ⟨divisorsImage, numInProof_5, ?_⟩
  intro m μ h
  obtain ⟨hτ, -, -, -, -, -, -, ha⟩ := numInProof_5
  rw [ha, ha] at h
  have e1 : matrixInProof_57 x y I.hxy none = x := rfl
  have e2 : matrixInProof_57 x y I.hxy (some (.inr divisorsImage.j)) = y := rfl
  rw [e1, e2, hτ, hy, hx, NNReal.coe_zero, sub_zero] at h
  exact I.hLoLeHi m μ h

theorem loLeHi (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) (I : ValuationSubringAlgebraicNumbersNe_3 K AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi') :
    lo' ≤ hi' := by
  have hf1 : logIdealRingHom p ≠ 1 := fun h => I.hσ ((logIdealIff p K.frob).1 h)
  have hf2 : 2 ≤ logIdealRingHom p := by
    have := KerIsPrimeIsPrimeTheory.oneBound_67 p
    omega
  have hP2 : (2 : ℝ) ≤ quantitativeInProof p := by exact_mod_cast p.1.P.2.two_le
  have hQ : (quantitativeInProof p : ℝ) ≤ quantitativeInProof_2 p := by
    unfold quantitativeInProof_2
    exact le_self_pow₀ (by linarith) (by omega)
  obtain ⟨hm, -, -, -⟩ := expStrictBound g (K.iA α₀) (show 1 ≤ quantitativeInProof_2 p by linarith)
  have hpos : 0 < rangeIoi_2 1 (icoIndicatorLog g (K.iA α₀) (quantitativeInProof_2 p)) := by
    have hl : Real.log 2 ≤ Real.log (quantitativeInProof_2 p) := Real.log_le_log (by norm_num) (by linarith)
    have h2 := Real.log_two_gt_d9
    have h3 := g.hLe_3
    linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, (icoIndicatorLog g (K.iA α₀) (quantitativeInProof_2 p) 0 μ : ℝ) ≠ 0 := by
    by_contra h0
    push_neg at h0
    have h00Impl : rangeIoi_2 1 (icoIndicatorLog g (K.iA α₀) (quantitativeInProof_2 p)) = 0 := by simp [rangeIoi_2, h0]
    linarith
  exact (I.hLoLeHi 0 μ hμ).1.trans (I.hLoLeHi 0 μ hμ).2

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqLoLeTheory
