module
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.CastCharZeroIntegerData
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.PowEqRange
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.ExistsLocalResolutionDataTop

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.DivAddModMLeNTheory.MLeNToNNRealOneTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section LogCondition_3

variable {E : LocalResolutionData L}

theorem oneBound_40 (sc : UltrafilterTendstoAtTopRepData) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.expLeAdd
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.naturalInProof P hP
  linarith [(sc.existsComputableEffectiveCase P hP).2]

theorem oneBound_226 (E : LocalResolutionData L) : 1 ≤ E.Υ := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero)

theorem cardIsGaloisLe (E : LocalResolutionData L) : (5 : ℝ) ≤ E.Z := by
  have hc : Fintype.card E.w.D = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis E.w.b]
  have hd : 1 ≤ Fintype.card E.w.D := by
    rw [hc]
    exact Nat.card_pos
  have h5 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.mBound
  calc (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := h5
    _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := le_self_pow₀ (by linarith) (by omega)
    _ ≤ E.Z := E.pow_le

theorem expLeTop (E : LocalResolutionData L) : Real.exp (E.Z ^ 2) ≤ (E.top : ℝ) := by
  have hZImpl := cardIsGaloisLe E
  have hP : (3 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by
    have := E.mBound
    exact_mod_cast (by omega : 3 ≤ (E.p.1.P : ℕ))
  have memComplSingletonIff_5 : E.Z ^ 2 ≤ (⌈E.Z ^ 5⌉₊ : ℝ) :=
    le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) (Nat.le_ceil _)
  calc Real.exp (E.Z ^ 2) ≤ Real.exp (⌈E.Z ^ 5⌉₊ : ℝ) := Real.exp_le_exp.2 memComplSingletonIff_5
    _ = Real.exp 1 ^ ⌈E.Z ^ 5⌉₊ := (Real.exp_one_pow _).symm
    _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _
    _ = (E.top : ℝ) := by
        simp only [LocalResolutionData.top, Nat.cast_pow]

theorem mulLeTop_11 (F : E.NeZeroSubmoduleExpIdentityMLeNData) : F.q * E.Υ ≤ E.top := by
  have h : ((F.q * E.Υ : ℕ) : ℝ) ≤ (E.top : ℝ) := by
    push_cast
    exact F.diagonalLePow.trans (expLeTop E)
  exact_mod_cast h

theorem topInProof_58 (E : LocalResolutionData L) {m r q : ℕ} (h : E.NumberFieldCloseLogHeightSetupData m r q) : E.NumberFieldCloseLogHeightSetupData m r E.top := by
  obtain ⟨h1, h2, h3⟩ := h
  have hOneBound_29 : 1 ≤ E.Υ := oneBound_226 E
  have hq : q ≤ E.top := by
    rcases h3 with h3 | h3
    · exact le_trans (Nat.le_mul_of_pos_right q hOneBound_29) h3
    · exact h3.le
  exact ⟨le_trans h1 (by exact_mod_cast hq), le_trans h2 hq, Or.inr rfl⟩

theorem sideOneBound (F : E.NeZeroSubmoduleExpIdentityMLeNData) : E.NumberFieldCloseLogHeightSetupData F.m (2 * F.r) F.q := by
  obtain ⟨h1, h2, h3⟩ := F.side
  have hOneBound_29 : 1 ≤ E.Υ := oneBound_226 E
  have hPowEqLocalResolutionData : (1 : ℝ) ≤ E.Υ := by exact_mod_cast hOneBound_29
  have hY : 0 ≤ E.sc.Y ^ F.m := pow_nonneg (zero_le_one.trans (oneBound_40 E.sc)) _
  refine ⟨le_trans ?_ h1, le_trans ?_ h2, h3⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hPowEqLocalResolutionData (by norm_num)) hY
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hOneBound_29 (by norm_num))

theorem oneBoundSide (F : E.NeZeroSubmoduleExpIdentityMLeNData) : E.NumberFieldCloseLogHeightSetupData F.m (2 * F.r) F.q₁ := by
  obtain ⟨h1, h2, -⟩ := F.side
  have hOneBound_29 : 1 ≤ E.Υ := oneBound_226 E
  have hLtOfLtOfLeIdentity_6 : 0 < E.Υ := hOneBound_29
  have hLeTransIdentity_10 : F.q₁ * E.Υ ≤ F.q := by
    rw [F.q₁_eq]
    exact Nat.div_mul_le_self _ _
  have hqt := mulLeTop_11 F
  refine ⟨?_, ?_, Or.inl (hLeTransIdentity_10.trans ((Nat.le_mul_of_pos_right _ hOneBound_29).trans hqt))⟩
  · have hy : (1 : ℝ) ≤ E.sc.Y ^ F.m := one_le_pow₀ (oneBound_40 E.sc)
    rcases Nat.eq_or_lt_of_le hOneBound_29 with h | h
    · have hq : F.q₁ = F.q := by rw [F.q₁_eq, ← h, Nat.div_one]
      have h1Impl : (E.Υ : ℝ) = 1 := by exact_mod_cast h.symm
      rw [hq, h1Impl]
      rw [h1Impl] at h1
      simpa using h1
    · have hu : (2 : ℝ) ≤ E.Υ := by exact_mod_cast h
      have hdm := Nat.div_add_mod F.q E.Υ
      have hml := Nat.mod_lt F.q hLtOfLtOfLeIdentity_6
      have hlt : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by
        rw [F.q₁_eq]
        have : F.q < (F.q / E.Υ + 1) * E.Υ := by
          rw [add_mul, one_mul, mul_comm]
          omega
        exact_mod_cast this
      set y := E.sc.Y ^ F.m
      set u := (E.Υ : ℝ)
      have h3 : y * u ^ 3 < F.q₁ + 1 := by
        have hmul : y * u ^ 3 * u < ((F.q₁ : ℝ) + 1) * u := by
          calc y * u ^ 3 * u = y * u ^ 4 := by ring
            _ ≤ (F.q : ℝ) := h1
            _ < _ := hlt
        exact lt_of_mul_lt_mul_right hmul (by linarith)
      have hu2 : 4 ≤ u ^ 2 := by nlinarith
      have hyuImpl : 1 ≤ y * u ^ 2 := by nlinarith
      have hstepImpl : y * u ^ 2 + 1 ≤ y * u ^ 3 := by
        have : y * u ^ 3 = y * u ^ 2 * u := by ring
        rw [this]
        nlinarith
      linarith
  · rw [F.q₁_eq, Nat.le_div_iff_mul_le hLtOfLtOfLeIdentity_6]
    calc E.P ^ (2 * F.r) * E.Υ ^ 2 * E.Υ = E.P ^ (2 * F.r) * E.Υ ^ 3 := by ring
      _ ≤ E.P ^ (2 * F.r) * E.Υ ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hOneBound_29 (by norm_num))
      _ ≤ F.q := h2

end LogCondition_3

section TendstoFinsetSumCondition

variable {E : LocalResolutionData L}

theorem divPosMulPosLt (F : E.NeZeroSubmoduleExpIdentityMLeNData) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.hOneBound_2
  have hq : 0 < (E.intermediateFieldAlgebraicClosure - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.fderivIdentityLtPow; omega) hm
  show F.i < F.i + (E.intermediateFieldAlgebraicClosure - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.intermediateFieldAlgebraicClosure - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem subringInProof_147 (F : E.NeZeroSubmoduleExpIdentityMLeNData) : MeasurableBddAboveCarrier.subringInProof_3 E.g F.m F.polynomialMvPolynomial := by
  unfold NeZeroSubmoduleExpIdentityMLeNData.polynomialMvPolynomial
  refine AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.subringInProof_53 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · simp only [LocalResolutionData.toNNRealInProof_13]
    split_ifs
    · exact (Real.toNNReal_le_toNNReal (div_le_one_of_le₀ (F.hMulBound k) E.A.coe_nonneg)).trans_eq
        Real.toNNReal_one
    · exact zero_le_one
  · simp only [LocalResolutionData.toNNRealInProof_13]
    by_cases hc : (τ, j) = F.V ∧ k + 1 < F.r
    · rw [if_pos hc, if_pos ⟨hc.1, by have := hc.2; omega⟩]
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (F.antitoneInProof (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  · simp only [LocalResolutionData.toNNRealInProof_13]
    rw [if_neg]
    rintro ⟨_, h⟩
    have := F.r_le
    omega

theorem subringInProof_91 (F : E.NeZeroSubmoduleExpIdentityMLeNData) : MeasurableBddAboveCarrier.subringInProof_3 E.g F.m F.c := by
  unfold NeZeroSubmoduleExpIdentityMLeNData.c
  refine AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.subringInProof_53 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · split_ifs
    · exact zero_le_one
    · exact AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.oneBound_37 E F.r (fun _ _ k => F.hMulBound k) τ j k
  · split_ifs
    · exact le_rfl
    · exact AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.addBound_53 E F.r (fun _ _ => F.antitoneInProof) τ j k
  · split_ifs
    · rfl
    · exact AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.valueEqZero_107 E _ (F.r_le.trans hk) τ j

theorem subringResidueIdentity (F : E.NeZeroSubmoduleExpIdentityMLeNData) : MeasurableBddAboveCarrier.subringInProof_3 E.g F.m F.residueIdentity := by
  unfold NeZeroSubmoduleExpIdentityMLeNData.residueIdentity
  refine AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.subringInProof_53 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · exact AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.oneBound_37 E F.r (fun _ _ k => F.hMulBound k) τ j k
  · exact AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.addBound_53 E F.r (fun _ _ => F.antitoneInProof) τ j k
  · exact AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.valueEqZero_107 E _ (F.r_le.trans hk) τ j

theorem subringInProof_81 (F : E.NeZeroSubmoduleExpIdentityMLeNData) : MeasurableBddAboveCarrier.subringInProof_3 E.g F.m F.y := by
  refine IsGaloisNeZeroTheory_2.subringIdealInclusion E (fun τ j => ?_)
  simp only [artinLSeriesLocalResolutionData]
  split_ifs
  · exact F.valuationLeOne_2.trans F.r_le
  · exact Nat.zero_le _

theorem subringInProof_113 (F : E.NeZeroSubmoduleExpIdentityMLeNData) : MeasurableBddAboveCarrier.subringInProof_3 E.g F.m F.s := by
  refine IsGaloisNeZeroTheory_2.subringIdealInclusion E (fun τ j => ?_)
  have hV := divPosMulPosLt F
  have hf := F.valuationLeOne_2
  have hr := F.r_le
  simp only [Pi.add_apply, artinLSeriesLocalResolutionData]
  split_ifs with h1 h2 <;> omega

end TendstoFinsetSumCondition

theorem residueIdentityLeTop_2 : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData,
    (∀ a ∈ [F.y, F.s, F.polynomialMvPolynomial, F.residueIdentity, F.c], ∀ q ∈ [F.q, F.q₁, E.top], E.MatrixPosCardBitsData F.m a q) ∧
      (∀ q ∈ [F.q, F.q₁, E.top], E.NumberFieldCloseLogHeightSetupData F.m (2 * F.r) q) ∧ F.q * E.Υ ≤ E.top ∧ F.q₁ * E.Υ ≤ E.top := by
  obtain ⟨c₁, h₁⟩ := IsGaloisNeZeroTheory_3.existsLocalResolutionDataTop (L := L)
  refine ⟨c₁, fun E hE F => ?_⟩
  have hOneBound_29 := oneBound_226 E
  have hqt : F.q * E.Υ ≤ E.top := mulLeTop_11 F
  have hLeTransIdentity_10 : F.q₁ * E.Υ ≤ F.q := by
    rw [F.q₁_eq]
    exact Nat.div_mul_le_self _ _
  have hTopEqLeMulOfPosRight_2 : F.q₁ * E.Υ ≤ E.top := hLeTransIdentity_10.trans ((Nat.le_mul_of_pos_right _ hOneBound_29).trans hqt)
  have hTopEqLeMulOfPosRight : F.q₁ ≤ E.top := (Nat.le_mul_of_pos_right _ hOneBound_29).trans hTopEqLeMulOfPosRight_2
  have sq := sideOneBound F
  have sq₁ := oneBoundSide F
  have st := topInProof_58 E sq
  have elimSym_2 : ∀ a, MeasurableBddAboveCarrier.subringInProof_3 E.g F.m a → E.MatrixPosCardBitsData F.m a F.q := fun a ha =>
    ⟨F.hOneLeM, F.m_le_n, F.realInProof_10, ha, F.adm⟩
  have hon : ∀ a ∈ [F.y, F.s, F.polynomialMvPolynomial, F.residueIdentity, F.c], MeasurableBddAboveCarrier.subringInProof_3 E.g F.m a := by
    intro a ha
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact subringInProof_81 F
    · exact subringInProof_113 F
    · exact subringInProof_147 F
    · exact subringResidueIdentity F
    · exact subringInProof_91 F
  refine ⟨fun a ha q hq => ?_, fun q hq => ?_, hqt, hTopEqLeMulOfPosRight_2⟩
  · have h0 := elimSym_2 a (hon a ha)
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact h0
    · exact h₁ E hE F.m (2 * F.r) F.q F.q₁ a h0 sq₁ hTopEqLeMulOfPosRight
    · exact h₁ E hE F.m (2 * F.r) F.q E.top a h0 st le_rfl
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact sq
    · exact sq₁
    · exact st

theorem subringInProof_271 {E : LocalResolutionData L} {m : ℕ} {a : MeasurableBddAboveCarrier L} (h : MeasurableBddAboveCarrier.subringInProof_3 E.g m a) {t : ℝ≥0} (ht : t ≤ 1) :
    MeasurableBddAboveCarrier.subringInProof_3 E.g m (t • a) := by
  intro τ
  obtain ⟨h1, h2, h3⟩ := h τ
  refine ⟨?_, ⟨fun k i hi μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩, fun k μ => ?_⟩
  · unfold MeasurableCondition at h1 ⊢
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := h1
    refine ⟨fun k => ?_, ⟨B, fun k μ => ?_⟩, fun k μ => ?_, fun k hk => ?_⟩
    · simp only [Pi.smul_apply]
      exact (hm k).const_smul t
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact (mul_le_of_le_one_left bot_le ht).trans (hB k μ)
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hd k μ) bot_le
    · simp only [Pi.smul_apply, hz k hk, _root_.smul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, h2.1 k i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul, h2.2 k μ hμ, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_one' ht (h3 k μ)

end ArtinLSeries.LocalResolutionData.DivAddModMLeNTheory.MLeNToNNRealOneTheory

end
