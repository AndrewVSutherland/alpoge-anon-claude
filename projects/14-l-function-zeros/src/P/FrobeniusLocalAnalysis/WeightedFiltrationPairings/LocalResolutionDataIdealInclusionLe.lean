module
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ResidueField
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.PowEqRange

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.OneLeDivIffIsGaloisTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section rLe

private theorem oneBound_304 (sc : UltrafilterTendstoAtTopRepData) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.expLeAdd
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.naturalInProof P hP
  linarith [(sc.existsComputableEffectiveCase P hP).2]

private theorem logNeI {E : LocalResolutionData L} {τ : L ≃ₐ[ℚ] L} {i : ℕ} (hi : i + E.m₁ < E.intermediateFieldAlgebraicClosure) :
    (E.logInProof_8 (τ, i)).2 ≠ i := by
  have h1 := E.hOneBound_2
  have hk : 1 ≤ (E.intermediateFieldAlgebraicClosure - 1 - i) / E.m₁ := by
    rw [Nat.one_le_div_iff (by omega)]
    omega
  have h2 : 1 * E.m₁ ≤ (E.intermediateFieldAlgebraicClosure - 1 - i) / E.m₁ * E.m₁ := Nat.mul_le_mul_right _ hk
  simp only [LocalResolutionData.logInProof_8]
  omega

private theorem addBound_627 {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData) (τ' : L ≃ₐ[ℚ] L) (j : ℕ) :
    (artinLSeriesLocalResolutionData F.τ F.i F.f + artinLSeriesLocalResolutionData F.V.1 F.V.2 F.r) τ' j ≤ F.m := by
  have hNeInProof : F.V.2 ≠ F.i := logNeI (E := E) (τ := F.τ) F.fderivIdentityLtPow
  have hf := F.valuationLeOne_2
  have hr := F.r_le
  simp only [Pi.add_apply, artinLSeriesLocalResolutionData]
  by_cases h1 : τ' = F.τ ∧ j = F.i
  · have h2 : ¬ (τ' = F.V.1 ∧ j = F.V.2) := fun h2 => hNeInProof (h2.2.symm.trans h1.2)
    rw [if_pos h1, if_neg h2]
    omega
  · rw [if_neg h1]
    split_ifs <;> omega

private theorem subringInProof_81 {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData) : MeasurableBddAboveCarrier.subringInProof_3 E.g F.m F.y := by
  have hf := F.valuationLeOne_2
  have hr := F.r_le
  refine IsGaloisNeZeroTheory_2.subringIdealInclusion E fun τ' j => ?_
  simp only [artinLSeriesLocalResolutionData]
  split_ifs <;> omega

private theorem subringInProof_113 {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData) : MeasurableBddAboveCarrier.subringInProof_3 E.g F.m F.s :=
  IsGaloisNeZeroTheory_2.subringIdealInclusion E fun τ' j => addBound_627 F τ' j

private theorem oneBound_146 {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.toNNRealInProof_13 F.σ F.r F.V τ j k ≤ 1 := by
  unfold LocalResolutionData.toNNRealInProof_13
  split_ifs
  · have h1 : F.σ k / (E.A : ℝ) ≤ 1 := div_le_one_of_le₀ (F.hMulBound k) E.A.coe_nonneg
    exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
  · exact zero_le_one

private theorem subringInProof_147 {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData) : MeasurableBddAboveCarrier.subringInProof_3 E.g F.m F.polynomialMvPolynomial := by
  unfold NeZeroSubmoduleExpIdentityMLeNData.polynomialMvPolynomial
  apply AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.subringInProof_53 E
  · exact oneBound_146 F
  · intro τ j k
    unfold LocalResolutionData.toNNRealInProof_13
    by_cases hc : (τ, j) = F.V ∧ k + 1 < F.r
    · rw [if_pos hc, if_pos ⟨hc.1, Nat.lt_of_succ_lt hc.2⟩]
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (F.antitoneInProof (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  · intro τ j k hk
    have hr := F.r_le
    unfold LocalResolutionData.toNNRealInProof_13
    rw [if_neg]
    rintro ⟨-, h⟩
    omega

private theorem subringInProof_91 {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData) : MeasurableBddAboveCarrier.subringInProof_3 E.g F.m F.c := by
  unfold NeZeroSubmoduleExpIdentityMLeNData.c
  apply AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.subringInProof_53 E
  · intro τ j k
    split_ifs
    · exact zero_le_one
    · exact AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.oneBound_37 E F.r (fun _ _ k => F.hMulBound k) τ j k
  · intro τ j k
    split_ifs
    · exact le_rfl
    · exact AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.addBound_53 E F.r (fun _ _ => F.antitoneInProof) τ j k
  · intro τ j k hk
    split_ifs
    · rfl
    · exact AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.valueEqZero_107 E _ (le_trans F.r_le hk) τ j

private theorem existsLocalResolutionDataArtin {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData) : IntegralIdentityLogCondition E.w E.sc F.m F.q₁ := by
  obtain ⟨h1, h2⟩ := F.adm
  obtain ⟨hs, -, -⟩ := F.side
  have hY : (1 : ℝ) ≤ E.sc.Y ^ F.m := one_le_pow₀ (oneBound_304 E.sc)
  have hCastPosIdentity_5 : 0 < F.q₁ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hDivLeSelfIdentity_3 : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  have hLtOfLtOfLeIdentity_6 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hlo : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.hPowBound_9
    unfold LocalResolutionData.Υ
    push_cast
    exact this
  refine ⟨?_, ?_⟩
  · rcases Nat.lt_or_ge E.Υ 2 with hOneBound_29 | hOneBound_29
    · have hOneLeIffNeZeroIdentity : E.Υ = 1 := by omega
      have hq : F.q₁ = F.q := by    rw [F.q₁_eq, hOneLeIffNeZeroIdentity, Nat.div_one]
      rw [hq]
      exact h1
    · have hu : (2 : ℝ) ≤ E.Υ := by exact_mod_cast hOneBound_29
      have hlt : F.q < (F.q₁ + 1) * E.Υ := by
        rw [F.q₁_eq]
        exact Nat.lt_div_mul_add hLtOfLtOfLeIdentity_6 |>.trans_eq (by ring)
      have hlt' : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by exact_mod_cast hlt
      have hByIdentity_607 : E.sc.lo ≤ (E.Υ : ℝ) := by
        rcases le_or_gt E.sc.lo 1 with h | h
        · linarith
        · nlinarith
      have e1 : E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3 < (F.q₁ : ℝ) + 1 := by
        have h4 : (E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3) * (E.Υ : ℝ) < ((F.q₁ : ℝ) + 1) * (E.Υ : ℝ) := by
          calc (E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3) * (E.Υ : ℝ) = E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 4 := by ring
            _ ≤ (F.q : ℝ) := hs
            _ < _ := hlt'
        exact lt_of_mul_lt_mul_right h4 (by positivity)
      have e2 : (E.Υ : ℝ) + 1 ≤ (E.Υ : ℝ) ^ 3 := by
        have hu0 : (0 : ℝ) ≤ E.Υ := by positivity
        have hsq : (4 : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
        have h3 : (E.Υ : ℝ) * 4 ≤ (E.Υ : ℝ) * (E.Υ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq hu0
        nlinarith
      have e3Impl : E.sc.Y ^ F.m * E.sc.lo ≤ E.sc.Y ^ F.m * (E.Υ : ℝ) :=
        mul_le_mul_of_nonneg_left hByIdentity_607 (by positivity)
      have e4 : E.sc.Y ^ F.m * ((E.Υ : ℝ) + 1) ≤ E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left e2 (by positivity)
      nlinarith
  · have differentiableOnEqExp : Real.log F.q₁ ≤ Real.log F.q :=
      Real.log_le_log (by exact_mod_cast hCastPosIdentity_5) (by exact_mod_cast hDivLeSelfIdentity_3)
    calc (Fintype.card E.w.D : ℝ) * Real.log F.q₁ ≤ (Fintype.card E.w.D : ℝ) * Real.log F.q :=
          mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity)
      _ ≤ E.sc.T := h2

end rLe

theorem existsLocalResolutionData : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData,
    E.MatrixPosCardBitsData F.m F.y F.q ∧ E.MatrixPosCardBitsData F.m F.y F.q₁ ∧ E.MatrixPosCardBitsData F.m F.polynomialMvPolynomial F.q ∧ E.MatrixPosCardBitsData F.m F.s F.q₁ ∧ E.MatrixPosCardBitsData F.m F.c F.q := by
  refine ⟨0, fun E _ F => ?_⟩
  have base : 1 ≤ F.m ∧ F.m ≤ E.sc.n ∧ (F.m : ℝ) ≤ E.Z := ⟨F.hOneLeM, F.m_le_n, F.realInProof_10⟩
  exact ⟨⟨base.1, base.2.1, base.2.2, subringInProof_81 F, F.adm⟩, ⟨base.1, base.2.1, base.2.2, subringInProof_81 F, existsLocalResolutionDataArtin F⟩,
    ⟨base.1, base.2.1, base.2.2, subringInProof_147 F, F.adm⟩, ⟨base.1, base.2.1, base.2.2, subringInProof_113 F, existsLocalResolutionDataArtin F⟩,
    ⟨base.1, base.2.1, base.2.2, subringInProof_91 F, F.adm⟩⟩

theorem localResolutionDataIdealInclusionLe {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData) : ∀ τ k μ, F.polynomialMvPolynomial τ k μ ≤ F.s τ k μ := by
  intro τ k μ
  simp only [NeZeroSubmoduleExpIdentityMLeNData.polynomialMvPolynomial, NeZeroSubmoduleExpIdentityMLeNData.s, LocalResolutionData.coneAckMembershipNe, LocalResolutionData.idealInclusion]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hc : (τ, j) = F.V ∧ k < F.r
  · have hMulNonneg := hc.2
    have hV : artinLSeriesLocalResolutionData F.V.1 F.V.2 F.r τ j = F.r := by
      unfold artinLSeriesLocalResolutionData
      rw [if_pos ⟨congrArg Prod.fst hc.1, congrArg Prod.snd hc.1⟩]
    have h1 := oneBound_146 F τ j k
    split_ifs with hk
    · calc E.toNNRealInProof_13 F.σ F.r F.V τ j k * (E.framePre_2 j).indicator 1 μ
          ≤ 1 * (E.framePre_2 j).indicator 1 μ := mul_le_mul_of_nonneg_right h1 (zero_le)
        _ = _ := one_mul _
    · exfalso
      apply hk
      simp only [Pi.add_apply, hV]
      omega
  · have h0 : E.toNNRealInProof_13 F.σ F.r F.V τ j k = 0 := by
      unfold LocalResolutionData.toNNRealInProof_13
      rw [if_neg hc]
    rw [h0, zero_mul]
    exact zero_le

end ArtinLSeries.LocalResolutionData.OneLeDivIffIsGaloisTheory

end
