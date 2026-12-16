module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.MeasurableConditionAlgebraic

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqSumEmptyTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

omit [IsGalois ℚ L] in
theorem numberFieldEqM (m : ℕ) : NumberField.house (((m : 𝓞 L) : L)) = m := by
  have h := NumberField.house_intCast (K := L) (m : ℤ)
  simpa using h

set_option maxHeartbeats 800000 in
theorem powLtCard {w : PairMemDomUpperData L} {c₂ cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c₂ cF sc g realInProof σ p κ) (hc : 1 ≤ c₂) {N : ℕ}
    (hN : K.NumberFieldCloseLogHeightSetupData N) (hY : 1 ≤ sc.Y) :
    ∃ N₁ ρ : ℕ, K.Γ ^ 2 ∣ N ∧ K.Γ ^ 2 ∣ N₁ ∧ K.Γ ^ 2 ∣ ρ ∧ 1 < K.Γ ∧ 0 < N / K.Γ ^ 2 ∧ 0 < N₁ / K.Γ ^ 2 ∧
      N₁ ≤ N ∧ K.CardLogCondition N₁ ∧ K.CardLogCondition ρ ∧ K.CardLogCondition (N / K.Γ ^ 2) ∧
      N / K.Γ ^ 2 * K.Γ ≤ 2 * N₁ ∧ ρ * K.Γ ≤ 2 * N₁ ∧
      (Fintype.card w.D : ℝ) * N₁ / N ≤ sc.τ / 4 ∧
      (Fintype.card w.D : ℝ) * (w.algebraMapInProof * ((w.algebraMapInProof * (quantitativeInProof p : ℕ)) * (w.algebraMapInProof * Fintype.card w.D * ρ))) / N₁ ≤ sc.τ / 4 ∧
      Real.log (1 + NumberField.house (((K.Γ ^ 2 : ℕ) : 𝓞 L) : L)) ≤ sc.T ^ 2 ∧
      Real.log (1 + w.algebraMapInProof * (quantitativeInProof p : ℕ)) ≤ sc.T ^ 2 := by
  classical
  obtain ⟨⟨⟨-, hArithmeticActionMemSubmodule⟩, -, -, hPowBound_72, hLoBound_3, -, -, -, -⟩, -⟩ := K.logBound
  have hT := K.T_eq
  have isOpenInProof_32 := K.hRealBound
  have hDifferentiableOnIdentity : K.tEq.Y = sc.Y := K.hTEqIdentity.2.2.1
  have hn : K.tEq.n = sc.n := K.hTEqIdentity.2.1
  have hT0Impl : K.tEq.T = sc.T := K.hTEqIdentity.2.2.2.1
  obtain ⟨inlInr, hdvd, hNoetherian, hInlInr⟩ := hN
  rw [hDifferentiableOnIdentity, hn, hT0Impl] at hNoetherian
  have hTBound_2 := sc.tEqLeSelfPowLe
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have logInProof_149 : sc.T ≤ g.β := (le_self_pow₀ coefficientNormInProof (by omega)).trans hPowBound_72
  have hLeSelfPowIdentity_4 : realInProof ^ 30 ≤ g.β := by rw [← hT]; exact logInProof_149
  have hLeSelfPowIdentity_10 : realInProof ≤ sc.T := by rw [hT]; exact le_self_pow₀ (by linarith) (by norm_num)
  have hExpPosIdentity : 0 < g.β := g.hValuePos
  have hLeTransIdentity_39 : 100 ≤ g.β := by linarith
  have hS : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.expLeAdd
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P0, hP0⟩ := hS
  have hLtOfMulLtMulLeft : sc.lo ≤ sc.Y := (sc.existsComputableEffectiveCase P0 hP0).1.trans (sc.existsComputableEffectiveCase P0 hP0).2
  have hRealEqBy_3 : 10000 ≤ g.β * realInProof := by
    have h1 : (100 : ℝ) * 100 ≤ g.β * realInProof := mul_le_mul hLeTransIdentity_39 isOpenInProof_32 (by norm_num) (by linarith)
    linarith
  have hMulEqMulLeMulOfNonnegLeft_9 : g.β * realInProof ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hLeSelfPowIdentity_10 hExpPosIdentity.le
  have hMulIdentity_171 : 1 ≤ g.β * sc.T := by linarith
  have invNonneg : g.β * realInProof ≤ sc.Y :=
    hMulEqMulLeMulOfNonnegLeft_9.trans ((le_self_pow₀ hMulIdentity_171 (by omega)).trans (hLoBound_3.trans hLtOfMulLtMulLeft))
  have hHahnSeriesIdentity : 1 ≤ sc.Y := hY
  have hLogBound_41 : Real.log sc.Y ≤ sc.T := by
    have h0 : 0 ≤ Real.log sc.Y := Real.log_nonneg hHahnSeriesIdentity
    have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.nBound
    exact (le_mul_of_one_le_left h0 hn1).trans sc.hLogLeT
  have hLogBound_52 : Real.log (g.β * realInProof) ≤ sc.T :=
    (Real.log_le_log (by linarith) invNonneg).trans hLogBound_41
  have hG3 : (g.β * realInProof) ^ 3 ≤ (K.Γ : ℝ) := K.hRealBound_2
  have subgroupInProof_13 : (K.Γ : ℝ) ≤ (g.β * realInProof) ^ 4 := K.hRealBound_4
  have hPowEqMulPow : g.β ^ 3 * realInProof ^ 3 ≤ (K.Γ : ℝ) := by rw [← mul_pow]; exact hG3
  have hLtOfMulLtMulLeft_3 : 10000 ≤ (K.Γ : ℝ) :=
    hRealEqBy_3.trans ((le_self_pow₀ (by linarith) (by norm_num)).trans hG3)
  have hMatrixIdentity_2 : 0 < (K.Γ : ℝ) := by linarith
  have hProdPosIdentity : 0 < K.Γ := by exact_mod_cast hMatrixIdentity_2
  have hLtOfLtOfLeIdentity_13 := sc.valuePos_2
  have hAlgebraMapIdentity_9 : 1 ≤ sc.τ * g.β := by
    have h1 := mul_le_mul_of_nonneg_right hArithmeticActionMemSubmodule hExpPosIdentity.le
    rwa [inv_mul_cancel₀ hExpPosIdentity.ne'] at h1
  have hInrIdentity_15 : g.β ^ 2 * realInProof ^ 3 ≤ sc.τ * (K.Γ : ℝ) := by
    calc g.β ^ 2 * realInProof ^ 3 ≤ (sc.τ * g.β) * (g.β ^ 2 * realInProof ^ 3) :=
          le_mul_of_one_le_left (by positivity) hAlgebraMapIdentity_9
      _ = sc.τ * (g.β ^ 3 * realInProof ^ 3) := by ring
      _ ≤ sc.τ * (K.Γ : ℝ) := mul_le_mul_of_nonneg_left hPowEqMulPow hLtOfLtOfLeIdentity_13.le
  have hRealEqBy : 4 ≤ realInProof ^ 27 := by
    calc (4 : ℝ) ≤ realInProof := by linarith
      _ ≤ realInProof ^ 27 := le_self_pow₀ (by linarith) (by norm_num)
  have hCBound_5 : 4 * realInProof ^ 3 ≤ g.β := by
    calc 4 * realInProof ^ 3 ≤ realInProof ^ 27 * realInProof ^ 3 := by gcongr
      _ = realInProof ^ 30 := by ring
      _ ≤ g.β := hLeSelfPowIdentity_4
  have hPowEqLeSelfPow_11 : g.β ≤ g.β ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hbig : 4 * realInProof ^ 6 ≤ sc.τ * (K.Γ : ℝ) := by
    calc 4 * realInProof ^ 6 = (4 * realInProof ^ 3) * realInProof ^ 3 := by ring
      _ ≤ g.β * realInProof ^ 3 := by gcongr
      _ ≤ g.β ^ 2 * realInProof ^ 3 := by gcongr
      _ ≤ sc.τ * (K.Γ : ℝ) := hInrIdentity_15
  have hLeTransIdentity_13 : 100 ≤ w.algebraMapInProof := w.algebraMapInProof_5.hundred
  have hCardEqFinrankPos : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.algebraMapInProof_5.finrankPos
  have hcP : w.algebraMapInProof < (quantitativeInProof p : ℝ) := K.hAlgebraMapStrictBound_2
  have hd1Impl : 1 ≤ Fintype.card w.D := w.cardPos
  have hP1 : (1 : ℝ) ≤ (quantitativeInProof p : ℝ) := by linarith
  have hPdimT : (quantitativeInProof p : ℝ) ≤ realInProof := (le_self_pow₀ hP1 (by omega)).trans K.primrecSuccNonneg
  have hcTImpl : w.algebraMapInProof ≤ realInProof := by linarith
  have hdT : (Fintype.card w.D : ℝ) ≤ realInProof := by linarith
  have hd0Impl : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  generalize hMatrixNonneg : sc.Y ^ sc.n * (g.β * sc.T) ^ (cF : ℝ) = A at hNoetherian
  have hA1 : 1 ≤ A := by
    rw [← hMatrixNonneg]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hHahnSeriesIdentity) (Real.one_le_rpow hMulIdentity_171 (Nat.cast_nonneg _))
  have hPowEqLeMulOfOneLeLeft_8 : (K.Γ : ℝ) ^ 4 ≤ N := (le_mul_of_one_le_left (by positivity) hA1).trans hNoetherian
  have hG1Impl : (1 : ℝ) ≤ (K.Γ : ℝ) := by linarith
  have hPowEqPowLePowRight_52 : (K.Γ : ℝ) ^ 2 ≤ (K.Γ : ℝ) ^ 4 := pow_le_pow_right₀ hG1Impl (by norm_num)
  have hPowEqPowLePowRight_32 : (K.Γ : ℝ) ^ 3 ≤ (K.Γ : ℝ) ^ 4 := pow_le_pow_right₀ hG1Impl (by norm_num)
  have hPowEqBy_163 : (2 : ℝ) ≤ (K.Γ : ℝ) ^ 2 := by
    have h1 : (K.Γ : ℝ) ≤ (K.Γ : ℝ) ^ 2 := le_self_pow₀ hG1Impl (by norm_num)
    linarith
  have hNpos : (0 : ℝ) < N := by positivity
  obtain ⟨q3Impl, hq3⟩ : ∃ q : ℕ, q = N / K.Γ ^ 3 := ⟨_, rfl⟩
  obtain ⟨q4Impl, hq4⟩ : ∃ q : ℕ, q = N / K.Γ ^ 4 := ⟨_, rfl⟩
  have e3Impl : (K.Γ : ℝ) ^ 3 * q3Impl + ((N % K.Γ ^ 3 : ℕ) : ℝ) = N := by
    rw [hq3]; exact_mod_cast Nat.div_add_mod N (K.Γ ^ 3)
  have maxLeMaxRightMap : ((N % K.Γ ^ 3 : ℕ) : ℝ) < (K.Γ : ℝ) ^ 3 := by
    exact_mod_cast Nat.mod_lt N (pow_pos hProdPosIdentity 3)
  have e4 : (K.Γ : ℝ) ^ 4 * q4Impl + ((N % K.Γ ^ 4 : ℕ) : ℝ) = N := by
    rw [hq4]; exact_mod_cast Nat.div_add_mod N (K.Γ ^ 4)
  have modelInProof : ((N % K.Γ ^ 4 : ℕ) : ℝ) < (K.Γ : ℝ) ^ 4 := by
    exact_mod_cast Nat.mod_lt N (pow_pos hProdPosIdentity 4)
  have addBound : (0 : ℝ) ≤ ((N % K.Γ ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have zMod_4 : (0 : ℝ) ≤ ((N % K.Γ ^ 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hByIdentity_319 : (1 : ℝ) ≤ q4Impl := by
    have h1 : (0 : ℝ) < q4Impl := by
      by_contra h
      have h0 : (q4Impl : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
      rw [h0] at e4
      linarith
    have h2 : 0 < q4Impl := by exact_mod_cast h1
    exact_mod_cast h2
  have hLeTransIdentity_12 : ((K.Γ ^ 2 * (q3Impl + 1) : ℕ) : ℝ) = (K.Γ : ℝ) ^ 2 * (q3Impl + 1) := by push_cast; ring
  have hρr : ((K.Γ ^ 2 * q4Impl : ℕ) : ℝ) = (K.Γ : ℝ) ^ 2 * q4Impl := by push_cast; ring
  have hPowIdentity_284 : (0 : ℝ) < (K.Γ : ℝ) ^ 2 * (q3Impl + 1) := by positivity
  have hPowIdentity_247 : (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (q3Impl + 1)) = (K.Γ : ℝ) ^ 3 * q3Impl + (K.Γ : ℝ) ^ 3 := by ring
  have hlt1 : (N : ℝ) < (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (q3Impl + 1)) := by
    rw [hPowIdentity_247]; linarith
  have hle1 : (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (q3Impl + 1)) ≤ N + (K.Γ : ℝ) ^ 3 := by
    rw [hPowIdentity_247]; linarith
  have hPowEqBy_269 : (K.Γ : ℝ) ^ 3 ≤ ((K.Γ : ℝ) - 1) * N := by
    calc (K.Γ : ℝ) ^ 3 ≤ (K.Γ : ℝ) ^ 3 * (((K.Γ : ℝ) - 1) * (K.Γ : ℝ)) :=
          le_mul_of_one_le_right (by positivity)
            (by have h1 := mul_le_mul (by linarith : (1 : ℝ) ≤ (K.Γ : ℝ) - 1) hG1Impl (by norm_num) (by linarith)
                linarith)
      _ = ((K.Γ : ℝ) - 1) * (K.Γ : ℝ) ^ 4 := by ring
      _ ≤ ((K.Γ : ℝ) - 1) * N := mul_le_mul_of_nonneg_left hPowEqLeMulOfOneLeLeft_8 (by linarith)
  have hSubmoduleMatrixIdentity_15 : (K.Γ : ℝ) ^ 2 * (q3Impl + 1) ≤ N := by
    refine le_of_mul_le_mul_left ?_ hMatrixIdentity_2
    have h1 : ((K.Γ : ℝ) - 1) * N = (K.Γ : ℝ) * N - N := by ring
    linarith
  have hGBound_2 : (K.Γ : ℝ) ^ 2 * q4Impl * (K.Γ : ℝ) < (K.Γ : ℝ) ^ 2 * (q3Impl + 1) := by
    refine lt_of_mul_lt_mul_left ?_ hMatrixIdentity_2.le
    have h1 : (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * q4Impl * (K.Γ : ℝ)) = (K.Γ : ℝ) ^ 4 * q4Impl := by ring
    rw [h1]; linarith
  have hCastNonnegIdentity_24 : (0 : ℝ) ≤ q4Impl := Nat.cast_nonneg _
  have hWideBound : (K.Γ : ℝ) ^ 2 * q4Impl ≤ N := by
    have h1 := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_52 hCastNonnegIdentity_24
    linarith
  have hMulEqMulLeMul_3 : A ≤ (K.Γ : ℝ) ^ 2 * q4Impl := by
    have h1 : A < q4Impl + 1 := by
      by_contra h
      have h2 : (q4Impl : ℝ) + 1 ≤ A := not_lt.1 h
      have h3 := mul_le_mul_of_nonneg_right h2 (pow_pos hMatrixIdentity_2 4).le
      have h4 : ((q4Impl : ℝ) + 1) * (K.Γ : ℝ) ^ 4 = (K.Γ : ℝ) ^ 4 * q4Impl + (K.Γ : ℝ) ^ 4 := by ring
      linarith
    have h5 := mul_le_mul_of_nonneg_right hPowEqBy_163 hCastNonnegIdentity_24
    linarith
  have hDivLeOneIdentity_2 : A ≤ (K.Γ : ℝ) ^ 2 * (q3Impl + 1) := by
    have hA0Impl : (0 : ℝ) ≤ A := by linarith
    have h1 : (K.Γ : ℝ) ^ 3 * (A * (K.Γ : ℝ)) < (K.Γ : ℝ) ^ 3 * ((q3Impl : ℝ) + 1) := by
      have h2 : (K.Γ : ℝ) ^ 3 * (A * (K.Γ : ℝ)) = A * (K.Γ : ℝ) ^ 4 := by ring
      have h3 : (K.Γ : ℝ) ^ 3 * ((q3Impl : ℝ) + 1) = (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (q3Impl + 1)) := by ring
      rw [h2, h3]; linarith
    have h4 : A * (K.Γ : ℝ) < (q3Impl : ℝ) + 1 := lt_of_mul_lt_mul_left h1 (by positivity)
    have h5 : A ≤ A * (K.Γ : ℝ) := le_mul_of_one_le_right hA0Impl hG1Impl
    have h6Impl : (q3Impl : ℝ) + 1 ≤ (K.Γ : ℝ) ^ 2 * (q3Impl + 1) := le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  have hPowIdentity_302 : ((N / K.Γ ^ 2 : ℕ) : ℝ) = N / (K.Γ : ℝ) ^ 2 := by
    rw [Nat.cast_div hdvd (by positivity)]; push_cast; ring
  have hNsImpl : (K.Γ : ℝ) ^ 2 * (N / (K.Γ : ℝ) ^ 2) = N := by field_simp
  have hCardBound_12 : ∀ M : ℕ, 0 < M → A ≤ (M : ℝ) → M ≤ N → K.CardLogCondition M := by
    intro M hM phiInProof_4 hMN
    unfold ValuationSubringLogBoundTEqTEqData.CardLogCondition
    refine ⟨hM.ne', ?_, ?_⟩
    · rw [hDifferentiableOnIdentity, hn, hT0Impl, hMatrixNonneg]; exact phiInProof_4
    · have hMr : (0 : ℝ) < M := by exact_mod_cast hM
      have hLtOfMulLtMulLeft_2 : (M : ℝ) ≤ N := by exact_mod_cast hMN
      calc (Fintype.card w.D : ℝ) * Real.log M ≤ Fintype.card w.D * Real.log N :=
            mul_le_mul_of_nonneg_left (Real.log_le_log hMr hLtOfMulLtMulLeft_2) hd0Impl
        _ ≤ realInProof := hInlInr
  have hPowEqBy_206 : K.Γ ^ 2 * (q3Impl + 1) ≤ N := by
    have h1 : ((K.Γ ^ 2 * (q3Impl + 1) : ℕ) : ℝ) ≤ N := by rw [hLeTransIdentity_12]; exact hSubmoduleMatrixIdentity_15
    exact_mod_cast h1
  have hPowEqBy_299 : K.Γ ^ 2 * q4Impl ≤ N := by
    have h1 : ((K.Γ ^ 2 * q4Impl : ℕ) : ℝ) ≤ N := by rw [hρr]; exact hWideBound
    exact_mod_cast h1
  have hs0 : 0 < N / K.Γ ^ 2 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero inlInr) hdvd) (pow_pos hProdPosIdentity 2)
  refine ⟨K.Γ ^ 2 * (q3Impl + 1), K.Γ ^ 2 * q4Impl, hdvd, dvd_mul_right _ _, dvd_mul_right _ _, ?_, hs0, ?_, hPowEqBy_206,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (1 : ℝ) < K.Γ by linarith)
  · rw [Nat.mul_div_cancel_left _ (pow_pos hProdPosIdentity 2)]; omega
  · refine hCardBound_12 _ (Nat.mul_pos (pow_pos hProdPosIdentity 2) (Nat.succ_pos _)) ?_ hPowEqBy_206
    rw [hLeTransIdentity_12]; exact hDivLeOneIdentity_2
  · refine hCardBound_12 _ ?_ ?_ hPowEqBy_299
    · have h1 : (0 : ℝ) < ((K.Γ ^ 2 * q4Impl : ℕ) : ℝ) := by rw [hρr]; positivity
      exact_mod_cast h1
    · rw [hρr]; exact hMulEqMulLeMul_3
  · refine hCardBound_12 _ hs0 ?_ (Nat.div_le_self _ _)
    rw [hPowIdentity_302]
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hPowEqPowLePowRight_52 (by linarith : (0 : ℝ) ≤ A)
    linarith
  · have h1 : ((N / K.Γ ^ 2 : ℕ) : ℝ) * (K.Γ : ℝ) ≤ 2 * ((K.Γ ^ 2 * (q3Impl + 1) : ℕ) : ℝ) := by
      rw [hPowIdentity_302, hLeTransIdentity_12]
      have h2 : (N : ℝ) / (K.Γ : ℝ) ^ 2 * (K.Γ : ℝ) = N / (K.Γ : ℝ) := by field_simp
      rw [h2, div_le_iff₀ hMatrixIdentity_2]
      have h3 : 2 * ((K.Γ : ℝ) ^ 2 * (q3Impl + 1)) * (K.Γ : ℝ) =
          (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (q3Impl + 1)) + (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (q3Impl + 1)) := by ring
      have h4 : 0 < (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (q3Impl + 1)) := by positivity
      linarith
    exact_mod_cast h1
  · have h1 : ((K.Γ ^ 2 * q4Impl : ℕ) : ℝ) * (K.Γ : ℝ) ≤ 2 * ((K.Γ ^ 2 * (q3Impl + 1) : ℕ) : ℝ) := by
      rw [hρr, hLeTransIdentity_12]; linarith
    exact_mod_cast h1
  · rw [hLeTransIdentity_12, div_le_iff₀ hNpos]
    have h8Impl : 8 * (Fintype.card w.D : ℝ) ≤ sc.τ * (K.Γ : ℝ) := by
      have h10Impl : (2 : ℝ) ≤ realInProof ^ 5 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
      have h9Impl : 8 * realInProof ≤ 4 * realInProof ^ 6 := by
        have h11Impl := mul_le_mul_of_nonneg_left h10Impl (by linarith : (0 : ℝ) ≤ realInProof)
        have h12 : realInProof * realInProof ^ 5 = realInProof ^ 6 := by ring
        linarith
      linarith
    refine le_of_mul_le_mul_left ?_ hMatrixIdentity_2
    calc (K.Γ : ℝ) * ((Fintype.card w.D : ℝ) * ((K.Γ : ℝ) ^ 2 * (q3Impl + 1)))
        = (Fintype.card w.D : ℝ) * ((K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (q3Impl + 1))) := by ring
      _ ≤ (Fintype.card w.D : ℝ) * (2 * N) :=
          mul_le_mul_of_nonneg_left (by linarith) hd0Impl
      _ = (8 * (Fintype.card w.D : ℝ)) * N / 4 := by ring
      _ ≤ (sc.τ * (K.Γ : ℝ)) * N / 4 := by gcongr
      _ = (K.Γ : ℝ) * (sc.τ / 4 * N) := by ring
  · rw [hρr, hLeTransIdentity_12, div_le_iff₀ hPowIdentity_284]
    have hnum : (Fintype.card w.D : ℝ) * (w.algebraMapInProof * ((w.algebraMapInProof * (quantitativeInProof p : ℕ)) *
        (w.algebraMapInProof * Fintype.card w.D * ((K.Γ : ℝ) ^ 2 * q4Impl)))) =
        ((Fintype.card w.D : ℝ) * Fintype.card w.D * w.algebraMapInProof ^ 3 * (quantitativeInProof p : ℕ)) * ((K.Γ : ℝ) ^ 2 * q4Impl) := by
      ring
    have hcoefImpl : (Fintype.card w.D : ℝ) * Fintype.card w.D * w.algebraMapInProof ^ 3 * (quantitativeInProof p : ℕ) ≤ realInProof ^ 6 := by
      have hdd : (Fintype.card w.D : ℝ) * Fintype.card w.D ≤ realInProof * realInProof :=
        mul_le_mul hdT hdT hd0Impl (by linarith)
      have hc3 : w.algebraMapInProof ^ 3 ≤ realInProof ^ 3 := pow_le_pow_left₀ (by linarith) hcTImpl 3
      calc (Fintype.card w.D : ℝ) * Fintype.card w.D * w.algebraMapInProof ^ 3 * (quantitativeInProof p : ℕ)
          ≤ realInProof * realInProof * realInProof ^ 3 * realInProof :=
            mul_le_mul (mul_le_mul hdd hc3 (by positivity) (by positivity)) hPdimT (by positivity)
              (by positivity)
        _ = realInProof ^ 6 := by ring
    rw [hnum]
    have kInProof : (0 : ℝ) ≤ (K.Γ : ℝ) ^ 2 * q4Impl := by positivity
    refine le_of_mul_le_mul_left ?_ hMatrixIdentity_2
    calc (K.Γ : ℝ) * (((Fintype.card w.D : ℝ) * Fintype.card w.D * w.algebraMapInProof ^ 3 * (quantitativeInProof p : ℕ)) *
          ((K.Γ : ℝ) ^ 2 * q4Impl))
        ≤ (K.Γ : ℝ) * (realInProof ^ 6 * ((K.Γ : ℝ) ^ 2 * q4Impl)) := by gcongr
      _ = realInProof ^ 6 * ((K.Γ : ℝ) ^ 2 * q4Impl * (K.Γ : ℝ)) := by ring
      _ ≤ realInProof ^ 6 * ((K.Γ : ℝ) ^ 2 * (q3Impl + 1)) := by gcongr
      _ = (4 * realInProof ^ 6) * ((K.Γ : ℝ) ^ 2 * (q3Impl + 1)) / 4 := by ring
      _ ≤ (sc.τ * (K.Γ : ℝ)) * ((K.Γ : ℝ) ^ 2 * (q3Impl + 1)) / 4 := by gcongr
      _ = (K.Γ : ℝ) * (sc.τ / 4 * ((K.Γ : ℝ) ^ 2 * (q3Impl + 1))) := by ring
  · rw [numberFieldEqM]
    push_cast
    have h1 : 1 + (K.Γ : ℝ) ^ 2 ≤ (g.β * realInProof) ^ 12 := by
      calc 1 + (K.Γ : ℝ) ^ 2 ≤ (K.Γ : ℝ) ^ 3 := by
            have h2 := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ (K.Γ : ℝ)) (by positivity : (0 : ℝ) ≤ (K.Γ : ℝ) ^ 2)
            have h3 : (K.Γ : ℝ) * (K.Γ : ℝ) ^ 2 = (K.Γ : ℝ) ^ 3 := by ring
            linarith
        _ ≤ ((g.β * realInProof) ^ 4) ^ 3 := pow_le_pow_left₀ hMatrixIdentity_2.le subgroupInProof_13 3
        _ = (g.β * realInProof) ^ 12 := by ring
    calc Real.log (1 + (K.Γ : ℝ) ^ 2) ≤ Real.log ((g.β * realInProof) ^ 12) := Real.log_le_log (by positivity) h1
      _ = 12 * Real.log (g.β * realInProof) := by rw [Real.log_pow]; norm_num
      _ ≤ 12 * sc.T := by linarith
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = sc.T ^ 2 := by ring
  · have h1 : 1 + w.algebraMapInProof * (quantitativeInProof p : ℕ) ≤ (g.β * realInProof) ^ 2 := by
      have h2 : w.algebraMapInProof * (quantitativeInProof p : ℕ) ≤ realInProof * realInProof := mul_le_mul hcTImpl hPdimT (by linarith) (by linarith)
      have h3 : (2 : ℝ) * (realInProof * realInProof) ≤ (g.β * realInProof) ^ 2 := by
        have h4 : (g.β * realInProof) ^ 2 = (g.β * g.β) * (realInProof * realInProof) := by ring
        rw [h4]
        have h6Impl : (2 : ℝ) ≤ g.β * g.β := by
          have h7 := mul_le_mul hLeTransIdentity_39 hLeTransIdentity_39 (by norm_num) (by linarith)
          linarith
        exact mul_le_mul_of_nonneg_right h6Impl (by positivity)
      have h5 : (1 : ℝ) ≤ realInProof * realInProof := by
        have h7 := mul_le_mul isOpenInProof_32 isOpenInProof_32 (by norm_num) (by linarith)
        linarith
      linarith
    calc Real.log (1 + w.algebraMapInProof * (quantitativeInProof p : ℕ)) ≤ Real.log ((g.β * realInProof) ^ 2) :=
          Real.log_le_log (by have h2 : 0 ≤ w.algebraMapInProof * (quantitativeInProof p : ℕ) := mul_nonneg (by linarith) (by linarith); linarith) h1
      _ = 2 * Real.log (g.β * realInProof) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * sc.T := by linarith
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = sc.T ^ 2 := by ring

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqSumEmptyTheory
