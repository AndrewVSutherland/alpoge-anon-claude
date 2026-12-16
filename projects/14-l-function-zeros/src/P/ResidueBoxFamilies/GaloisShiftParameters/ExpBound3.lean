module

public import P.ResidueBoxFamilies.GaloisShiftParameters.ExpBound2
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.GaloisShiftParameters.QuantitativeLogCondition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.LogbRpowAddTheory

open ZeroFreeHalfPlane

theorem expBound_90 : ∃ subringInProof_20 : ℕ, ∀ countableAlgebraicNumbers c : ℕ, (countableAlgebraicNumbers + 1) * subringInProof_20 ≤ c → 20 * (countableAlgebraicNumbers + 2) ≤ c →
    ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) {B x : ℝ} {sc sc' : UltrafilterTendstoAtTopRepData} {h : ℝ}, IndepCondition c B x sc h →
    sc'.ω = sc.ω → sc'.n = sc.n → sc'.T = sc.T → sc'.e = (sc.T ^ (countableAlgebraicNumbers + 1))⁻¹ → sc'.τ = sc.τ →
    sc'.G = sc.G → sc'.lo = sc.lo → sc'.Y = sc.Y →
    ∀ {β₀ η : ℝ} {n N M : ℕ} (f : Fin N → ℤ → ℕ), 0 < β₀ → β₀ ≤ 1 / 100 → 0 < η → η ≤ 1 / 50 →
    ((artinLSeries_8 β₀ η : ℤ) : ℝ) ≤ sc.T → (∀ t, ArtinLSeriesCondition_3 β₀ η n (f t)) → n ≤ sc.n →
    ∀ (q : ℕ) [NeZero q], sc.Y ^ sc.n * (h * sc.T ^ (countableAlgebraicNumbers + 1)) ^ subringInProof_20 ≤ q → (q : ℝ) ≤ Real.exp sc.T →
    Nonempty (∀ α : Fin N × Fin n × Fin M,
      w.AtTopMeasureCondition sc' q (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 fun k => f α.1 k - α.2.1) h η)) := by
  obtain ⟨subringInProof_20, hJImpl⟩ := ArtinLSeries.expBound_115
  refine ⟨subringInProof_20, ?_⟩
  intro countableAlgebraicNumbers c hc1 _ w B x sc sc' h hs hω hn hT he hτ hG hlo hY β₀ η n N M f filterInProof_54 _ hValueNonneg_21 hOneBound_22 hK hW hnn
    q _ hq1Impl hq2Impl
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have isPreconnectedInProof_12 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ coefficientNormInProof
  have hh1Impl : (1 : ℝ) ≤ h := isPreconnectedInProof_12.trans hs.hPowLeH
  have hcJ : subringInProof_20 ≤ c := le_trans (Nat.le_mul_of_pos_left subringInProof_20 (Nat.succ_pos countableAlgebraicNumbers)) hc1
  have hTT' : sc.T ≤ sc.T ^ (countableAlgebraicNumbers + 1) := le_self_pow₀ coefficientNormInProof (Nat.succ_ne_zero countableAlgebraicNumbers)
  have hSubringEqBy_26 : (sc.T ^ (countableAlgebraicNumbers + 1)) ^ subringInProof_20 ≤ sc.T ^ c := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ coefficientNormInProof hc1
  have hSubringEqPowPos_2 : 0 < (sc.T ^ (countableAlgebraicNumbers + 1)) ^ subringInProof_20 := pow_pos (pow_pos hT0Impl _) _
  have logInProof_149 : (h * sc.T ^ (countableAlgebraicNumbers + 1)) ^ subringInProof_20 ≤ (h * sc.T) ^ c := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ hh1Impl hcJ) hSubringEqBy_26 hSubringEqPowPos_2.le (pow_nonneg (by linarith) _)
  have hinv : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ (countableAlgebraicNumbers + 1)) ^ subringInProof_20)⁻¹ := inv_anti₀ hSubringEqPowPos_2 hSubringEqBy_26
  have hNormEqNormPosIff_5 : 0 ≤ artinLSeries_8 β₀ η := by
    unfold artinLSeries_8
    exact Int.ceil_nonneg (div_pos filterInProof_54 hValueNonneg_21).le
  have hKeq : (((artinLSeries_8 β₀ η).toNat : ℕ) : ℝ) = ((artinLSeries_8 β₀ η : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hNormEqNormPosIff_5]
  have expInProof_150 : (((artinLSeries_8 β₀ η).toNat : ℕ) : ℝ) * η ≤ 1 := by
    rw [hKeq]
    have h1 : ((artinLSeries_8 β₀ η : ℤ) : ℝ) < β₀ / η + 1 := by
      unfold artinLSeries_8
      exact Int.ceil_lt_add_one _
    have h2 : (β₀ / η + 1) * η = β₀ + η := by
      rw [add_mul, div_mul_cancel₀ _ hValueNonneg_21.ne', one_mul]
    have h3 := mul_lt_mul_of_pos_right h1 hValueNonneg_21
    linarith
  let g : TendstoFinsetSumCondition := ⟨h, η, (artinLSeries_8 β₀ η).toNat, by linarith, hValueNonneg_21, hOneBound_22⟩
  have hStepIdentity_2 : SubringOrderExponentTestData subringInProof_20 sc' g (sc.T ^ (countableAlgebraicNumbers + 1)) := by
    unfold SubringOrderExponentTestData
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (((artinLSeries_8 β₀ η).toNat : ℕ) : ℝ) ≤ _
      rw [hKeq]
      exact hK.trans hTT'
    · show Real.exp ((((artinLSeries_8 β₀ η).toNat : ℕ) : ℝ) * η) ≤ _
      calc Real.exp _ ≤ Real.exp 1 := Real.exp_le_exp.2 expInProof_150
        _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
        _ ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
        _ ≤ _ := hTT'
    · exact hSubringEqBy_26.trans hs.hPowLeH
    · rw [hlo]
      exact logInProof_149.trans hs.mulBoundInProof_2
    · rw [hω]
      exact logInProof_149.trans hs.hPowBound
    · rw [hlo]
      exact hs.realInProof_7
    · rw [hω, hlo]
      intro P hP
      obtain ⟨h1, h2⟩ := hs.thin P hP
      refine ⟨h1, h2.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    · rw [hY, hlo]
      exact hs.powBoundInProof_17
  have hτ' : sc'.τ ≤ ((sc.T ^ (countableAlgebraicNumbers + 1)) ^ subringInProof_20)⁻¹ := by
    rw [hτ]
    have he0 := sc.valuePos
    have hd0Impl : 0 ≤ sc.e / sc.T := div_nonneg he0.le hT0Impl.le
    have hd1Impl : sc.e / sc.T ≤ sc.e := div_le_self he0.le coefficientNormInProof
    have hi1 : (sc.T ^ c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ isPreconnectedInProof_12
    have he1 := hs.addLeLog
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.hPowBound_2
      _ ≤ sc.e / sc.T := pow_le_of_le_one hd0Impl (by linarith) (by norm_num)
      _ ≤ _ := by linarith
  have epInProof_3 : ∀ α : Fin N × Fin n × Fin M,
      (MatrixInProof.matrixInProof_42 fun k => f α.1 k - α.2.1).SubringLamCondition sc'.n 0 (artinLSeries_8 β₀ η) := by
    intro α
    obtain ⟨hle, hsupp⟩ := hW α.1
    refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
    · simp only [MatrixInProof.matrixInProof_42]
      split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
    · simp only [MatrixInProof.matrixInProof_42]
      split_ifs <;> first | exact le_rfl | exact zero_le_one
    · simp only [MatrixInProof.matrixInProof_42]
      have := hle k
      rw [hn] at hj
      exact if_neg (by omega)
    · have hj : j < f α.1 k - α.2.1 := by
        by_contra hc
        exact hNeInProof (by simp only [MatrixInProof.matrixInProof_42]; exact if_neg hc)
      have hf : f α.1 k ≠ 0 := by omega
      obtain ⟨h0, h1⟩ := hsupp k hf
      refine ⟨h0, ?_⟩
      have h2 : ((k : ℝ) + 1) ≤ β₀ / η := (le_div_iff₀ hValueNonneg_21).2 h1
      have h3 : (((k + 1 : ℤ)) : ℝ) ≤ ((artinLSeries_8 β₀ η : ℤ) : ℝ) := by
        push_cast
        unfold artinLSeries_8
        exact h2.trans (Int.le_ceil _)
      have h4 : k + 1 ≤ artinLSeries_8 β₀ η := by exact_mod_cast h3
      omega
  have hk : artinLSeries_8 β₀ η ≤ (g.K : ℤ) := Int.self_le_toNat _
  have hResDistinct : sc'.Y ^ sc'.n * (g.β * sc.T ^ (countableAlgebraicNumbers + 1)) ^ subringInProof_20 ≤ q := by
    rw [hY, hn]
    exact hq1Impl
  have hExpEqBy_2 : (q : ℝ) ≤ Real.exp sc'.T := by
    rw [hT]
    exact hq2Impl
  exact hJImpl w sc' g (sc.T ^ (countableAlgebraicNumbers + 1)) (by rw [hT]; exact hTT') (by rw [he]) hStepIdentity_2
    (by rw [hG]; exact logInProof_149.trans hs.hPowBound_5) hτ' (by rw [hτ]; exact hs.hLe_13)
    (fun α : Fin N × Fin n × Fin M => MatrixInProof.matrixInProof_42 fun k => f α.1 k - α.2.1) (artinLSeries_8 β₀ η) epInProof_3 hk
    q hResDistinct hExpEqBy_2

end ArtinLSeries.GaloisConjugateShifts.LogbRpowAddTheory
