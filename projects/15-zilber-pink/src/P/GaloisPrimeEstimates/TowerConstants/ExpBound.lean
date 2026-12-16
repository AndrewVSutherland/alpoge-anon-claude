module
public import P.GaloisPrimeEstimates.TowerConstants.TopLeMGe

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane

set_option maxHeartbeats 800000 in
theorem expBound_41 (κ : ℕ) (hκ : 10 ≤ κ) :
    ∃ c c' : ℕ, 3 * κ ≤ c ∧ ∀ (m : ℕ) (ℓ : ℝ) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (L : ℕ),
      c' ≤ m → 2 ≤ ℓ → sc.n = 2 * m → sc.Y ≤ 4 * sc.lo → ParWidthFactorialBoundTestData c' sc g →
      Real.log sc.Y ≤ ℓ → ℓ ≤ m → ℓ ^ c ≤ m → g.η ≤ ((m : ℝ) ^ c')⁻¹ →
      (m : ℝ) ^ c' ≤ Real.exp (L * g.η) →
      4 * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) ≤ g.β * Real.exp (g.K * g.η) →
      (m : ℝ) ^ c' ≤ sc.T →
      ∃ (h k : ℕ) (S G : ℝ),
        MGeLogTopLeData κ sc.ω g L m h k ⌊sc.lo⌋₊ ℓ S G (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c) ∧
        S ^ 3 ≤ (m : ℝ) ^ c' ∧ sc.τ ≤ rankLeMinpoly S ∧ sc.e ≤ ((m : ℝ) ^ 30)⁻¹ ∧
        (∀ powIdentityMembership : ℕ, sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ powIdentityMembership → Real.log powIdentityMembership ≤ m * ℓ ^ 2 →
          LogCondition κ sc.ω m ℓ S (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c) (2 * m) powIdentityMembership) ∧
        (∀ q : ℕ, sc.Y * (g.β * sc.T) ^ c' ≤ q → Real.log q ≤ m * ℓ ^ 2 →
          LogCondition κ sc.ω m ℓ S (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c) 1 q) := by
  refine ⟨40 * κ + 2, 10 ^ 7 * κ ^ 3, by omega, ?_⟩
  intro m ℓ sc g L hcmImpl hLe_53 hn hPowEqLeMulOfOneLeRight hR hLogBound_41 hMem_24 hContinuousEqContinuousConst hη expInProof_155 htop hT
  obtain ⟨⟨he, hArithmeticActionMemSubmodule⟩, hK, expInProof_150, hPowBound_72, hlo, hΛ, hfl, consValFinOne, hOneIdentity_12⟩ := hR
  set c' := 10 ^ 7 * κ ^ 3 with hc'
  set a := 40 * κ * κ + 40 * κ + 4 with ha
  have hk2Impl : 100 ≤ κ * κ := by nlinarith
  have hk3 : 1000 ≤ κ * κ * κ := by nlinarith
  have hHcIdentity_2 : c' = 10 ^ 7 * (κ * κ * κ) := by rw [hc']; ring
  have hq1Impl : (40 * κ + 1) * κ ≤ c' := by rw [hHcIdentity_2]; nlinarith
  have hq2Impl : a + (a + 40 * κ) * κ ≤ c' := by rw [hHcIdentity_2, ha]; nlinarith
  have hq3 : 2000 * κ * 1000 ≤ c' := by rw [hHcIdentity_2]; nlinarith
  have hq4 : 40 * κ * 20 ≤ c' := by rw [hHcIdentity_2]; nlinarith
  have hPowEqLeSelfPow_4 : a + 3 ≤ c' := by nlinarith
  have hPowIdentity_29 : 40 * κ * 3 ≤ c' := by nlinarith
  have hLeOrGtIdentity : 40 * κ + 2 + 3 ≤ c' := by nlinarith
  have realInProof_66 : 10 ^ 6 ≤ c' := by rw [hHcIdentity_2]; nlinarith
  have hPowEqLeSelfPow_31 : 40 * κ * κ ≤ c' := by rw [hHcIdentity_2]; nlinarith
  have hAddIdentity_38 : 40 * κ + 4 ≤ a := by rw [ha]; nlinarith
  have hMulIdentity_57 : 40 * κ * κ ≤ a := by rw [ha]; nlinarith
  have hmN : 10 ^ 6 ≤ m := le_trans realInProof_66 hcmImpl
  have hm : (10 : ℝ) ^ 6 ≤ m := by exact_mod_cast hmN
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hmc' : (m : ℝ) ≤ (m : ℝ) ^ c' := le_self_pow₀ hm1 (by omega)
  have hMulLeT : (m : ℝ) ≤ sc.T := hmc'.trans hT
  have hPowIdentity_227 : ∀ p q : ℕ, p ≤ q → (m : ℝ) ^ p ≤ sc.T ^ q := fun p q hpq =>
    (pow_le_pow_left₀ hm0.le hMulLeT p).trans (pow_le_pow_right₀ coefficientNormInProof hpq)
  have hPowEqPolynomial : ∀ p : ℕ, p ≤ c' → sc.T ^ p ≤ g.β := fun p hp => (pow_le_pow_right₀ coefficientNormInProof hp).trans hPowBound_72
  have hAddBound_15 : (1 : ℝ) ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hPowBound_72
  have filterInProof_54 : (0 : ℝ) < g.β := g.hValuePos
  set B := g.β * sc.T with hB
  have hB1 : (1 : ℝ) ≤ B := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hB0 : (0 : ℝ) < B := by linarith
  have hTB : sc.T ≤ B := le_mul_of_one_le_left hT0Impl.le hAddBound_15
  have hmBImpl : (m : ℝ) ≤ B := hMulLeT.trans hTB
  have hBLtP : ∀ p : ℕ, p ≤ c' → B ^ p ≤ B ^ c' := fun p hp => pow_le_pow_right₀ hB1 hp
  have hNeInProof : sc.ω.S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have h1 := sc.ω.expLeAdd
    rw [h0, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P₀, hP₀⟩ := hNeInProof
  have hLtOfMulLtMulLeft : sc.lo ≤ sc.Y := ((sc.existsComputableEffectiveCase P₀ hP₀).1).trans (sc.existsComputableEffectiveCase P₀ hP₀).2
  have hLoNonneg_2 : 0 < sc.lo := lt_of_lt_of_le (by positivity) hlo
  have hLogBound_43 : (c' : ℝ) * Real.log B ≤ ℓ := by
    rw [← Real.log_pow]
    calc Real.log (B ^ c') ≤ Real.log sc.Y := Real.log_le_log (by positivity) (hlo.trans hLtOfMulLtMulLeft)
      _ ≤ ℓ := hLogBound_41
  have hLogEqBy_185 : 1 ≤ Real.log B := by
    have h1 : Real.exp 1 ≤ B := by linarith [Real.exp_one_lt_d9, sc.tEqLeSelfPowLe]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log B := Real.log_le_log (Real.exp_pos 1) h1
  have hPowIdentity_190 : (10 : ℝ) ^ 6 ≤ (c' : ℝ) := by exact_mod_cast realInProof_66
  have hByIdentity_37 : 200 ≤ ℓ := by
    have := mul_le_mul_of_nonneg_left hLogEqBy_185 (by positivity : (0 : ℝ) ≤ c')
    linarith
  have hLogEqBy_5 : ∀ p : ℕ, p ≤ c' → (p : ℝ) * Real.log B ≤ ℓ := fun p hp =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by linarith)).trans hLogBound_43
  set ev := Real.exp ((L : ℝ) * g.η) with logHeightLeFinrank
  have hMvPolynomialIdentity_10 : 0 < ev := Real.exp_pos _
  have hIntegralIdentityStrictBound : (m : ℝ) ^ c' ≤ ev := expInProof_155
  set wd := g.β * ev * (m : ℝ) ^ (40 * κ + 2) with hWLeD
  have hWdPos : 0 < wd := mul_pos (mul_pos filterInProof_54 hMvPolynomialIdentity_10) (pow_pos hm0 _)
  have hExpEqBy_18 : ev ≤ Real.exp (g.K * g.η) := by
    have h1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) := by
      have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hm1)
        (one_le_pow₀ (n := 40 * κ + 2) hm1)
      linarith
    have h2 : g.β * ev ≤ g.β * Real.exp (g.K * g.η) :=
      calc g.β * ev = g.β * ev * 1 := by ring
        _ ≤ g.β * ev * (4 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 4 * ((m : ℝ) ^ 2 * wd) := by rw [hWLeD]; ring
        _ ≤ _ := htop
    exact le_of_mul_le_mul_left h2 filterInProof_54
  have hInvAnti : ev ≤ sc.T := hExpEqBy_18.trans expInProof_150
  have hPowEqMulLeMulOfNonnegLeft_8 : 4 * ((m : ℝ) ^ 2 * wd) ≤ B := htop.trans (mul_le_mul_of_nonneg_left expInProof_150 filterInProof_54.le)
  set S := (m : ℝ) ^ (40 * κ) with hS
  have hS0 : 0 < S := pow_pos hm0 _
  have hmSImpl : (m : ℝ) ≤ S := le_self_pow₀ hm1 (by omega)
  have hSB : S ≤ B ^ (40 * κ) := pow_le_pow_left₀ hm0.le hmBImpl _
  have hX : 4 * ((m : ℝ) ^ 2 * wd) * S ≤ B ^ (40 * κ + 1) :=
    calc 4 * ((m : ℝ) ^ 2 * wd) * S ≤ B * B ^ (40 * κ) :=
          mul_le_mul hPowEqMulLeMulOfNonnegLeft_8 hSB hS0.le hB0.le
      _ = B ^ (40 * κ + 1) := by ring
  have hXκ : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ B ^ c' := by
    refine (pow_le_pow_left₀ (by positivity) hX κ).trans ?_
    rw [← pow_mul]
    exact hBLtP _ hq1Impl
  have hLogBound_40 : Real.log S ≤ ℓ := by
    rw [hS, Real.log_pow]
    refine le_trans ?_ (hLogEqBy_5 (40 * κ) (by omega))
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hm0 hmBImpl) (by positivity)
  set G := B ^ (2000 * κ) with hG
  have hLogLeS_2 : Real.log G ≤ ℓ := by
    rw [hG, Real.log_pow]
    exact hLogEqBy_5 _ (by omega)
  set k := m ^ a with hk
  have hValueEqZero_15 : (k : ℝ) = (m : ℝ) ^ a := by rw [hk]; push_cast; ring
  have hA1 : m ^ 6 < 2 ^ (Nat.log 2 (m ^ 6) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hA2 : 2 ^ Nat.log 2 (m ^ 6) ≤ m ^ 6 := Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega))
  have hA3 : 2 ^ (Nat.log 2 (m ^ 6) + 1) ≤ 2 * m ^ 6 := by rw [pow_succ]; linarith
  refine ⟨Nat.log 2 (m ^ 6) + 1, k, S, G, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hkS : S ^ κ ≤ (k : ℝ) := by
      rw [hValueEqZero_15, hS, ← pow_mul]
      exact pow_le_pow_right₀ hm1 hMulIdentity_57
    have hPosOfMulPosRightIdentity : ∀ P ∈ sc.ω.S, (0 : ℝ) < (P : ℝ) := fun P hP =>
      lt_of_lt_of_le hLoNonneg_2 (sc.existsComputableEffectiveCase P hP).1
    exact
      { powBoundAlgebraMap := ⟨by linarith, by
            rw [hS, hG, ← pow_mul]
            calc (m : ℝ) ^ (40 * κ * 50) ≤ B ^ (40 * κ * 50) := pow_le_pow_left₀ hm0.le hmBImpl _
              _ = B ^ (2000 * κ) := by ring,
          hLogLeS_2.trans (hMem_24.trans hmSImpl), by
            rw [hG, ← pow_mul]
            exact (hBLtP _ hq3).trans hΛ⟩
        m_ge := hm
        hLe_8 := hByIdentity_37
        hPowLeM := by
          have h1 : 200 * ℓ ≤ ℓ ^ 2 := by
            rw [pow_two]
            exact mul_le_mul_of_nonneg_right hByIdentity_37 (by linarith)
          calc (200 * ℓ) ^ κ ≤ (ℓ ^ 2) ^ κ := pow_le_pow_left₀ (by linarith) h1 κ
            _ = ℓ ^ (2 * κ) := by rw [← pow_mul]
            _ ≤ ℓ ^ (40 * κ + 2) := pow_le_pow_right₀ (by linarith) (by omega)
            _ ≤ m := hContinuousEqContinuousConst
        hLe_18 := hκ
        hPowLeS := le_refl _
        hLogBound_9 := hLogBound_40
        hLogBound_10 := hLogLeS_2
        hLogLePow := fun P hP => (Real.log_le_log (hPosOfMulPosRightIdentity P hP) (sc.existsComputableEffectiveCase P hP).2).trans hLogBound_41
        thin := by
          intro P hP
          obtain ⟨h1, h2⟩ := consValFinOne P hP
          refine ⟨h1, h2.trans ?_⟩
          have hST : S ^ κ ≤ sc.T ^ c' := by
            rw [hS, ← pow_mul]
            exact hPowIdentity_227 _ _ hPowEqLeSelfPow_31
          have hinv : (sc.T ^ c')⁻¹ ≤ (S ^ κ)⁻¹ := inv_anti₀ (pow_pos hS0 _) hST
          exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        hPowLeY := hXκ.trans (hlo.trans hfl.le)
        hPowBound_24 := hXκ.trans hΛ
        hPowLeG_2 := (pow_le_pow_left₀ (by positivity) hPowEqMulLeMulOfNonnegLeft_8 4).trans (pow_le_pow_right₀ hB1 (by omega))
        hExpBound := by
          show (S * ev) ^ κ ≤ g.β
          have h1 : S * ev ≤ sc.T ^ (40 * κ + 1) := by
            rw [pow_succ]
            exact mul_le_mul (hPowIdentity_227 _ _ le_rfl) hInvAnti hMvPolynomialIdentity_10.le (by positivity)
          refine (pow_le_pow_left₀ (by positivity) h1 κ).trans ?_
          rw [← pow_mul]
          exact hPowEqPolynomial _ hq1Impl
        powLeCur := hkS
        hMulLeExp := by
          show 2 * ((m : ℝ) * wd) ≤ (k : ℝ) * (g.β * ev)
          rw [hValueEqZero_15]
          have h1 : 2 * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2)) ≤ (m : ℝ) ^ a :=
            calc 2 * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2))
                ≤ (m : ℝ) * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2)) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = (m : ℝ) ^ (40 * κ + 4) := by ring
              _ ≤ (m : ℝ) ^ a := pow_le_pow_right₀ hm1 hAddIdentity_38
          calc 2 * ((m : ℝ) * wd) = 2 * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2)) * (g.β * ev) := by
                rw [hWLeD]; ring
            _ ≤ (m : ℝ) ^ a * (g.β * ev) := mul_le_mul_of_nonneg_right h1 (by positivity)
        hPowLeExp := by
          show 8 * (k : ℝ) * (m : ℝ) ^ 2 ≤ ev
          rw [hValueEqZero_15]
          calc 8 * (m : ℝ) ^ a * (m : ℝ) ^ 2 ≤ (m : ℝ) * (m : ℝ) ^ a * (m : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
                  (by positivity)
            _ = (m : ℝ) ^ (a + 3) := by ring
            _ ≤ (m : ℝ) ^ c' := pow_le_pow_right₀ hm1 hPowEqLeSelfPow_4
            _ ≤ ev := hIntegralIdentityStrictBound
        hPowLeExp_2 := by
          show 6 * ((m : ℝ) ^ 2 * wd) ≤ ev * (g.β * ev)
          have h1 : 6 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) ≤ ev :=
            calc 6 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2))
                ≤ (m : ℝ) * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = (m : ℝ) ^ (40 * κ + 2 + 3) := by ring
              _ ≤ (m : ℝ) ^ c' := pow_le_pow_right₀ hm1 hLeOrGtIdentity
              _ ≤ ev := hIntegralIdentityStrictBound
          calc 6 * ((m : ℝ) ^ 2 * wd) = 6 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) * (g.β * ev) := by
                rw [hWLeD]; ring
            _ ≤ ev * (g.β * ev) := mul_le_mul_of_nonneg_right h1 (by positivity)
        hPowBound_31 := by
          show (k : ℝ) * ((k : ℝ) * S) ^ κ ≤ g.β
          rw [hValueEqZero_15, hS]
          calc (m : ℝ) ^ a * ((m : ℝ) ^ a * (m : ℝ) ^ (40 * κ)) ^ κ
              = (m : ℝ) ^ (a + (a + 40 * κ) * κ) := by ring
            _ ≤ sc.T ^ (a + (a + 40 * κ) * κ) := hPowIdentity_227 _ _ le_rfl
            _ ≤ g.β := hPowEqPolynomial _ hq2Impl
        hLe_7 := le_refl _
        top_le := htop
        hLe_3 := hη.trans (inv_anti₀ (pow_pos hm0 _) (pow_le_pow_right₀ hm1 (by omega)))
        rBound_4 := by exact_mod_cast hA1.le
        powBoundInProof_5 := by exact_mod_cast hA3
        valuePos_8 := by
          rcases Nat.eq_zero_or_pos L with h0 | h0
          · exfalso
            have h1 : ev = 1 := by rw [logHeightLeFinrank, h0]; simp
            have h2 : (m : ℝ) ≤ 1 := hmc'.trans (hIntegralIdentityStrictBound.trans h1.le)
            linarith
          · exact h0 }
  · rw [hS, ← pow_mul]
    exact pow_le_pow_right₀ hm1 hPowIdentity_29
  · show sc.τ ≤ S⁻¹ ^ 20
    have he0 := sc.valuePos
    have hEBound : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hT0Impl]
      linarith [sc.addLeLog, (div_le_one hT0Impl).mpr coefficientNormInProof, one_div sc.T]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.hPowBound_2
      _ ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) hEBound (by norm_num)
      _ ≤ sc.e := div_le_self he0.le coefficientNormInProof
      _ ≤ (sc.T ^ c')⁻¹ := he
      _ ≤ (S ^ 20)⁻¹ := by
          refine inv_anti₀ (by positivity) ?_
          rw [hS, ← pow_mul]
          exact hPowIdentity_227 _ _ hq4
      _ = S⁻¹ ^ 20 := by rw [inv_pow]
  · exact he.trans (inv_anti₀ (by positivity) (hPowIdentity_227 _ _ (by omega)))
  · intro powIdentityMembership hq hlq
    refine ⟨fun P hP => ?_, hlq⟩
    have hPY := (sc.existsComputableEffectiveCase P hP).2
    have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
    refine le_trans ?_ hq
    exact mul_le_mul (pow_le_pow_left₀ hP0 hPY _) hXκ (by positivity)
      (pow_nonneg (by linarith [hLoNonneg_2, hLtOfMulLtMulLeft]) _)
  · intro q hq hlq
    refine ⟨fun P hP => ?_, hlq⟩
    have hPY := (sc.existsComputableEffectiveCase P hP).2
    refine le_trans ?_ hq
    rw [pow_one]
    exact mul_le_mul hPY hXκ (by positivity) (by linarith [hLoNonneg_2])

end ZeroFreeHalfPlane
