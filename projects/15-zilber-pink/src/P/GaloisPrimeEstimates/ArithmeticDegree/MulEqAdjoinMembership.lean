module
public import P.GaloisPrimeEstimates.ArithmeticDegree.PrimesAdjoinMembershipNEqDepthLeData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FinrankEqCardBasisSumSubtypeEqSumTheory
open ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem oneLeLog_16 {w : PairMemDomUpperData L} {c c' subalgebraMatrixOfReal cH m : ℕ} {q₀ : Nat.Primes} (P : PrimesAdjoinMembershipNEqDepthLeData w c c' subalgebraMatrixOfReal cH m q₀)
    (hc : 1 ≤ c) :
    1 ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ∧ 4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ P.sc.T ∧
      ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ P.sc.T ∧ Real.log (((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2) ≤ P.ℓ ∧
      ((q₀ : ℕ) : ℝ) ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ∧ Real.exp (P.Lp * P.g.η) ≤ ((q₀ : ℕ) : ℝ) ∧
      (P.Lp : ℝ) * P.g.η ≤ P.ℓ ∧
      Real.exp (P.g.K * P.g.η) ≤ Real.exp (P.Lp * P.g.η) * Real.exp (P.Lp * P.g.η) ∧
      Real.exp (P.g.K * P.g.η) ≤ P.sc.T ∧ 4 * Real.log (m : ℝ) ≤ P.ℓ ∧ (m : ℝ) ≤ P.sc.T ∧
      (∀ n ≤ 2 * m, P.adjoinMembership n ≤ P.powIdentityMembership) ∧ 1 ≤ P.powIdentityMembership ∧
      (Fintype.card w.D : ℝ) * Real.log (P.powIdentityMembership : ℝ) ≤ P.sc.T ∧ 0 < P.N₀ ∧ P.N₀ ≤ P.powIdentityMembership ∧
      Real.log (P.N₀ : ℝ) ≤ m * P.ℓ ^ 2 ∧ P.g.η * m ≤ 1 ∧ (P.g.K : ℝ) * P.g.η ≤ 2 * P.ℓ ∧
      (Fintype.card w.D : ℝ) * (m * P.ℓ ^ 2) ≤ m * P.ℓ ^ 3 ∧ Real.log ((q₀ : ℕ) : ℝ) ≤ 2 * P.ℓ ∧
      0 ≤ w.algebraMapInProof ∧ 16 * (4 * (c : ℝ)) * (4 + 2 * Real.log m) / m ≤ 200 * c * P.ℓ / m := by
  have hm2Impl : (2 : ℝ) ≤ m := P.hLe_19.trans P.hMBound_2
  have hm0 : (0 : ℝ) < m := by linarith only [hm2Impl]
  have hη := P.g.hValuePos_2
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hq1Impl : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have hValueNonneg_25 : (0 : ℝ) ≤ P.ℓ := by linarith [P.hLe_19]
  have hDPos : 0 < Fintype.card w.D := by
    rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
  set ℓ := P.ℓ with hℓ
  set T := P.sc.T with hT
  set vr := Real.exp (P.Lp * P.g.η) with hVrEqExp
  set Z := ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 with hZImpl
  have hT0Impl : 100 ≤ T := P.sc.tEqLeSelfPowLe
  have hqm : (q₀ : ℝ) ≤ (q₀ : ℝ) * (m : ℝ) ^ 2 := le_mul_of_one_le_right (by linarith) (by nlinarith only [hm2Impl])
  have hAlgebraMapIdentity_19 : (q₀ : ℝ) ≤ Z := hqm.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hZ1 : 1 ≤ Z := hq1Impl.trans hAlgebraMapIdentity_19
  have hCardIdentity_40 : (4 * Z) ^ Fintype.card w.D ≤ T := P.hCardBound_9
  have hMulEqLeSelfPow_3 : 4 * Z ≤ T := (le_self_pow₀ (by linarith) hDPos.ne').trans hCardIdentity_40
  have hZT : Z ≤ T := by linarith only [hMulEqLeSelfPow_3, hZ1]
  have hLogBound_37 : Real.log T ≤ ℓ := P.logBound_34
  have hCardEqBy_3 : Real.log Z ≤ ℓ := (Real.log_le_log (by linarith) hZT).trans hLogBound_37
  have hByIdentity_171 : vr ≤ (q₀ : ℝ) := by
    have h := P.hExpLeMul
    have : (q₀ : ℝ) * (1 - 1 / T) ≤ q₀ := by
      have : 0 ≤ 1 / T := by positivity
      nlinarith only [this, hq1Impl]
    linarith only [h, this]
  have expInProof_155 : (P.Lp : ℝ) * P.g.η ≤ ℓ := by
    rw [← Real.log_exp ((P.Lp : ℝ) * P.g.η)]
    exact (Real.log_le_log (by positivity) (hByIdentity_171.trans (hAlgebraMapIdentity_19.trans hZT))).trans hLogBound_37
  have hExpEqBy_15 : Real.exp (P.g.K * P.g.η) ≤ vr * vr := by
    rw [hVrEqExp, ← Real.exp_add]; apply Real.exp_le_exp.2
    have : (P.g.K : ℝ) ≤ 2 * P.Lp := by exact_mod_cast P.monotoneLe_2
    have := mul_le_mul_of_nonneg_right this hη.le
    linarith only [this]
  have hPowEqLeTrans_56 : (q₀ : ℝ) * q₀ ≤ Z := by
    have : (q₀ : ℝ) * q₀ ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) * ((q₀ : ℝ) * (m : ℝ) ^ 2) :=
      mul_le_mul hqm hqm (by linarith) (by linarith)
    rw [hZImpl, sq]; exact this
  have hOneLeMul_2 : Real.exp (P.g.K * P.g.η) ≤ T := by
    have : vr * vr ≤ (q₀ : ℝ) * q₀ := mul_le_mul hByIdentity_171 hByIdentity_171 (by positivity) (by linarith)
    linarith only [hExpEqBy_15, this, hPowEqLeTrans_56, hZT]
  have hPowEqBy_93 : (m : ℝ) ^ 4 ≤ Z := by
    have e : (m : ℝ) ^ 2 ≤ (q₀ : ℝ) * (m : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) hq1Impl
    have : (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 := by ring
    rw [this, hZImpl]; exact pow_le_pow_left₀ (by positivity) e 2
  have hltInProof_2 : 4 * Real.log (m : ℝ) ≤ ℓ := by
    have := (Real.log_le_log (by positivity) hPowEqBy_93).trans hCardEqBy_3
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hMulLeT : (m : ℝ) ≤ T := by
    have : (m : ℝ) ≤ (m : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    linarith only [this, hPowEqBy_93, hZT]
  have hqAB : ∀ n ≤ 2 * m, P.adjoinMembership n ≤ P.powIdentityMembership := by
    intro n hn
    rw [P.hAdjoinMembershipIdentity, P.hAdjoinMembershipEqProd, P.hAdjoinMembershipEqProd]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (P.eqvInProof_4 n hn)))
  have hOneLeIffNeZeroIdentity_3 : 1 ≤ P.powIdentityMembership := by rw [P.hAdjoinMembershipIdentity]; exact P.hAdjoinMembershipPos _
  have hCardIdentity_39 : (Fintype.card w.D : ℝ) * Real.log (P.powIdentityMembership : ℝ) ≤ T :=
    (mul_le_mul_of_nonneg_left P.hLogLePow_4 (by positivity)).trans P.hCardBound_8
  have hPowEqPowPos_11 : 0 < P.N₀ := by rw [P.hProdIdentity]; exact Finset.prod_pos fun Q _ => Q.2.pos
  have hN1 : (1 : ℝ) ≤ P.N₀ := by exact_mod_cast hPowEqPowPos_11
  have hNonnegativeEqBy_3 : P.N₀ ≤ P.powIdentityMembership := by
    have h := P.hAdjoinMembershipPos (2 * m)
    rw [P.hAdjoinMembershipIdentity, P.hAdjoinMembershipEqProd]; rw [P.hAdjoinMembershipEqProd] at h
    exact Nat.le_of_dvd h ⟨w.m0 * 2 ^ P.e (2 * m) * P.v₁, by ring⟩
  have hGLeLamIdentity : Real.log (P.N₀ : ℝ) ≤ m * ℓ ^ 2 :=
    (Real.log_le_log (by linarith only [hN1]) (by exact_mod_cast hNonnegativeEqBy_3)).trans P.hLogLePow_4
  have hMulLeOne_4 : P.g.η * m ≤ 1 := by
    have := mul_le_mul_of_nonneg_right P.realInProof_17 hm0.le
    rwa [inv_mul_cancel₀ hm0.ne'] at this
  have expInProof_150 : (P.g.K : ℝ) * P.g.η ≤ 2 * ℓ := by
    have h : (P.g.K : ℝ) ≤ 2 * P.Lp := by exact_mod_cast P.monotoneLe_2
    have := mul_le_mul_of_nonneg_right h hη.le
    linarith only [this, expInProof_155]
  have hzmImpl : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ m * ℓ ^ 3 := by
    have hdl : (Fintype.card w.D : ℝ) ≤ ℓ := w.algebraMapInProof_5.finrankPos.trans P.algebraMapLeS
    calc (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ ℓ * (m * ℓ ^ 2) :=
          mul_le_mul_of_nonneg_right hdl (by positivity)
      _ = m * ℓ ^ 3 := by ring
  have hlq : Real.log ((q₀ : ℕ) : ℝ) ≤ 2 * ℓ := by
    have := (Real.log_le_log (by linarith only [hq1Impl]) P.hSubalgebraBound).trans hLogBound_37
    linarith only [this, hValueNonneg_25]
  have hAlgebraMapNonneg : 0 ≤ w.algebraMapInProof := by have := w.algebraMapInProof_5.hundred; linarith only [this]
  have hY : 16 * (4 * (c : ℝ)) * (4 + 2 * Real.log m) / m ≤ 200 * c * ℓ / m := by
    apply div_le_div_of_nonneg_right _ hm0.le
    have h : 4 + 2 * Real.log m ≤ 3 * ℓ := by linarith only [hltInProof_2, P.hLe_19]
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 64 * c)
    nlinarith only [this, hc1, hValueNonneg_25]
  exact ⟨hZ1, hMulEqLeSelfPow_3, hZT, hCardEqBy_3, hAlgebraMapIdentity_19, hByIdentity_171, expInProof_155, hExpEqBy_15, hOneLeMul_2, hltInProof_2, hMulLeT, hqAB, hOneLeIffNeZeroIdentity_3, hCardIdentity_39, hPowEqPowPos_11, hNonnegativeEqBy_3, hGLeLamIdentity,
    hMulLeOne_4, expInProof_150, hzmImpl, hlq, hAlgebraMapNonneg, hY⟩

theorem mulEqAdjoinMembership {w : PairMemDomUpperData L} {c c' subalgebraMatrixOfReal cH m : ℕ} {q₀ : Nat.Primes} (P : PrimesAdjoinMembershipNEqDepthLeData w c c' subalgebraMatrixOfReal cH m q₀)
    (hc : 1 ≤ c) :
    (∀ n ≤ 2 * m, P.powIdentityMembership = P.adjoinMembership n * 2 ^ (P.e (2 * m) - P.e n)) ∧
      (∀ n ≤ 2 * m, Real.log (P.adjoinMembership n : ℝ) ≤ Real.log (P.N₀ : ℝ) +
        ((n : ℝ) + 1) * Real.log ((q₀ : ℕ) : ℝ) / (Fintype.card w.D : ℝ) + (2 * (subalgebraMatrixOfReal : ℝ) + 3) * P.ℓ) ∧
      (∀ n ≤ 2 * m, 0 ≤ Real.log (P.adjoinMembership n : ℝ) ∧ Real.log (P.adjoinMembership n : ℝ) ≤ Real.log (P.powIdentityMembership : ℝ)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hqAB, -, -, hPowEqPowPos_11, -⟩ := oneLeLog_16 P hc
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ⟨Real.log_nonneg (by exact_mod_cast P.hAdjoinMembershipPos n),
    Real.log_le_log (by exact_mod_cast P.hAdjoinMembershipPos n) (by exact_mod_cast hqAB n hn)⟩⟩
  · rw [P.hAdjoinMembershipIdentity, P.hAdjoinMembershipEqProd, P.hAdjoinMembershipEqProd]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (P.eqvInProof_4 _ hn)
    rw [ht, Nat.add_sub_cancel_left, pow_add]; ring
  · have hN1 : (1 : ℝ) ≤ P.N₀ := by exact_mod_cast hPowEqPowPos_11
    have h := P.hAdjoinMembershipPos n
    rw [P.hAdjoinMembershipEqProd] at h
    have hCastNeZeroDistinct : 0 < w.m0 := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    have hSymIdentity_2 : 0 < P.v₁ := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    have hMaxEqDivLtOne : 0 < (w.m0 : ℝ) * 2 ^ P.e n * P.v₁ :=
      mul_pos (mul_pos (by exact_mod_cast hCastNeZeroDistinct) (by positivity)) (by exact_mod_cast hSymIdentity_2)
    rw [P.hAdjoinMembershipEqProd]; push_cast
    rw [show (w.m0 : ℝ) * P.N₀ * 2 ^ P.e n * P.v₁ = P.N₀ * (w.m0 * 2 ^ P.e n * P.v₁) by ring,
      Real.log_mul (ne_of_gt (by linarith only [hN1])) hMaxEqDivLtOne.ne']
    have := P.hLe_41 _ hn
    linarith only [this]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FinrankEqCardBasisSumSubtypeEqSumTheory
