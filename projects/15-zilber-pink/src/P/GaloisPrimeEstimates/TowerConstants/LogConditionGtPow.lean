module
public import P.GaloisPrimeEstimates.TowerConstants.MGePowLePowRight
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroLogCondition
public import P.GaloisPrimeEstimates.ProfileRealization.RangeLePrimes
public import P.GaloisPrimeEstimates.TowerConstants.MonotoneEqExp
public import P.GaloisPrimeEstimates.TowerConstants.LogLePrim

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.DepTauCardDepData

namespace MGeThinTheory_2

private theorem pairwiseGtDisjoint_2 {g : TendstoFinsetSumCondition} {L : ℕ} (t : TowerConstantsImpl g L) {n' : ℕ} (hn : t.n ≤ n') :
    ∃ p : ℕ → ℝ, Monotone p ∧ (∀ d, g.β ≤ p d) ∧ (∀ d, p d ≤ g.expInProof_8 L) ∧
      t.rangeCardBound L = ∑ d ∈ Finset.range n', elimEqMatrix (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
  by_cases hL : L ≤ g.K
  · obtain ⟨p, hmono, hβ, hi, -, hsum⟩ := t.monotoneEqExp hn hL
    refine ⟨p, hmono, hβ, fun d => ?_, hsum⟩
    obtain ⟨i, hiL, hpi⟩ := hi d
    rw [hpi, TendstoFinsetSumCondition.expInProof_8, TendstoFinsetSumCondition.expInProof_11]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hiL) g.hValuePos_2.le)) g.hValuePos.le
  · push_neg at hL
    have h0 : t.finiteTypeEqSpec 0 = 0 := by rw [← t.flat g.K hL]; exact t.zero g.K le_rfl
    have hzeroImpl : ∀ i, t.finiteTypeEqSpec i = 0 := fun i => Nat.le_zero.mp (h0 ▸ t.anti (Nat.zero_le i))
    let t0 : TowerConstantsImpl g 0 :=
      ⟨fun _ => 0, fun _ _ _ => le_rfl, fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => rfl⟩
    obtain ⟨p, hmono, hβ, hi, -, hsum⟩ :=
      t0.monotoneEqExp (n' := n') (Nat.zero_le _) (Nat.zero_le _)
    refine ⟨p, hmono, hβ, fun d => ?_, ?_⟩
    · obtain ⟨i, hi0Impl, hpi⟩ := hi d
      have hMvPolynomialIdentity_9 : i = 0 := by omega
      subst hMvPolynomialIdentity_9
      rw [hpi, TendstoFinsetSumCondition.expInProof_8, TendstoFinsetSumCondition.expInProof_11]
      simp only [CharP.cast_eq_zero, zero_mul, Real.exp_zero, mul_one]
      exact le_mul_of_one_le_right g.hValuePos.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg L) g.hValuePos_2.le))
    · rw [← hsum]
      funext m μ
      simp [TowerConstantsImpl.rangeCardBound, TowerConstantsImpl.cardBound_2, hzeroImpl]

end MGeThinTheory_2

theorem logConditionGtPow (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : NeZeroLogCondition L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (β : L ≃ₐ[ℚ] L) (g : TendstoFinsetSumCondition) (Lp m h k Y q : ℕ) [NeZero q] (ℓ S G wd : ℝ)
      (t : TowerConstantsImpl g Lp),
      w.AlgebraMapCondition_7 κ ω g Lp m h k Y ℓ S G wd → t.n ≤ 2 * m → LogCondition κ ω m ℓ S wd (2 * m) q →
      w.SrcCompatAevalIffTgtData ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) => t.rangeCardBound Lp) β (fun _ => q) (m * wd)
        ((m : ℝ) ^ 38)⁻¹ := by
  obtain ⟨c, hc⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.rangeLePrimes L hW
  refine ⟨c + 31, by omega, ?_⟩
  intro w ω β g Lp m h k Y q inst ℓ S G wd t hR subIff_4 hB
  obtain ⟨p, hmono, integerInProof_18, hpj, hsum⟩ := MGeThinTheory_2.pairwiseGtDisjoint_2 t subIff_4
  have hPowBound_83 : c ≤ c + 31 := by omega
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.1.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hmN : 1 ≤ m := by exact_mod_cast hm1
  have hS1 : (1 : ℝ) ≤ S := le_trans (by norm_num) hR.1.powBoundAlgebraMap.1
  have hmSImpl : (m : ℝ) ^ (40 * (c + 31)) ≤ S := hR.1.hPowLeS
  have hValueNonneg_25 : (0 : ℝ) ≤ ℓ := le_trans (by norm_num) hR.1.hLe_8
  have hMem_24 : ℓ ≤ m := by
    have hPowEqLeTrans_8 : (1 : ℝ) ≤ 200 * ℓ := by linarith [hR.1.hLe_8]
    calc ℓ ≤ 200 * ℓ := by linarith
      _ ≤ (200 * ℓ) ^ (c + 31) := le_self_pow₀ hPowEqLeTrans_8 (by omega)
      _ ≤ m := hR.1.hPowLeM
  have hpr : 1 ≤ g.expInProof_11 Lp := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg Lp) g.hValuePos_2.le)
  have hX1 : 1 ≤ S * g.expInProof_11 Lp := one_le_mul_of_one_le_of_one_le hS1 hpr
  have hTautoIdentity : S ^ (c + 31) ≤ g.β :=
    le_trans (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hpr) _) hR.1.hExpBound
  have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ hS1) hTautoIdentity
  have hMulDivCancelIdentity : g.β ≤ g.expInProof_8 Lp := le_mul_of_one_le_right (by linarith) hpr
  have hExpIdentity_27 : ∀ e ≤ 40 * (c + 31) + 2, g.expInProof_8 Lp * (m : ℝ) ^ e ≤ wd := fun e he =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 he) (by linarith)) hR.1.hLe_7
  have hExpEqZeroLe : g.expInProof_8 Lp ≤ wd := by simpa using hExpIdentity_27 0 (Nat.zero_le _)
  have hOneLeWd : 1 ≤ wd := by linarith
  have hm2Impl : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have hPowIdentity_119 : wd ≤ 4 * ((m : ℝ) ^ 2 * wd) := by nlinarith
  have hA1 : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by nlinarith
  have hCoeffMemComap : ∀ d, p d * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := fun d =>
    mul_le_mul_of_nonneg_right ((hpj d).trans (hExpEqZeroLe.trans hPowIdentity_119)) (by linarith)
  have hp0 : ∀ d, 0 ≤ p d := fun d => by linarith [integerInProof_18 d]
  have hLeMaxLeftIdentity : ∀ d, (p d * S) ^ c ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) := fun d =>
    (pow_le_pow_left₀ (mul_nonneg (hp0 d) (by linarith)) (hCoeffMemComap d) c).trans (pow_le_pow_right₀ hA1 hPowBound_83)
  obtain ⟨P0, hP0⟩ : ω.S.Nonempty := by
    by_contra hNeInProof
    rw [Finset.not_nonempty_iff_eq_empty] at hNeInProof
    have h1 := ω.expLeAdd
    rw [hNeInProof, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have hPosIdentity_5 : (0 : ℝ) < (P0 : ℕ) := by exact_mod_cast P0.2.pos
  have hYBound : (Y : ℝ) ≤ (P0 : ℕ) := by exact_mod_cast (hR.1.thin P0 hP0).1.le
  have hHahnSeriesIdentity : (1 : ℝ) ≤ Y := le_trans (one_le_pow₀ hA1) hR.1.hPowLeY
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hMBound : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 40 := pow_le_pow_right₀ hm1 (by norm_num)
  have logInProof_150 : Real.log q ≤ (m : ℝ) ^ 3 := by
    have hLe_53 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ hValueNonneg_25 hMem_24 2
    calc Real.log q ≤ m * ℓ ^ 2 := hB.2
      _ ≤ m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hLe_53 (by linarith)
      _ = (m : ℝ) ^ 3 := by ring
  have hPowEqLeTrans_21 : (m : ℝ) ^ 3 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) hmSImpl
  have hPowEqBy_6 : 4 * S ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) := by
    have hValueNonneg_28 : (0 : ℝ) ≤ S ^ 20 := by positivity
    have h4 : 4 * S ^ 20 ≤ (4 * S) ^ 20 := by rw [mul_pow]; nlinarith
    have hmw : 1 ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le hm2Impl hOneLeWd
    have hPowIdentity_84 : 4 * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
      calc 4 * S = 4 * 1 * S := by ring
        _ ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmw (by norm_num)) (by linarith)
    exact h4.trans ((pow_le_pow_left₀ (by linarith) hPowIdentity_84 20).trans (pow_le_pow_right₀ hA1 (by omega)))
  have hSumLeN : ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c ≤
      g.expInProof_8 Lp * (m : ℝ) ^ (40 * c + 2) := by
    have hMulLtN : (2 : ℝ) * m ≤ (m : ℝ) ^ 2 := by nlinarith
    calc ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c
        ≤ ∑ _d ∈ Finset.range (2 * m), g.expInProof_8 Lp * (m : ℝ) ^ (40 * c) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (hpj _) (by positivity)
      _ = g.expInProof_8 Lp * ((2 * (m : ℝ)) * (m : ℝ) ^ (40 * c)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ g.expInProof_8 Lp * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * c)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMulLtN (by positivity)) (by linarith)
      _ = g.expInProof_8 Lp * (m : ℝ) ^ (40 * c + 2) := by ring
  rw [hsum]
  refine ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.SrcCompatAevalIffTgtData.localResolutionDataMatrix (hc w ω β S G ((m : ℝ) ^ 40) Y (2 * m) q p hR.powBoundAlgebraMap ?_ ?_ ?_ ?_ ?_ (by omega) ?_
    ?_ (fun d _ => hmono (Nat.le_succ d)) ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_
  ·
    exact hR.2.2.trans (hMem_24.trans (le_self_pow₀ hm1 (by norm_num)))
  ·
    exact le_trans (by norm_num) (le_trans hm (le_self_pow₀ hm1 (by norm_num)))
  ·
    rw [← pow_mul]
    exact le_trans (pow_le_pow_right₀ hm1 (by omega)) hmSImpl
  ·
    exact PairMemDomUpperData.SubalgebraIdealCondition.mono (w := w) (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 hPowBound_83)) hR.2.1
  ·
    have hExpEqLogLeIffLeExp : Real.log (2 * Y) ≤ 2 * m := by
      have hl : Real.log (2 * Y) ≤ Real.log (2 * (P0 : ℕ)) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) hPosIdentity_5.ne'] at hl
      have := Real.log_two_lt_d9
      linarith [hR.1.hLogLePow P0 hP0]
    push_cast
    calc 2 * (m : ℝ) * Real.log (2 * Y) ≤ 2 * m * (2 * m) :=
          mul_le_mul_of_nonneg_left hExpEqLogLeIffLeExp (by linarith)
      _ ≤ (m : ℝ) ^ 3 := by nlinarith
      _ ≤ (m : ℝ) ^ 40 := hMBound
  ·
    push_cast
    have : (m : ℝ) ^ 2 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) hmSImpl
    nlinarith
  ·
    exact hAddBound_15.trans (integerInProof_18 0)
  ·
    intro d _
    have hpd : 0 < p d := by linarith [integerInProof_18 d]
    have logHeightLeNum : S * p (d + 1) / p d ≤ S * g.expInProof_11 Lp := by
      rw [div_le_iff₀ hpd]
      have h1 : p (d + 1) ≤ g.expInProof_11 Lp * p d :=
        calc p (d + 1) ≤ g.expInProof_8 Lp := hpj _
          _ = g.β * g.expInProof_11 Lp := rfl
          _ ≤ p d * g.expInProof_11 Lp := mul_le_mul_of_nonneg_right (integerInProof_18 d) (by linarith)
          _ = g.expInProof_11 Lp * p d := mul_comm _ _
      calc S * p (d + 1) ≤ S * (g.expInProof_11 Lp * p d) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = S * g.expInProof_11 Lp * p d := by ring
    calc (S * p (d + 1) / p d) ^ c ≤ (S * g.expInProof_11 Lp) ^ c :=
          pow_le_pow_left₀ (div_nonneg (mul_nonneg (by linarith) (hp0 _)) hpd.le) logHeightLeNum c
      _ ≤ (S * g.expInProof_11 Lp) ^ (c + 31) := pow_le_pow_right₀ hX1 hPowBound_83
      _ ≤ g.β := hR.1.hExpBound
      _ ≤ p d := integerInProof_18 d
  ·
    exact (hLeMaxLeftIdentity _).trans hR.1.hPowLeY
  ·
    exact (hLeMaxLeftIdentity _).trans hR.1.hPowBound_24
  ·
    calc (Y : ℝ) ^ (2 * m) * (p (2 * m) * S) ^ c
        ≤ ((P0 : ℕ) : ℝ) ^ (2 * m) * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) hYBound _) (hLeMaxLeftIdentity _)
            (pow_nonneg (mul_nonneg (hp0 _) (by linarith)) _) (by positivity)
      _ ≤ q := hB.1 P0 hP0
  ·
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log hq0Impl).symm
      _ ≤ Real.exp ((m : ℝ) ^ 40) := Real.exp_le_exp.mpr (logInProof_150.trans hMBound)
  ·
    intro _
    refine ⟨?_, fun P hP => ?_⟩
    · have hd : (Fintype.card w.D : ℝ) ≤ m := w.cardLeAlgebraMap.trans (hR.2.2.trans hMem_24)
      have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
      have hLqNonneg : 0 ≤ Real.log q := Real.log_nonneg hq1Impl
      calc (Fintype.card w.D : ℝ) * Real.log q ≤ m * (m : ℝ) ^ 3 :=
            mul_le_mul hd logInProof_150 hLqNonneg (by positivity)
        _ = (m : ℝ) ^ 4 := by ring
        _ ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) hmSImpl
    calc 4 * ((P : ℕ) : ℝ) ^ (2 * m) * S ^ 20 = ((P : ℕ) : ℝ) ^ (2 * m) * (4 * S ^ 20) := by ring
      _ ≤ ((P : ℕ) : ℝ) ^ (2 * m) * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) :=
          mul_le_mul_of_nonneg_left hPowEqBy_6 (by positivity)
      _ ≤ q := hB.1 P hP
  ·
    calc ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c
        ≤ g.expInProof_8 Lp * (m : ℝ) ^ (40 * c + 2) := hSumLeN
      _ ≤ wd := hExpIdentity_27 _ (by omega)
      _ ≤ 4 * ((m : ℝ) ^ 2 * wd) := hPowIdentity_119
      _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      _ ≤ G := hR.1.hPowLeG_2
  ·
    have hPowLeA : S ^ 30 ≤ g.expInProof_8 Lp :=
      ((pow_le_pow_right₀ hS1 (by omega)).trans hTautoIdentity).trans hMulDivCancelIdentity
    have hj1 : g.expInProof_8 Lp ≤ g.expInProof_8 Lp * (m : ℝ) ^ (40 * c + 2) :=
      le_mul_of_one_le_right (by linarith) (one_le_pow₀ hm1)
    calc ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c + S ^ 30
        ≤ 2 * (g.expInProof_8 Lp * (m : ℝ) ^ (40 * c + 2)) := by linarith
      _ ≤ m * (g.expInProof_8 Lp * (m : ℝ) ^ (40 * c + 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = g.expInProof_8 Lp * (m : ℝ) ^ (40 * c + 3) := by ring
      _ ≤ wd := hExpIdentity_27 _ (by omega)
      _ ≤ m * wd := le_mul_of_one_le_left (by linarith) hm1
  ·
    push_cast
    have hPowIdentity_126 : (0 : ℝ) < (m : ℝ) ^ 38 := by positivity
    have h1 : 2 * (m : ℝ) / (m : ℝ) ^ 40 ≤ ((m : ℝ) ^ 38)⁻¹ / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num),
        show (m : ℝ) ^ 40 = (m : ℝ) ^ 38 * (m : ℝ) ^ 2 by ring, ← mul_assoc, inv_mul_cancel₀ hPowIdentity_126.ne',
        one_mul]
      nlinarith
    have h2 : 1 / S ≤ ((m : ℝ) ^ 38)⁻¹ / 2 := by
      have pointsInProof_15 : (m : ℝ) ^ 39 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) hmSImpl
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      calc (1 : ℝ) * 2 ≤ m := by linarith
        _ = ((m : ℝ) ^ 38)⁻¹ * ((m : ℝ) ^ 38 * m) := by
          rw [← mul_assoc, inv_mul_cancel₀ hPowIdentity_126.ne', one_mul]
        _ = ((m : ℝ) ^ 38)⁻¹ * (m : ℝ) ^ 39 := by ring
        _ ≤ ((m : ℝ) ^ 38)⁻¹ * S := mul_le_mul_of_nonneg_left pointsInProof_15 (by positivity)
    linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
