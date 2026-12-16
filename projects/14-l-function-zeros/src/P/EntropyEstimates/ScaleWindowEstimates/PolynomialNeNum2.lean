module
public import P.EntropyEstimates.ScaleWindowEstimates.RpowOneZMod
public import P.GaloisPrimeEstimates.ScaleParameters.CardBound
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.InvAntiPowLeOfLeOneTheory.THxposTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

private def maxBoundValuePos_3 (sc : UltrafilterTendstoAtTopRepData) (hG : 4 * sc.T ≤ sc.G) (he : sc.e ≤ ((4 * sc.T) ^ 6)⁻¹)
    (hτ : sc.τ ≤ (((4 * sc.T) ^ 6)⁻¹ / (4 * sc.T)) ^ 4) : UltrafilterTendstoAtTopRepData where
  ω := sc.ω
  n := sc.n
  T := 4 * sc.T
  e := ((4 * sc.T) ^ 6)⁻¹
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  existsComputableEffectiveCase := sc.existsComputableEffectiveCase
  nBound := sc.nBound
  hLogLeT := sc.hLogLeT.trans (by linarith [sc.tEqLeSelfPowLe])
  tEqLeSelfPowLe := by linarith [sc.tEqLeSelfPowLe]
  maxBound := hG
  valuePos := by have := sc.tEqLeSelfPowLe; positivity
  addLeLog := by
    have hT : 1 ≤ 4 * sc.T := by linarith [sc.tEqLeSelfPowLe]
    rw [one_div]
    exact inv_anti₀ (by linarith) (le_self_pow₀ hT (by norm_num))
  valuePos_2 := sc.valuePos_2
  hPowBound_2 := hτ
  hPowBound := by
    have hG0Impl : 0 ≤ sc.G := by linarith [sc.tEqLeSelfPowLe, sc.maxBound]
    refine le_trans (pow_le_pow_left₀ (by have := sc.tEqLeSelfPowLe; positivity) ?_ 20) sc.hPowBound
    exact div_le_div_of_nonneg_left hG0Impl sc.valuePos he

private theorem tInProof_2 {c j : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {T'' : ℝ} (hW : SubringOrderExponentTestData c sc g sc.T)
    (hTT : sc.T ≤ T'') (hpowImpl : T'' ^ j ≤ sc.T ^ c) (hb : (g.β * T'') ^ j ≤ (g.β * sc.T) ^ c) :
    SubringOrderExponentTestData j sc g T'' := by
  obtain ⟨h1, h2, h3, h4, h5, h6Impl, h7, h8Impl⟩ := hW
  have hT0Impl : 0 < T'' := by linarith [sc.tEqLeSelfPowLe]
  refine ⟨h1.trans hTT, h2.trans hTT, hpowImpl.trans h3, hb.trans h4, hb.trans h5, h6Impl, fun P hP => ?_, h8Impl⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  have : (sc.T ^ c)⁻¹ ≤ (T'' ^ j)⁻¹ := inv_anti₀ (by positivity) hpowImpl
  gcongr

private theorem powBoundInProof_1960 {x : ℝ} (hx : 5 ≤ x) : x ^ 2 + 1 ≤ x ^ 4 ∧ 4 * x ^ 3 + 1 ≤ x ^ 4 := by
  have h2 : 25 ≤ x ^ 2 := by nlinarith
  have h3 : 125 ≤ x ^ 3 := by nlinarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg x)]
  · nlinarith [mul_le_mul_of_nonneg_right hx (by positivity : (0 : ℝ) ≤ x ^ 3)]

set_option maxHeartbeats 800000 in
theorem polynomialNeNum (hS : NeZeroMeasurableConditionCondition) :
    ∃ c : ℕ, ∀ k : ℕ, c ≤ k →
      ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      UltrafilterTendstoTendstoCharZero c sc g q₀ l L m a q →
      ∀ (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹),
      UltrafilterTendstoTendstoCharZero k (laurentPolynomial_2 sc k hG he) g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], Real.log Q ≤ sc.T / 2 →
      ∀ (Q₀ : ℕ) [NeZero Q₀], Real.log Q₀ ≤ (laurentPolynomial_2 sc k hG he).T / 2 →
      ∀ (J : w.AtTopMeasureCondition sc Q a) (J₀ : w.AtTopMeasureCondition (laurentPolynomial_2 sc k hG he) Q₀ a),
      ∃ (S : UltrafilterTendstoAtTopRepData) (Q₂ : ℕ) (_ : NeZero Q₂), S.T = 4 * sc.T ∧ S.e ≤ (sc.T ^ 6)⁻¹ ∧
        S.τ ≤ (sc.T ^ 12)⁻¹ ∧ 4 * (Q : ℝ) ≤ S.τ * Q₂ ∧ 4 * (Q₀ : ℝ) ≤ S.τ * Q₂ ∧
        (Q₂ : ℝ) ≤ Real.exp S.T ∧ Nonempty (w.AtTopMeasureCondition S Q₂ a) ∧ (∃ J' : w.AtTopMeasureCondition S Q a, J'.Y = J.Y) ∧
        ∃ J₀' : w.AtTopMeasureCondition S Q₀ a, J₀'.Y = J₀.Y := by
  obtain ⟨cH, hH⟩ := cardBound_6 hS
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 13 * cH + 60 := ⟨_, rfl⟩
  refine ⟨C, ?_⟩
  intro k hk w sc g q₀ l L m a q _ hsetImpl hG he _ Q _ hLogLePow_12 Q₀ _ hLogEqBy_21 J J₀
  obtain ⟨⟨⟨qIdentity, hArithmeticActionMemSubmodule⟩, hW⟩, hCoeffMemSubring, -, -, -, -, hm, hst, hle, hon, -, -, -⟩ := hsetImpl
  have hT := sc.tEqLeSelfPowLe
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hT0Impl : 0 < sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hW.2.2.1
  have logInProof_149 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ coefficientNormInProof
  have hA : 4 * sc.T ≤ sc.T ^ 2 := by nlinarith
  have hFinrankIdentity_5 : ∀ j : ℕ, (4 * sc.T) ^ j ≤ sc.T ^ (2 * j) := fun j => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hA j
  have isPreconnectedInProof_12 : ∀ j : ℕ, j ≤ C → sc.T ^ j ≤ sc.T ^ C := fun j hj => pow_le_pow_right₀ coefficientNormInProof hj
  have hBaseIdentity_6 : ∀ j : ℕ, j ≤ C → (g.β * sc.T) ^ j ≤ (g.β * sc.T) ^ C := fun j hj => pow_le_pow_right₀ logInProof_149 hj
  have hMem_21 : (g.β * (4 * sc.T) ^ 6) ^ cH ≤ (g.β * sc.T) ^ (13 * cH) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    calc g.β * (4 * sc.T) ^ 6 ≤ g.β * sc.T ^ 12 := mul_le_mul_of_nonneg_left (hFinrankIdentity_5 6) (by linarith)
      _ ≤ g.β ^ 13 * sc.T ^ 13 :=
          mul_le_mul (le_self_pow₀ hβ (by norm_num)) (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) (by positivity)
            (by positivity)
      _ = (g.β * sc.T) ^ 13 := (mul_pow _ _ _).symm
  have hBijOnGt : (g.β * (4 * sc.T) ^ 6) ^ cH ≤ (g.β * sc.T) ^ C := hMem_21.trans (hBaseIdentity_6 _ (by omega))
  have hpowImpl : ((4 * sc.T) ^ 6) ^ cH ≤ sc.T ^ C := by
    rw [← pow_mul]; exact (hFinrankIdentity_5 _).trans (isPreconnectedInProof_12 _ (by omega))
  have he1 : sc.e ≤ 1 := sc.addLeLog.trans (by rw [div_le_one hT0Impl]; linarith)
  have mvPowerSeries_49 : sc.τ ≤ (sc.T ^ C)⁻¹ := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.valuePos.le coefficientNormInProof
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.valuePos.le hT0Impl.le) (h1.trans he1) (by norm_num)
    exact sc.hPowBound_2.trans (h2.trans (h1.trans qIdentity))
  have hPowEqBy_13 : ((4 * sc.T) ^ (k + 1))⁻¹ ≤ ((4 * sc.T) ^ 6)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  have triMapIntCastEq : sc.e ≤ ((4 * sc.T) ^ 6)⁻¹ := by linarith [sc.valuePos]
  have hSMembership_3 : sc.τ ≤ (((4 * sc.T) ^ 6)⁻¹ / (4 * sc.T)) ^ 4 := by
    have hPowIdentity_518 : (((4 * sc.T) ^ 6)⁻¹ / (4 * sc.T)) ^ 4 = ((4 * sc.T) ^ 28)⁻¹ := by
      field_simp
    rw [hPowIdentity_518]
    exact mvPowerSeries_49.trans (inv_anti₀ (by positivity) ((hFinrankIdentity_5 28).trans (isPreconnectedInProof_12 _ (by omega))))
  have subgroupInProof_13 : 4 * sc.T ≤ sc.G := by linarith
  have hmax : max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) ≤ sc.G := by
    have hG1Impl : 1 ≤ sc.G := by linarith
    refine max_le subgroupInProof_13 ?_
    calc sc.G ^ ((1 : ℝ) / 10) ≤ sc.G ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hG1Impl (by norm_num)
      _ = sc.G := Real.rpow_one _
  have hx2 : Real.exp (2 * sc.T) = Real.exp sc.T ^ 2 := by
    have := Real.exp_nat_mul sc.T 2; push_cast at this; exact this
  have hPowLeX_3 : Real.exp (4 * sc.T) = Real.exp sc.T ^ 4 := by
    have := Real.exp_nat_mul sc.T 4; push_cast at this; exact this
  have hQ : (Q : ℝ) ≤ Real.exp sc.T ^ 2 := by
    have hAevalGtElim : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    rw [← hx2, ← Real.exp_log hAevalGtElim]
    exact Real.exp_le_exp.2 (by linarith)
  have inrInProof_38 : (Q₀ : ℝ) ≤ Real.exp sc.T ^ 2 := by
    have hAevalGtElim : (0 : ℝ) < Q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₀)
    rw [← hx2, ← Real.exp_log hAevalGtElim]
    exact Real.exp_le_exp.2 (hLogEqBy_21.trans (by show 4 * sc.T / 2 ≤ 2 * sc.T; linarith))
  have hOneLeLo : 1 ≤ sc.lo := (one_le_pow₀ logInProof_149).trans hW.2.2.2.1
  have hHahnSeriesIdentity : 1 ≤ sc.Y := hOneLeLo.trans sc.logLe_2
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.nBound
  have hLogEqLogNonneg_12 : 0 ≤ Real.log sc.Y := Real.log_nonneg hHahnSeriesIdentity
  have hLogBound_41 : Real.log sc.Y ≤ sc.T := le_trans (le_mul_of_one_le_left hLogEqLogNonneg_12 hn1) sc.hLogLeT
  have hStarIdentity_2 : sc.Y ≤ Real.exp sc.T := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < sc.Y)]; exact Real.exp_le_exp.2 hLogBound_41
  have hSqrtBound_2 : sc.Y ^ sc.n ≤ Real.exp sc.T := by
    rw [← Real.exp_log (pow_pos (by linarith) _ : (0 : ℝ) < sc.Y ^ sc.n)]
    exact Real.exp_le_exp.2 (by rw [Real.log_pow]; exact sc.hLogLeT)
  have hInrIdentity_9 : g.β ≤ Real.exp sc.T := by
    have : g.β ≤ (g.β * sc.T) ^ C :=
      (le_mul_of_one_le_right (by linarith) coefficientNormInProof).trans (le_self_pow₀ logInProof_149 (by omega))
    exact this.trans (hW.2.2.2.1.trans (sc.logLe_2.trans hStarIdentity_2))
  have hbx : (g.β * (4 * sc.T) ^ 6) ^ cH ≤ Real.exp sc.T :=
    hBijOnGt.trans (hW.2.2.2.1.trans (sc.logLe_2.trans hStarIdentity_2))
  have hInlEqBy : (Real.exp sc.T)⁻¹ ≤ sc.τ := (inv_anti₀ (by linarith) hInrIdentity_9).trans hArithmeticActionMemSubmodule
  have hSubalgebraEqLeTrans_2 : 5 ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
  have hxpos : 0 < Real.exp sc.T := Real.exp_pos _
  obtain ⟨h4, idealInProof_69⟩ := powBoundInProof_1960 hSubalgebraEqLeTrans_2
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q₂ : ℕ, Q₂ = ⌊Real.exp sc.T ^ 4⌋₊ := ⟨_, rfl⟩
  have hExpEqCastPow : Real.exp sc.T ^ 4 - 1 ≤ Q₂ := by
    rw [hQ₂]; linarith [Nat.lt_floor_add_one (Real.exp sc.T ^ 4)]
  have hLogIdentity_26 : (Q₂ : ℝ) ≤ Real.exp (4 * sc.T) := by
    rw [hQ₂, hPowLeX_3]; exact Nat.floor_le (by positivity)
  have hPosOfNeZeroIdentity_4 : 0 < Q₂ := by
    have : (0 : ℝ) < Q₂ := by have := pow_pos hxpos 2; linarith
    exact_mod_cast this
  have hNeZeroEqNe : NeZero Q₂ := ⟨hPosOfNeZeroIdentity_4.ne'⟩
  have hkeyImpl : 4 * Real.exp sc.T ^ 2 ≤ sc.τ * Q₂ := by
    have h2 : 4 * Real.exp sc.T ^ 2 ≤ (Real.exp sc.T)⁻¹ * Q₂ := by
      rw [le_inv_mul_iff₀ hxpos]
      have : Real.exp sc.T * (4 * Real.exp sc.T ^ 2) = 4 * Real.exp sc.T ^ 3 := by ring
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_right hInlEqBy (Nat.cast_nonneg _))
  have hYbEqLam : sc.Y ^ sc.n * (g.β * (4 * sc.T) ^ 6) ^ cH ≤ Q₂ := by
    have h1 : sc.Y ^ sc.n * (g.β * (4 * sc.T) ^ 6) ^ cH ≤ Real.exp sc.T * Real.exp sc.T :=
      mul_le_mul hSqrtBound_2 hbx (by positivity) (by positivity)
    have : Real.exp sc.T * Real.exp sc.T = Real.exp sc.T ^ 2 := by ring
    linarith
  let S := maxBoundValuePos_3 sc subgroupInProof_13 triMapIntCastEq hSMembership_3
  have hTT : 4 * sc.T ≤ (4 * sc.T) ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
  have hPowIdentity_785 : SubringOrderExponentTestData cH sc g ((4 * sc.T) ^ 6) := tInProof_2 hW (by linarith) hpowImpl hBijOnGt
  have hBallMembership_2 : SubringOrderExponentTestData cH S g ((4 * sc.T) ^ 6) := hPowIdentity_785
  have hIsSaturatedIdentity : MeasurableCondition sc.n a := ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
  have hEqInProof_41 : Nonempty (w.AtTopMeasureCondition S Q₂ a) :=
    hH w S g ((4 * sc.T) ^ 6) hTT le_rfl hBallMembership_2 (hBijOnGt.trans hCoeffMemSubring) (mvPowerSeries_49.trans (inv_anti₀ (by positivity) hpowImpl)) hArithmeticActionMemSubmodule
      a Q₂ hIsSaturatedIdentity hon hle hYbEqLam hLogIdentity_26
  obtain ⟨J', hJ'⟩ := PairMemDomUpperData.AtTopMeasureCondition.tendstoDistinct w J (sc' := S) rfl rfl rfl rfl (show sc.T ≤ 4 * sc.T by linarith)
    triMapIntCastEq le_rfl le_rfl J.hat
  obtain ⟨J₀', hMatrixDistinct_3⟩ := PairMemDomUpperData.AtTopMeasureCondition.tendstoDistinct w J₀ (sc' := S) rfl rfl rfl rfl (le_refl (4 * sc.T)) hPowEqBy_13 hmax le_rfl
    J₀.hat
  refine ⟨S, Q₂, inferInstance, rfl, ?_, ?_, ?_, ?_, hLogIdentity_26, hEqInProof_41, ⟨J', hJ'⟩, J₀', hMatrixDistinct_3⟩
  · show ((4 * sc.T) ^ 6)⁻¹ ≤ (sc.T ^ 6)⁻¹
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hT0Impl.le (by linarith) 6)
  · show sc.τ ≤ (sc.T ^ 12)⁻¹
    exact mvPowerSeries_49.trans (inv_anti₀ (by positivity) (isPreconnectedInProof_12 _ (by omega)))
  · show 4 * (Q : ℝ) ≤ sc.τ * Q₂
    linarith
  · show 4 * (Q₀ : ℝ) ≤ sc.τ * Q₂
    linarith

end ArtinLSeries.InvAntiPowLeOfLeOneTheory.THxposTheory
