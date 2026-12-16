module

public import P.EntropyEstimates.ShiftedEntropyInequality.ScInvAnti
public import P.EntropyEstimates.ShiftedEntropyInequality.SqrtPolynomial
public import P.EntropyEstimates.ShiftedEntropyInequality.ExistsNeZeroLog
public import P.EntropyEstimates.ShiftedEntropyInequality.FamLeTrans
public import P.RationalPointApproximation.FamilyOperations.PowLeLog
public import P.EntropyEstimates.ScaleWindowEstimates.ExpMulPos
public import P.EntropyEstimates.ShiftedEntropyInequality.PadicAlgClMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.RLeScTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

set_option maxHeartbeats 800000 in
theorem addLeLog_32 {Θ T G N : ℝ} (hΘ : 100 ≤ Θ) (hT : Θ ^ 40 ≤ T) (hIndepGt : T ≤ G) (hN1 : 1 ≤ N)
    (hN : N ≤ 3 * Θ ^ 2) :
    2 * (N * (1 * G + 2)) ≤ G ^ 2 ∧
      N * (1 * G) + 2000 * N * (N * (1 * G + 2)) * Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹)) ≤ G ^ 2 ∧
      20 * N * (1 * T⁻¹) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) := by
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hTBound_3 : (0 : ℝ) < Θ ^ 2 := by positivity
  have memComplSingletonIff : Θ ^ 20 * Θ ^ 20 = Θ ^ 40 := by ring
  have hPowEqLeTrans : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 3
    norm_num at this ⊢; linarith
  have h7 : Θ ^ 7 ≤ Θ ^ 20 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
  have hPowEqBy_791 : Θ ^ 2 * Θ ^ 3 ≤ Θ ^ 7 := by
    have : Θ ^ 2 * Θ ^ 3 = Θ ^ 5 := by ring
    rw [this]; exact pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
  have hPowIdentity_587 : Θ ^ 4 * Θ ^ 3 = Θ ^ 7 := by ring
  have hPowEqPowLePowRight_132 : Θ ^ 20 ≤ Θ ^ 40 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
  have hT0Impl : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hG0Impl : 0 < G := lt_of_lt_of_le hT0Impl hIndepGt
  have hsq : ∀ X : ℝ, Θ ^ 40 ≤ X → Θ ^ 20 ≤ Real.sqrt X := by
    intro X hX
    have h1 : Real.sqrt ((Θ ^ 20) ^ 2) = Θ ^ 20 := Real.sqrt_sq (by positivity)
    rw [← h1]
    exact Real.sqrt_le_sqrt (by nlinarith)
  set s := Real.sqrt G with hsdef
  have hss : s * s = G := Real.mul_self_sqrt hG0Impl.le
  have hs : Θ ^ 20 ≤ s := hsq G (hT.trans hIndepGt)
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hPowBound_4 : N ≤ Θ ^ 20 / 1000 := by nlinarith
  have h12 : 2 * (N * (1 * G + 2)) ≤ G ^ 2 := by
    have hMvPolynomialEqZero : Θ ^ 20 ≤ G := by nlinarith
    have : 4 * N ≤ G := by nlinarith
    nlinarith
  refine ⟨h12, ?_, ?_⟩
  ·
    have hClosedBallMembership : 0 < 2 * (N * (1 * G + 2)) / (1 * T⁻¹) := by positivity
    have hX : 2 * (N * (1 * G + 2)) / (1 * T⁻¹) ≤ G ^ 3 := by
      rw [one_mul (T⁻¹), div_inv_eq_mul]
      calc 2 * (N * (1 * G + 2)) * T ≤ G ^ 2 * G :=
            mul_le_mul h12 hIndepGt hT0Impl.le (by positivity)
        _ = G ^ 3 := by ring
    have logInProof_155 : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
    have hLogLeS_2 : Real.log G = 2 * Real.log s := by
      rw [← hss, Real.log_mul hs0.ne' hs0.ne']; ring
    have hL : Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹)) ≤ 6 * s := by
      calc _ ≤ Real.log (G ^ 3) := Real.log_le_log hClosedBallMembership hX
        _ = 3 * Real.log G := by rw [Real.log_pow]; norm_num
        _ ≤ 6 * s := by rw [hLogLeS_2]; linarith
    have hL0Impl : 0 ≤ Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹)) := by
      apply Real.log_nonneg
      rw [one_mul (T⁻¹), div_inv_eq_mul]
      have : (1 : ℝ) ≤ 2 * (N * (1 * G + 2)) := by nlinarith
      nlinarith
    have hN2 : N ^ 2 ≤ 9 * Θ ^ 4 := by nlinarith
    have hPowEqPowPos_2 : (10 : ℝ) ^ 8 ≤ Θ ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4
      norm_num at this ⊢; linarith
    have h8Impl : Θ ^ 4 * Θ ^ 4 ≤ Θ ^ 20 := by
      rw [← pow_add]; exact pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
    have hNsImpl : 432000 * N ^ 2 ≤ s := by
      have h1 : 432000 * N ^ 2 ≤ 3888000 * Θ ^ 4 := by linarith
      have h2 : 3888000 * Θ ^ 4 ≤ Θ ^ 4 * Θ ^ 4 := by
        have : (0 : ℝ) ≤ Θ ^ 4 := by positivity
        nlinarith
      linarith
    have hG2Impl : 1 * G + 2 ≤ 2 * G := by nlinarith
    calc N * (1 * G) + 2000 * N * (N * (1 * G + 2)) * Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹))
        ≤ N * G + 2000 * N * (N * (2 * G)) * (6 * s) := by
          have hB : 2000 * N * (N * (1 * G + 2)) ≤ 2000 * N * (N * (2 * G)) := by
            have h0 : 0 ≤ 2000 * N := by positivity
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG2Impl (by positivity)) h0
          have e1 : N * (1 * G) = N * G := by ring
          exact add_le_add (le_of_eq e1) (mul_le_mul hB hL hL0Impl (by positivity))
      _ = N * G + 24000 * (N ^ 2) * G * s := by ring
      _ ≤ G ^ 2 := by
          have hPowIdentity_377 : Θ ^ 20 ≤ G := hPowEqPowLePowRight_132.trans (hT.trans hIndepGt)
          have extInProof_11 : N ≤ G / 2 := by linarith
          have hMulBound_25 : N * G ≤ G ^ 2 / 2 := by
            calc N * G ≤ (G / 2) * G := mul_le_mul_of_nonneg_right extInProof_11 hG0Impl.le
              _ = G ^ 2 / 2 := by ring
          have hm : 24000 * N ^ 2 * G * s ≤ G ^ 2 / 2 := by
            have zMod_269 : 24000 * N ^ 2 ≤ s / 2 := by linarith
            have : 24000 * N ^ 2 * s ≤ s * s / 2 := by
              calc 24000 * N ^ 2 * s ≤ (s / 2) * s := mul_le_mul_of_nonneg_right zMod_269 hs0.le
                _ = s * s / 2 := by ring
            calc 24000 * N ^ 2 * G * s = (24000 * N ^ 2 * s) * G := by ring
              _ ≤ (s * s / 2) * G := mul_le_mul_of_nonneg_right this hG0Impl.le
              _ = G ^ 2 / 2 := by rw [hss]; ring
          linarith
  ·
    have h1 : T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : T ^ (-(1 / 2 : ℝ)) = (Real.sqrt T)⁻¹ := by
      rw [Real.rpow_neg hT0Impl.le, ← Real.sqrt_eq_rpow]
    set t := Real.sqrt T with htdef
    have httImpl : t * t = T := Real.mul_self_sqrt hT0Impl.le
    have ht : Θ ^ 20 ≤ t := hsq T hT
    have ht0Impl : 0 < t := lt_of_lt_of_le (by positivity) ht
    have hValueNonneg_67 : (0 : ℝ) ≤ Θ ^ 20 := by positivity
    have hMulIdentity_419 : 20 * N ≤ t := by linarith
    refine le_trans ?_ h1
    rw [h2]
    calc 20 * N * (1 * T⁻¹) = 20 * N / T := by ring
      _ ≤ t / T := div_le_div_of_nonneg_right hMulIdentity_419 hT0Impl.le
      _ = t⁻¹ := by rw [← httImpl, div_mul_eq_div_div, div_self ht0Impl.ne', one_div]


theorem famProductSubmodules_6 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : matrixInProof_2 κ m → ℕ → ℝ → ℝ≥0} (J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q α.2) (a α)) {Θ : ℝ} (hΘ : 100 ≤ Θ)
    (hT : Θ ^ 40 ≤ sc.T) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q) (hB : IsUniformLocal B) :
    w.IsHomogeneousSubalgebraCondition ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B) (sc.G ^ 2) (sc.G ^ 2) (ResidueFamilyEstimates.oneInProof sc 4) := by
  classical
  have hBc := (iffCardSubmoduleIndep (E := fun α ω => B ω α)).1 hB
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have hG1Impl : (1 : ℝ) ≤ sc.G := by linarith
  have hG0Impl : 0 < sc.G := by linarith
  have hcard : Fintype.card (matrixInProof_2 κ m) = κ * (m + 1) := by simp [matrixInProof_2]
  set N : ℝ := ((Fintype.card (matrixInProof_2 κ m) + 1 : ℕ) : ℝ) with hXIdentity_2
  have hN1 : 1 ≤ N := by rw [hXIdentity_2]; exact_mod_cast Nat.le_add_left 1 _
  have hN : N ≤ 3 * Θ ^ 2 := by
    rw [hXIdentity_2, hcard]; push_cast
    have hValueNonneg_22 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
    nlinarith
  obtain ⟨h1, h2, h3⟩ := addLeLog_32 hΘ hT hIndepGt hN1 hN
  have hA1 : (1 : ℝ) ≤ 2 * (N * (1 * sc.G + 2)) := by nlinarith
  have hargImpl : 1 ≤ 2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹) := by
    rw [one_mul (sc.T⁻¹), div_inv_eq_mul]
    exact one_le_mul_of_one_le_of_one_le hA1 (by linarith)
  have hL0Impl := Real.log_nonneg hargImpl
  have hH0 : 0 ≤ N * (1 * sc.G) + 2000 * N * (N * (1 * sc.G + 2)) *
      Real.log (2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹)) := by positivity
  have hMulBound_25 : N * (1 * sc.G + 2) ≤ sc.G ^ 2 := by linarith
  have hByIdentity_390 : N ≤ sc.G := by
    have : N * sc.G ≤ sc.G * sc.G := by nlinarith
    exact le_of_mul_le_mul_right this hG0Impl
  have hPowBound_4 : N ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by linarith) hByIdentity_390 3
  have he1 : sc.e ≤ 1 := sc.addLeLog.trans (by rw [div_le_one hT0Impl]; linarith)
  have hΛ : 8 * (N * (1 * sc.G + 2)) * N ^ 3 * (N * (1 * sc.G) + 2000 * N * (N * (1 * sc.G + 2)) *
      Real.log (2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹))) / 1 ^ 3 ≤ sc.ω.Λ := by
    rw [one_pow, div_one]
    calc 8 * (N * (1 * sc.G + 2)) * N ^ 3 * (N * (1 * sc.G) + 2000 * N * (N * (1 * sc.G + 2)) *
          Real.log (2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹)))
        ≤ 8 * sc.G ^ 2 * sc.G ^ 3 * sc.G ^ 2 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hMulBound_25 (by norm_num)) hPowBound_4 (by positivity)
            (by positivity)) h2 hH0 (by positivity)
      _ = 8 * sc.G ^ 7 := by ring
      _ ≤ sc.G ^ 13 * sc.G ^ 7 := by
          have : (8 : ℝ) ≤ sc.G ^ 13 := le_trans (by linarith) (le_self_pow₀ hG1Impl (by norm_num))
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = sc.G ^ 20 := by ring
      _ ≤ (sc.G / sc.e) ^ 20 := pow_le_pow_left₀ hG0Impl.le (le_div_self hG0Impl.le sc.valuePos he1) 20
      _ ≤ sc.ω.Λ := sc.hPowBound
  have hx := ArtinLSeries.MulInvLeIffSubLeIffLeAddTheory.spanGtCard (fun α => (J α).Y fun o => B o α) (fun _ => (1 : ℝ≥0)) 1 le_rfl
    (fun _ => le_rfl) sc.ω hG1Impl (inv_pos.2 hT0Impl)
    (by rw [NNReal.coe_one, one_mul]; exact inv_le_one_of_one_le₀ (by linarith))
    (fun α => (J α).mean _ (hBc.1 α))
    (fun α => by
      obtain ⟨y, hy, hd⟩ := (J α).approx _ (hBc.1 α)
      exact ⟨y, hy, hd.trans (sc.addLeLog.trans_eq (one_div _))⟩)
    (by simp only [NNReal.coe_one]; exact hΛ)
  simp only [NNReal.coe_one] at hx
  have hpi : (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B =
      boxSum Finset.univ fun α => (1 : ℝ≥0) • (J α).Y fun o => B o α := by
    simp only [one_smul]; rfl
  rw [hpi]
  obtain ⟨y, hy, hd⟩ := hx
  exact ⟨y, hy.mono h1 h2, hd.trans h3⟩

theorem neZeroLeSc (hH : NeZeroMeasurableConditionCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : UltrafilterTendstoAtTopRepData, padicAlgCl c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], UnivFilterCondition_2 ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.AtTopMeasureCondition sc' (Q' i) (Cone.coneInProof_2 sc'.n ((iocExp g i₀ kl hMap).indicator fun _ => (1 : ℝ≥0))),
    ∀ J' : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q' α.2) (icoIndicator_2 g i₀ kl hMap α),
    ∀ B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q', IsUniformLocal B →
      (∃ R Bd e : ℝ, w.IsHomogeneousSubalgebraCondition ((famInProof_10 (κ := κ) ϖ R' K).Y B) R Bd e ∧ R ≤ sc.G ^ 64 ∧ Bd ≤ sc.G ^ 64 ∧ e ≤ ResidueFamilyEstimates.oneInProof sc 4) ∧
      (∃ R Bd e : ℝ, w.IsHomogeneousSubalgebraCondition ((FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B) R Bd e ∧ R ≤ sc.G ^ 2 ∧ Bd ≤ sc.G ^ 2 ∧ e ≤ ResidueFamilyEstimates.oneInProof sc 4) ∧
      radius ((famInProof_10 (κ := κ) ϖ R' K).Y B) ≤ Θ ^ C ∧ radius ((FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B) ≤ Θ ^ C := by
  obtain ⟨ofRealIdentity, hcx⟩ := InvLeCommSqrtEqRpowTheory.existsNeZeroLog_16
  refine ⟨6, ofRealIdentity + 42, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap hS R' hR1 hR2Impl sc' hEImpl hω hT hG hn Q' _ hQ hLogLePow_12 K J' B hB
  have hEnvIdentity := hE.subfieldIdentity_2
  have hΘ := hS.leTransLe
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hMBound_6 : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.hMLeR).trans hS.r_le
  have hPowLeT : ∀ k, k ≤ ofRealIdentity + 42 → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ hOneStrictBound_2 hk).trans hS.hPowBound_7
  obtain ⟨⟨⟨-, -⟩, hK, expInProof_150, hPowBound_72, -⟩, -, -, -⟩ := hE
  have coefficientNormInProof : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have isPreconnectedInProof_12 : sc.T ^ 2 ≤ sc.T ^ (ofRealIdentity + 42) := pow_le_pow_right₀ (by linarith) (by omega)
  have hβ : sc.T ^ 2 ≤ g.β := isPreconnectedInProof_12.trans hPowBound_72
  have he1 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.hValuePos_2.le; positivity)
  have hELeK : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.mpr ?_) expInProof_150
    have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right i₀ hMap).trans hS.hAddBound_4
    exact mul_le_mul_of_nonneg_right this g.hValuePos_2.le
  have hLe_57 : sc'.T ≤ ϖ := by
    rw [hT, hS.hExpIdentity]
    have : sc.T ≤ 2 / 5 * g.β := by nlinarith
    nlinarith
  have hScEqBy_2 : (ϖ : ℝ) ≤ g.β * sc'.T := by
    rw [hT, hS.hExpIdentity]
    have filterInProof_54 : 0 ≤ g.β := g.hValuePos.le
    nlinarith
  have hBaseIdentity_4 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hx := hcx w sc' g (hEImpl.mono (by omega)) Θ hΘ (by rw [hT]; exact hPowLeT ofRealIdentity (by omega)) κ m hS.hOneLeM hMBound_6
    hS.realInProof_6 ϖ R' hLe_57 hScEqBy_2 (by rw [hG]; exact hR1) (by rw [hG]; exact hR2Impl) Q'
    (by rw [hT]; exact hQ.mono (pow_le_pow_right₀ hBaseIdentity_4 (by omega))) (by rw [hT]; exact hLogLePow_12) _ K B hB
  have hErrBound : ResidueFamilyEstimates.oneInProof sc' 4 = ResidueFamilyEstimates.oneInProof sc 4 := by unfold ResidueFamilyEstimates.oneInProof; rw [hT]
  rw [hG, hErrBound] at hx
  have hp := famProductSubmodules_6 J' hΘ (hPowLeT 40 (by omega)) hS.realInProof_6 hMBound_6 B hB
  have hxn := BiUnionIcoIocMapSuccExistsPropTheory.famLeTrans hS hEImpl.subfieldIdentity_2 hn (by rw [hT] at hLe_57; linarith) R' K B hB
  have hpn := RpowLeRpowRLeTheory.famProductSubmodules_2 hEnvIdentity hS J' B hB
  exact ⟨⟨_, _, _, hx, le_rfl, le_rfl, le_rfl⟩, ⟨_, _, _, hp, le_rfl, le_rfl, le_rfl⟩, hxn,
    hpn.trans (pow_le_pow_right₀ hOneStrictBound_2 (by norm_num))⟩

end ArtinLSeries.Filter.RLeScTheory
