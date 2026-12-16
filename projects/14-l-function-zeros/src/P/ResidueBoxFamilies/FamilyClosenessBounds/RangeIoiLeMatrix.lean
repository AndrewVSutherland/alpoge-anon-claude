module
public import P.ResidueBoxFamilies.FamilyClosenessBounds.IndepCondition
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.OrderReduction.ExistsNeZeroLog
public import P.ResidueBoxFamilies.BoxPlaceSplittings.MulIdentityLeMatrix
public import P.ResidueBoxFamilies.BoxPlaceSplittings.Small
public import P.ResidueBoxFamilies.BoxPlaceSplittings.DistLeMul
public import P.ResidueBoxFamilies.FamilyClosenessBounds.LogBound2
public import P.ResidueBoxFamilies.FamilyClosenessBounds.PowBound2
public import P.GaloisReductionEstimates.UniformModularVariables.DistLeAdd

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

namespace TgHEposTheory

theorem powLeLog_23 {T x : ℝ} (hT : 1 ≤ T)
    (logBound : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ))
    (hlo : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ x) (hhi : x ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) :
    T ^ (1 / 2000 : ℝ) ≤ Real.log x ∧ Real.log x ≤ T ^ (1 / 1000 : ℝ) := by
  have hE : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have hT0Impl : 0 < T := by linarith
  constructor
  · calc T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log hE hlo
  · calc Real.log x ≤ Real.log (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) := Real.log_le_log (hE.trans_le hlo) hhi
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul hE.ne' (by positivity), Real.log_exp, Real.log_pow]; push_cast; ring
      _ ≤ _ := logBound

theorem logPos_25 {T : ℝ} (hT : 4 ≤ T)
    (logBound : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (hLogLePow_13 : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q Q₂ : ℕ, 0 < Q ∧ 0 < Q₂ ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ)) ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ)) := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hE1 : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (by positivity)
  have hExpBound_10 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ coefficientNormInProof
  have hIndepGt_2 : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 := one_le_mul_of_one_le_of_one_le hE1 hExpBound_10
  have hCoeffEqPolynomial : (q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := by
    have hq0Impl : (0 : ℝ) < q := by exact_mod_cast hq
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log hq0Impl).symm
      _ ≤ _ := Real.exp_le_exp.mpr hLogLePow_13
  have h2 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by
    have h4 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    calc Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 / 2 := by linarith
      _ ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T / 2 := by linarith
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by ring
  obtain ⟨Q, hLogIdentity_16, hPosOfNeZeroIdentity⟩ : ∃ Q : ℕ, (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 ∧
      Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 ≤ Q :=
    ⟨⌊Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2⌋₊, Nat.floor_le (by positivity), by
      have h1 := Nat.lt_floor_add_one (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2)
      linarith⟩
  obtain ⟨Q₂, hExpEqCastPow, hLogIdentity_26⟩ : ∃ Q₂ : ℕ, (Q : ℝ) * T ^ 10 ≤ Q₂ ∧ (Q₂ : ℝ) < Q * T ^ 10 + 1 :=
    ⟨⌈(Q : ℝ) * T ^ 10⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hC : 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have h := mul_le_mul (mul_le_mul hIndepGt_2 hExpBound_10 zero_le_one (by positivity)) hT (by norm_num) (by positivity)
    calc (4 : ℝ) = 1 * 1 * 4 := by norm_num
      _ ≤ _ := h
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by ring
  have hA : (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by
    calc (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 * T ^ 10 :=
          mul_le_mul_of_nonneg_right hLogIdentity_16 (by positivity)
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by ring
  have hGt_9 : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ Q := (le_mul_of_one_le_right (by positivity) hExpBound_10).trans hPosOfNeZeroIdentity
  have hAddBound_19 : (Q : ℝ) ≤ Q * T ^ 10 := le_mul_of_one_le_right (by positivity) hExpBound_10
  have hAevalGtElim : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hGt_9
  have h11Impl : T ^ 11 ≤ T ^ 21 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hEpos : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have hExpEqCeilLtAddOne_2 : (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 :=
      mul_le_mul_of_nonneg_left h11Impl hEpos.le
    have : 0 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 := by positivity
    linarith
  refine ⟨Q, Q₂, by exact_mod_cast hAevalGtElim, by exact_mod_cast (lt_of_lt_of_le hAevalGtElim (hAddBound_19.trans hExpEqCastPow)), ?_, hExpEqCastPow,
    powLeLog_23 coefficientNormInProof logBound hGt_9 hExpEqCeilLtAddOne_2, powLeLog_23 coefficientNormInProof logBound (hGt_9.trans (hAddBound_19.trans hExpEqCastPow)) (by linarith)⟩
  exact (mul_le_mul_of_nonneg_right hCoeffEqPolynomial (by positivity)).trans hPosOfNeZeroIdentity


theorem measurableCondition_68 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) (t : ℝ≥0) :
    ZeroFreeHalfPlane.MeasurableCondition n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem smulApplySmulEqMul_14 {grImpl : TendstoFinsetSumCondition} {a : ℕ → ℝ → ℝ≥0} (ha : grImpl.LamCondition a) (t : ℝ≥0) :
    grImpl.LamCondition (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q q' : ℕ} [NeZero q] [NeZero q']

theorem zModGt_99 : SubmoduleCondition_3 (fun a : ZMod q × ZMod q' => a.1 - ((a.2.val : ℕ) : ZMod q)) := by
  intro c
  have e : {a : ZMod q × ZMod q' // a.1 - ((a.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun a => a.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod q), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, h⟩
        simp only [Subtype.mk.injEq, Prod.mk.injEq, and_true]
        rw [← h]; ring
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

theorem zModGt_80 (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {Q : ℕ} [NeZero Q] (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq : (q : ℝ) * sc.T ^ 10 ≤ Q) (hq' : (q' : ℝ) * sc.T ^ 4 ≤ q) {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc Q a)
    {y : FamImpl w (ZMod q × ZMod q')} {δ : ℝ}
    (h : Le (fun (B : ZMod Q) (d : ZMod q × ZMod q') =>
      B + (((d.1 - ((d.2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q) + ((d.2.val : ℕ) : ZMod Q)) J.toNeZeroSubmoduleZModDigitsData.toFamImpl y δ) :
    Le (fun (B : ZMod Q) (d : ZMod q × ZMod q') => B + ((d.1.val : ℕ) : ZMod Q)) J.toNeZeroSubmoduleZModDigitsData.toFamImpl y
      (δ + 2 * ResidueFamilyEstimates.oneInProof sc 1) := by
  refine ⟨fun d => (Equiv.addRight _).bijective, fun A X modInProof => ?_⟩
  let e : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun v => (v.1 - ((v.2.val : ℕ) : ZMod q), v.2)
      invFun := fun v => (v.1 + ((v.2.val : ℕ) : ZMod q), v.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  have hE : IsUniformLocal (pairVariables A fun o => e (X o)) :=
    comapGt (FamilyOperations.uniqueApplySymmApply ((Equiv.refl (ZMod Q)).prodCongr e)) _ modInProof
  obtain ⟨hA, hEX, hIE⟩ := indepIff.1 hE
  obtain ⟨hX1, hβ, hI1⟩ := indepIff.1 (show IsUniformLocal (pairVariables (fun o => (X o).1 - (((X o).2.val : ℕ) : ZMod q))
    (fun o => (X o).2)) from hEX)
  have hκ : ∀ x : ZMod q', |(((x.val : ℕ) : ℤ) : ℝ)| * sc.T ^ 4 ≤ q := by
    intro x
    have hx : (x.val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt x).le
    have hcoordEach_2 : (0 : ℝ) ≤ sc.T ^ 4 := by positivity
    calc |(((x.val : ℕ) : ℤ) : ℝ)| * sc.T ^ 4 = (x.val : ℝ) * sc.T ^ 4 := by
          rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
      _ ≤ q' * sc.T ^ 4 := mul_le_mul_of_nonneg_right hx hcoordEach_2
      _ ≤ q := hq'
  have hw := ResidueFamilyEstimates.ResNeZeroTheory.distLeMul_51 hT hLogLePow_11 hq J (A := A) (X := fun o => (X o).1 - (((X o).2.val : ℕ) : ZMod q))
    (β := fun o => (X o).2) hA hX1 hβ.1 (show Indep A (pairVariables _ _) from hIE) hI1 (fun x : ZMod q' => ((x.val : ℕ) : ℤ)) hκ
  have h1 := h.2 A X modInProof
  calc dist (J.toNeZeroSubmoduleZModDigitsData.toFamImpl.Y A ⊞₂ y.Y X)
        (J.toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => A o + (((X o).1.val : ℕ) : ZMod Q)) ⊞₂ y.Y X)
      ≤ dist (J.toNeZeroSubmoduleZModDigitsData.toFamImpl.Y A ⊞₂ y.Y X) (J.toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o =>
            A o + ((((X o).1 - (((X o).2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q) + (((X o).2.val : ℕ) : ZMod Q)) ⊞₂ y.Y X)
        + dist (J.toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o =>
            A o + ((((X o).1 - (((X o).2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q) + (((X o).2.val : ℕ) : ZMod Q)) ⊞₂ y.Y X)
          (J.toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => A o + (((X o).1.val : ℕ) : ZMod Q)) ⊞₂ y.Y X) := dist_triangle _ _ _
    _ ≤ δ + 2 * ResidueFamilyEstimates.oneInProof sc 1 := by
        refine add_le_add h1 ((distBound_136 _ _ _).trans ?_)
        have hw' := hw
        simp only [Int.cast_natCast, sub_add_cancel] at hw'
        exact hw'


theorem xLePow_56 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) :
    ResidueFamilyEstimates.oneInProof sc 1 + 10 * (ResidueFamilyEstimates.oneInProof sc 1 + ResidueFamilyEstimates.oneInProof sc 1 + 2 * ResidueFamilyEstimates.oneInProof sc 1) * sc.T ^ (1 / 1000 : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 2 ∧
    ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) → x ≤ sc.T ^ (1 / 2 : ℝ) / 2 := by
  have memComplSingletonIff_5 : (2 : ℝ) ^ 9000 ≤ (10 : ℝ) ^ 5000 := by
    calc (2 : ℝ) ^ 9000 = 8 ^ 3000 := by rw [show (9000 : ℕ) = 3 * 3000 from rfl, pow_mul]; norm_num
      _ ≤ 10 ^ 3000 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  set r := sc.T ^ (1 / 9000 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hT0Impl _
  have hTr : ∀ x : ℝ, sc.T ^ x = r ^ (9000 * x) := fun x => by
    rw [hr, ← Real.rpow_mul hT0Impl.le]; ring_nf
  have hr2Impl : (2 : ℝ) ≤ r := by
    have h : ((2 : ℝ) ^ (9000 : ℕ) : ℝ) ≤ sc.T := memComplSingletonIff_5.trans hT.1
    calc (2 : ℝ) = ((2 : ℝ) ^ (9000 : ℕ)) ^ (1 / 9000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ r := Real.rpow_le_rpow (by positivity) h (by norm_num)
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have e1 : ResidueFamilyEstimates.oneInProof sc 1 = r ^ (-3000 : ℝ) := by unfold ResidueFamilyEstimates.oneInProof; rw [hTr]; norm_num
  have e2 : ResidueFamilyEstimates.oneInProof sc 2 = r ^ (-1000 : ℝ) := by unfold ResidueFamilyEstimates.oneInProof; rw [hTr]; norm_num
  have e3Impl : sc.T ^ (1 / 1000 : ℝ) = r ^ (9 : ℕ) := by rw [hTr, ← Real.rpow_natCast]; norm_num
  have e4 : sc.T ^ (1 / 2 : ℝ) = r ^ (4500 : ℕ) := by rw [hTr, ← Real.rpow_natCast]; norm_num
  have h6Impl : (64 : ℝ) ≤ r ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num) hr2Impl 6; norm_num at this; linarith
  have h9Impl : (1 : ℝ) ≤ r ^ 9 := one_le_pow₀ hr1
  refine ⟨?_, fun x hx0 hx => ?_⟩
  · have key : 1 + 40 * r ^ 9 ≤ r ^ (2000 : ℝ) := by
      rw [show (2000 : ℝ) = ((2000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc 1 + 40 * r ^ 9 ≤ 64 * r ^ 9 := by linarith
        _ ≤ r ^ 6 * r ^ 9 := mul_le_mul_of_nonneg_right h6Impl (by positivity)
        _ = r ^ 15 := by ring
        _ ≤ r ^ 2000 := pow_le_pow_right₀ hr1 (by norm_num)
    rw [e1, e2, e3Impl]
    calc r ^ (-3000 : ℝ) + 10 * (r ^ (-3000 : ℝ) + r ^ (-3000 : ℝ) + 2 * r ^ (-3000 : ℝ)) * r ^ 9
        = r ^ (-3000 : ℝ) * (1 + 40 * r ^ 9) := by ring
      _ ≤ r ^ (-3000 : ℝ) * r ^ (2000 : ℝ) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = r ^ (-1000 : ℝ) := by rw [← Real.rpow_add hr0]; norm_num
  · rw [e3Impl] at hx
    rw [e4]
    have hbig : 2 * r ^ 9 ≤ (r ^ 4500 / 2) ^ 2 := by
      have h1 : r ^ 15 ≤ r ^ 9000 := pow_le_pow_right₀ hr1 (by norm_num)
      have h2 : 8 * r ^ 9 ≤ r ^ 15 := by
        calc 8 * r ^ 9 ≤ r ^ 6 * r ^ 9 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = r ^ 15 := by ring
      calc 2 * r ^ 9 ≤ r ^ 9000 / 4 := by linarith
        _ = (r ^ 4500 / 2) ^ 2 := by ring
    by_contra hc
    push_neg at hc
    have := pow_lt_pow_left₀ hc (by positivity) (two_ne_zero)
    linarith

end TgHEposTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {grImpl : TendstoFinsetSumCondition} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem rangeIoiLeMatrix_3 (H : IndepCondition w sc grImpl q q' p g g' top lam)
    {lamInProof_95 : NeZeroFamZModCellData w sc q ((1 - lam) • g')} {lamInProof_89 : NeZeroFamZModCellData w sc q' ((1 - lam) • g)} (tmInProof_2 : ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_95)
    (tmInProof : ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_89) {d : ℕ → ℝ → ℝ≥0} (hd : ZeroFreeHalfPlane.MeasurableCondition sc.n d) (hdt : grImpl.LamCondition d)
    (hTopBound : ∀ j μ, d j μ ≤ top j μ) {tgInProof_2 : NeZeroFamZModCellData w sc q d} (tgInProof : ResidueFamilyEstimates.NeZeroSubmoduleZModData tgInProof_2)
    {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} (setoidInProof_19 : IsUniformLocal fun o => (Z o, X' o)) :
    ZeroFreeHalfPlane.rangeIoi sc.n ((1 - lam) • g) d - ResidueFamilyEstimates.oneInProof sc 2 ≤
      conePairing (lamInProof_95.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lamInProof_89.Y X') (tgInProof_2.Y Z) := by
  classical
  have hLeTransIdentity_83 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) H.subfieldIdentity_2.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hcoordEach_2 : (4 : ℝ) ≤ sc.T := by linarith
  have hCastPosIdentity : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Q, Q₂, hAevalGtElim, hCastPosIdentity_3, hqQ, hLeTransIdentity_31, ⟨hPosOfNeZeroIdentity, hLogIdentity_16⟩, ⟨hExpEqCastPow, hLogIdentity_26⟩⟩ :=
    TgHEposTheory.logPos_25 hcoordEach_2 H.logBound hCastPosIdentity H.inrInProof
  haveI : NeZero Q := ⟨hAevalGtElim.ne'⟩
  haveI : NeZero Q₂ := ⟨hCastPosIdentity_3.ne'⟩
  obtain ⟨-, sg, leAddSelf, -⟩ := H.of_applyInProof
  obtain ⟨-, tg, tg', -⟩ := H.tiles
  have hg' : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact le_trans (le_add_of_nonneg_left (by positivity)) (H.le_top j μ)
  have hgg : ∀ j μ, ((1 - lam) • g) j μ ≤ ((1 - lam) • g') j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (H.subalgebraBound_2 j μ) (by positivity)
  have hg : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => (hgg j μ).trans (hg' j μ)
  have genSubgroupEquiv := H.logInProof_10 _ (TgHEposTheory.measurableCondition_68 leAddSelf (1 - lam)) (TgHEposTheory.smulApplySmulEqMul_14 tg' (1 - lam)) hg'
  have CoeffConstantZeroCondition := H.logInProof_10 _ (TgHEposTheory.measurableCondition_68 sg (1 - lam)) (TgHEposTheory.smulApplySmulEqMul_14 tg (1 - lam)) hg
  have mvPowerSeries_3 := H.logInProof_10 d hd hdt hTopBound
  have lab_2 : w.AtTopMeasureCondition sc Q ((1 - lam) • g') := (genSubgroupEquiv.1 Q hPosOfNeZeroIdentity hLogIdentity_16).some
  have Jb : w.AtTopMeasureCondition sc Q ((1 - lam) • g) := (CoeffConstantZeroCondition.1 Q hPosOfNeZeroIdentity hLogIdentity_16).some
  have hLamIdentity_37 : w.AtTopMeasureCondition sc Q₂ ((1 - lam) • g) := (CoeffConstantZeroCondition.1 Q₂ hExpEqCastPow hLogIdentity_26).some
  have JdImpl : w.AtTopMeasureCondition sc Q d := (mvPowerSeries_3.1 Q hPosOfNeZeroIdentity hLogIdentity_16).some
  have hq : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) (by positivity)).trans H.qq
  have hLeMulOfOneLeRightIdentity_2 : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ coefficientNormInProof)).trans hqQ
  have realInProof_98 : (q' : ℝ) * sc.T ^ 10 ≤ Q := H.qq.trans hLeMulOfOneLeRightIdentity_2
  have L1 := ResidueFamilyEstimates.zMod_52 hgg Jb lab_2 hLeTransIdentity_31 hLogIdentity_26 hLamIdentity_37 tmInProof_2 hqQ hLogIdentity_16 H.subfieldIdentity_2
  have L2 := ResidueFamilyEstimates.zMod_52 (fun _ _ => le_rfl) Jb Jb hLeTransIdentity_31 hLogIdentity_26 hLamIdentity_37 tmInProof realInProof_98 hLogIdentity_16 H.subfieldIdentity_2
  have hFamGt := actGt L1 (TgHEposTheory.zModGt_99 (q := q) (q' := q'))
  have hZModIdentity_31 := actGt L2 (toFunInvFunMap (Φ := ZMod q) (Γ := ZMod q'))
  set u := comapSubmodule _ (TgHEposTheory.zModGt_99 (q := q) (q' := q')) lamInProof_95.toFamImpl with hu
  set v := comapSubmodule _ (toFunInvFunMap (Φ := ZMod q) (Γ := ZMod q')) lamInProof_89.toFamImpl with hvImpl
  have M1Impl := actInProof_6 hFamGt v
  have M2 := actInProof_2 (actInProof_6 hZModIdentity_31 u) (y' := add u v) (e := 0) (fun X _ => by
    rw [dist_le_zero]; exact boxMidIdentityEq _ _)
  have M := actGt_4 M1Impl M2
  have M' := TgHEposTheory.zModGt_80 H.subfieldIdentity_2 hLogIdentity_16 hqQ hq Jb (y := add u v) (δ := ResidueFamilyEstimates.oneInProof sc 1 + (ResidueFamilyEstimates.oneInProof sc 1 + 2 * 0)) M
  obtain ⟨E, hE, -⟩ := ArithmeticProofFramework.ResidueGeometry.isRatLeSqrt (ZMod Q) setoidInProof_19.1
  have hSqrtEqOneLeSqrt : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have hsq : sc.T ^ (1 / 1000 : ℝ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 := by nlinarith
  have hga : rangeIoi sc.n ((1 - lam) • g) ((1 - lam) • g) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 :=
    ((ResidueFamilyEstimates.ContinuousCoeContinuousOnInvTheory.logBound_81 Jb hE).trans H.subfieldIdentity_2.2.1).trans hsq
  have hgd : rangeIoi sc.n d d ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 :=
    ((ResidueFamilyEstimates.ContinuousCoeContinuousOnInvTheory.logBound_81 JdImpl hE).trans H.subfieldIdentity_2.2.1).trans hsq
  obtain ⟨hfin, hnb⟩ := TgHEposTheory.xLePow_56 H.subfieldIdentity_2
  have hy : ∀ X : MixedSampleSpace → ZMod q × ZMod q', IsUniformLocal X → radius ((add u v).Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    have h1 := ResidueFamilyEstimates.LeOneAddRightTheory.powBoundInProof_494 H.subfieldIdentity_2 lab_2 tmInProof_2
      (comapGt (TgHEposTheory.zModGt_99 (q := q) (q' := q')) X hX)
    have h2 := ResidueFamilyEstimates.LeOneAddRightTheory.powBoundInProof_494 H.subfieldIdentity_2 Jb tmInProof (comapGt toFunInvFunMap X hX)
    have n1 := hnb _ (valueNonneg _) h1
    have n2Impl := hnb _ (valueNonneg _) h2
    calc radius ((add u v).Y X) ≤ radius (u.Y X) + radius (v.Y X) := ResidueFamilyEstimates.InvLeInvMulLtMulTheory.spanLeCard _ _
      _ ≤ sc.T ^ (1 / 2 : ℝ) / 2 + sc.T ^ (1 / 2 : ℝ) / 2 := add_le_add n1 n2Impl
      _ = sc.T ^ (1 / 2 : ℝ) := by ring
  have hip := ResidueFamilyEstimates.mulIdentityLeMatrix H.subfieldIdentity_2 hSqrtEqOneLeSqrt le_rfl hga hgd (χ := Prod.fst) toFunInvFunMap_2 Jb (add u v) hy M' hqQ hLogIdentity_16 JdImpl
    tgInProof setoidInProof_19
  have hEqImpl : (add u v).Y (fun o => (Z o, X' o)) = lamInProof_95.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lamInProof_89.Y X' := rfl
  rw [hEqImpl] at hip
  linarith

end ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory
