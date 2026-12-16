module

public import P.ResidueBoxProfiles.RampProfileBounds.DotProduct
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.BoxTileEstimates.RationalApproximation.FilterIndicator
public import P.ResidueBoxProfiles.RampProfileBounds.TopBound
public import P.ResidueBoxProfiles.RampProfileBounds.CoeffCondition
public import P.ResidueBoxProfiles.RampProfileBounds.OnePointZMod
public import P.RationalPointApproximation.FamilyOperations.RationalPoint
public import P.ResidueBoxProfiles.RampProfileBounds.RationalPointFam
public import P.ResidueBoxProfiles.RampProfileBounds.PowBound2
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.matrixInProof_102.HPosEnvTheory_2
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

theorem fullInProof_5 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {τ' e e' : ℝ} {y : FamImpl w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : FullImpl.ArithmeticSearchHeightsCondition sc τ' y yp e) (he : e ≤ e') : FullImpl.ArithmeticSearchHeightsCondition sc τ' y yp e' :=
  fun X hX => TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ (h X hX) he fun _ _ hP E hE hτ => (hP E hE hτ).trans he

theorem coefficientNormLeTransLe_2 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (realInProof_81 : (3 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    20 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 1 := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hscImpl.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have memComplSingletonIff_3 : (27 : ℝ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ (3 : ℕ) := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) realInProof_81 3
    norm_num at this ⊢
    linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le] at memComplSingletonIff_3
  have hle : sc.T ^ ((1 / 1000 : ℝ) * ((3 : ℕ) : ℝ)) ≤ sc.T ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have he : ResidueFamilyEstimates.oneInProof sc 1 = sc.T ^ (2 / 3 : ℝ) / sc.T := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [show sc.T ^ (2 / 3 : ℝ) / sc.T = sc.T ^ (2 / 3 : ℝ) * sc.T ^ (-1 : ℝ) by
      rw [Real.rpow_neg_one, div_eq_mul_inv], ← Real.rpow_add hT0Impl]
    norm_num
  rw [he]
  exact div_le_div_of_nonneg_right (by linarith) hT0Impl.le

end ArtinLSeries.CutOutInWeightImpl.matrixInProof_102.HPosEnvTheory_2

namespace ArtinLSeries.CutOutInWeightImpl.matrixInProof_102

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl ArtinLSeries.ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2

theorem logConditionGtCore : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup Q : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q],
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 → LogCondition_3 β r sc envInProof US FixMemMvPolynomialSymplecticGroup Q →
    ∀ (labOfApply : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup (dotProductInProof h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (α : Φ × Fin (r + 1)),
      FullImpl.ArithmeticSearchHeightsCondition sc (sc.τ / sc.T) (detEqFromCols h η β r k₀ Q labOfApply α) (fun P => coreInProof_34 h η β r k₀ w sc.n (α.2 : ℕ) P)
          (11 * ResidueFamilyEstimates.oneInProof sc 6) ∧
        FamilyOperations.RationalPointInProof (detEqFromCols h η β r k₀ Q labOfApply α) (sc.G ^ 4) (sc.G ^ 30) (4 * ResidueFamilyEstimates.oneInProof sc 5) := by
  obtain ⟨cS, hS⟩ := ArtinLSeries.CutOutInWeightImpl.HPosRpowNegOneTheory.topBound_3
  refine ⟨max 1000 cS, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc FixMemMvPolynomialSymplecticGroup Q _ _ hN hR hSd labOfApply α
  have hRS := hR.mono (le_max_right 1000 cS)
  obtain ⟨realInProof_81, tendstoFilter_6, realInProof_49, hPowEqPowLePowRight, hcTImpl, hSqrtIdentity_7, h2t, hExpIdentity_6⟩ := hS hN hRS.env hRS.realInProof_8 hRS.hLe_21
  obtain ⟨hOneLeMul_3, hEnv_9, hEnv_8, xleInProof, hMulLeAlgebraicNumbers⟩ := hSd
  have hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc := hR.env.subfieldIdentity_2
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity) hscImpl.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hscImpl.1
  obtain ⟨matrixInj, hBEqFieldSimp, hMatrixInjPowBound, -, -, -⟩ := powBoundInProof_161 hscImpl
  have hValueNonneg_56 : ResidueFamilyEstimates.oneInProof sc 7 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num)
  have hValueNonneg_40 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 := Real.rpow_nonneg hT0Impl.le _
  have hPowEqPowLePowRight_4 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have hLeTransIdentity_69 : ResidueFamilyEstimates.oneInProof sc 5 ≤ ResidueFamilyEstimates.oneInProof sc 6 / 200 := le_trans (le_mul_of_one_le_left hExpIdentity_6 hPowEqPowLePowRight_4) matrixInj
  have hCastPosIdentity_8 : (0 : ℝ) < FixMemMvPolynomialSymplecticGroup := Nat.cast_pos.mpr (NeZero.pos FixMemMvPolynomialSymplecticGroup)
  have hAevalGtElim : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have hr1 : (1 : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (artinLSeriesCutOutInWeight β r)]
  have hLeTransIdentity_37 : (Q : ℝ) ≤ FixMemMvPolynomialSymplecticGroup := by
    refine le_trans ?_ hOneLeMul_3
    have h4 : (1 : ℝ) ≤ 4 ^ artinLSeriesCutOutInWeight β r := one_le_pow₀ (by norm_num)
    have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
    have h1 : (1 : ℝ) ≤ 4 ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 := by
      have := mul_le_mul h4 hr1 zero_le_one (by linarith)
      have := mul_le_mul this hExpBound_10 zero_le_one (by linarith)
      linarith
    nlinarith
  have hLogEqLogNonneg_57 : 0 ≤ Real.log FixMemMvPolynomialSymplecticGroup := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne FixMemMvPolynomialSymplecticGroup))
  have hLogEqLogLeLog_4 : Real.log FixMemMvPolynomialSymplecticGroup ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hLogEqLogLeLog_30 : Real.log Q ≤ Real.log FixMemMvPolynomialSymplecticGroup := Real.log_le_log hAevalGtElim hLeTransIdentity_37
  have hLogIdentity_3 : Real.log FixMemMvPolynomialSymplecticGroup + Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hLogLePow_12 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hTT : sc.T ≤ sc.T ^ 2 := by nlinarith
  have hPowEqBy_335 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · nlinarith
    · nlinarith [sc.valuePos_2]
  have ht0Impl : 0 < rangeIdentity_4 h β r := NNReal.coe_pos.mp (hT0Impl.trans_le tendstoFilter_6)
  have kInProof : (0 : ℝ) < artinLSeriesCutOutInWeight_2 β r := Nat.cast_pos.mpr (by have := hN.hOneLeR; unfold artinLSeriesCutOutInWeight_2; omega)
  have hMulEqMulNonneg_3 : 0 ≤ artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := mul_nonneg (by unfold artinLSeriesCutOutInWeight_3; linarith [hN.h_pos]) kInProof.le
  have htrImpl : ((rangeIdentity_4 h β r : ℝ≥0) : ℝ) = artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := Real.coe_toNNReal _ hMulEqMulNonneg_3
  have hG1Impl : (1 : ℝ) ≤ sc.G := coefficientNormInProof.trans (tendstoFilter_6.trans realInProof_49)
  have hcoordEach_2 : (4 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (4 : ℝ) ≤ 10) (le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hscImpl.1)
  have subgroupInProof_13 : (4 : ℝ) ≤ sc.G := hcoordEach_2.trans (tendstoFilter_6.trans realInProof_49)
  have hptImpl : GcdCondition onePointZMod_3 (0, 1) := by
    refine ⟨by decide, fun v => ?_⟩
    fin_cases v <;> simp [onePointZMod_3]
  have hnd : ∀ (i : Fin 3) (u : ℤ), (some (onePointZMod_3 i) : SpecAlgebraicClosureCarrier) = some u → |u| ≤ 2 := by
    intro i u hu
    obtain rfl := Option.some.inj hu
    fin_cases i <;> simp [onePointZMod_3] <;> norm_num
  have heightLeFinrank : (∀ i, (|onePointZMod_3 i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|(0 : ℤ)| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|(1 : ℤ)| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    ⟨fun i => by fin_cases i <;> simp [onePointZMod_3] <;> linarith, by simp <;> linarith, by simp <;> linarith⟩
  have hnm : (Fintype.card (Unit × Fin (artinLSeriesCutOutInWeight β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
    have hAddNeZero : (((2 * r : ℝ≥0)) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    have hi : (0 : ℝ) ≤ (((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
    linarith [hcTImpl, hAddNeZero, hi, hr]
  have hPowBound_80 : (3 : ℝ) ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10 ≤ FixMemMvPolynomialSymplecticGroup := by
    refine le_trans ?_ hOneLeMul_3
    have ltTransPolynomialIdentityLt : (3 : ℝ) ^ artinLSeriesCutOutInWeight β r ≤ 4 ^ artinLSeriesCutOutInWeight β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hp : 0 ≤ ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10 := by positivity
    have h := mul_le_mul_of_nonneg_right ltTransPolynomialIdentityLt hp
    calc (3 : ℝ) ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10
        = 3 ^ artinLSeriesCutOutInWeight β r * (((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10) := by ring
      _ ≤ 4 ^ artinLSeriesCutOutInWeight β r * (((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10) := h
      _ = 4 ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 * (Q : ℝ) := by ring
  have hceil : artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2 ≤ (artinLSeriesCutOutInWeight_6 h β r sc : ℝ) := by
    unfold artinLSeriesCutOutInWeight_6
    push_cast
    linarith [Nat.le_ceil (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2)]
  have hValuationEqBy : sc.G ^ 2 ≤ (artinLSeriesCutOutInWeight_6 h β r sc : ℝ) / ((rangeIdentity_4 h β r : ℝ≥0) : ℝ) := by
    rw [le_div_iff₀ (NNReal.coe_pos.mpr ht0Impl), htrImpl]
    linarith
  have isOfFinAddOrderInProof_5 : (artinLSeriesCutOutInWeight_6 h β r sc : ℝ) ≤ sc.G ^ 4 := by
    have hc := Nat.ceil_lt_add_one (mul_nonneg hMulEqMulNonneg_3 (sq_nonneg sc.G))
    have hMulIdentity_297 : artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r ≤ sc.G := htrImpl ▸ realInProof_49
    have h3 : artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right hMulIdentity_297 (sq_nonneg sc.G)
      exact this.trans_eq (by ring)
    have h4 : sc.G ^ 3 + 3 ≤ sc.G ^ 4 := by
      have hg3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ hG1Impl
      have idealInProof_69 : 4 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right subgroupInProof_13 (by positivity)
      have e4 : sc.G ^ 4 = sc.G * sc.G ^ 3 := by ring
      linarith
    unfold artinLSeriesCutOutInWeight_6
    push_cast
    linarith
  have ho : ∀ i : Fin 3, CoeffCondition_3 (FamImpl.smul ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => Q)
      (some (onePointZMod_3 i)) (2 * r : ℝ≥0) (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) fun b : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => labOfApply (α, b.2))))
      ((artinLSeriesCutOutInWeight_6 h β r sc : ℝ) / ((rangeIdentity_4 h β r : ℝ≥0) : ℝ)) (ResidueFamilyEstimates.oneInProof sc 5) := fun i =>
    MeasureTheoryMonoTheory.coeffCondition_4 (ShiftedCoefficientFamilies.coeffConditionFam hscImpl (some (onePointZMod_3 i)) (hnd i) (2 * r : ℝ≥0)
      ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) hcTImpl (fun b : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => labOfApply (α, b.2)) (Q' := fun _ => Q)
      (fun _ => hPowEqBy_335) (fun _ => hLogIdentity_3) hnm) hValuationEqBy
  have hIntermediateFieldIdentity_5 := ShiftedCoefficientFamilies.fullGtFam (k := 3) hscImpl injectiveInProof_13 le_rfl (by push_cast; linarith) hptImpl heightLeFinrank
    (rangeIdentity_4 h β r) tendstoFilter_6 realInProof_49 (artinLSeriesCutOutInWeight_6 h β r sc) isOfFinAddOrderInProof_5 hPowEqPowLePowRight (fun i => some (onePointZMod_3 i)) hnd
    (fun _ => (artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => hcTImpl)
    (g := fun _ b => dotProductInProof h η β r k₀ (α.2 : ℕ) (b.2 : ℕ)) (fun _ b => (labOfApply (α, b.2)).of_applyInProof)
    (fun _ b => (labOfApply (α, b.2)).le_one) hnm (Q := fun _ _ => FixMemMvPolynomialSymplecticGroup) (fun _ _ => hLogEqLogLeLog_4) (Q' := fun _ => Q)
    (fun _ b => labOfApply (α, b.2)) (fun _ _ _ => hPowBound_80) (fun _ => hPowEqBy_335) (o := ResidueFamilyEstimates.oneInProof sc 5) ho
  have rationalPoint_11 := rationalPoint_3 hscImpl injectiveInProof_13 le_rfl (by push_cast; linarith) hptImpl heightLeFinrank (rangeIdentity_4 h β r) tendstoFilter_6 realInProof_49
    (artinLSeriesCutOutInWeight_6 h β r sc) isOfFinAddOrderInProof_5 _ ho fun i => rationalPointFam hscImpl (some (onePointZMod_3 i)) (hnd i) ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹)
      (2 * r : ℝ≥0) hcTImpl (fun b : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => labOfApply (α, b.2)) (Q' := fun _ => Q) (fun _ _ => hPowBound_80)
      (fun _ => hPowEqBy_335) (fun _ => hLogEqLogLeLog_4) hnm
  have he1 := HPosEnvTheory_2.coefficientNormLeTransLe_2 hscImpl realInProof_81
  refine ⟨HPosEnvTheory_2.fullInProof_5 hIntermediateFieldIdentity_5 ?_, FamilyOperations.rationalPoint rationalPoint_11 le_rfl le_rfl ?_⟩
  · linarith
  · linarith

end ArtinLSeries.CutOutInWeightImpl.matrixInProof_102
