module

public import P.ResidueBoxProfiles.RampProfileBounds.DotProduct
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RampProfileBounds.CoreMembership
public import P.ResidueBoxProfiles.RampProfileBounds.ContDiffEqFderiv
public import P.ResidueBoxProfiles.RampProfileBounds.LogConditionGtCore
public import P.ResidueBoxProfiles.RampProfileBounds.TopBound
public import P.ResidueBoxProfiles.RampProfileBounds.ZModGtUniv
public import P.BoxTileEstimates.RationalApproximation.CoreInvEqOneDiv
public import P.ResidueBoxProfiles.RampProfileBounds.FullGtCore
public import P.ResidueBoxProfiles.RampProfileBounds.PowBound2
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.matrixInProof_102.EnvRpowLeOneOfOneLeOfNonposTheory_2
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

theorem distDistBound_3 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {P : Nat.Primes} {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ}
    {x y y' : (MixedSampleSpace → σ → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F} {δ d : ℝ} (hxy : DistSubmoduleCondition δ x y)
    (hd : ∀ E, IsUniformLocal E → dist (y E) (y' E) ≤ d) : DistSubmoduleCondition (δ + 2 * d) x y' := by
  intro E E' hE
  have hy := hd E' hE.snd
  have h1 := hxy E E' hE
  have a1 : dist (x (fun ω => E ω + E' ω) ⊞₂ y' E') (x (fun ω => E ω + E' ω) ⊞₂ y E') ≤ d := by
    have := distBound (x (fun ω => E ω + E' ω)) (y' E') (x (fun ω => E ω + E' ω)) (y E')
    rw [dist_self, zero_add] at this
    exact this.trans (by rw [dist_comm]; exact hy)
  have a3 : dist (x E ⊞₂ y E') (x E ⊞₂ y' E') ≤ d := by
    have := distBound (x E) (y E') (x E) (y' E')
    rw [dist_self, zero_add] at this
    exact this.trans hy
  linarith [dist_triangle4 (x (fun ω => E ω + E' ω) ⊞₂ y' E') (x (fun ω => E ω + E' ω) ⊞₂ y E')
    (x E ⊞₂ y E') (x E ⊞₂ y' E')]

theorem fullInProof_5 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {τ' e e' : ℝ} {y : FamImpl w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : FullImpl.ArithmeticSearchHeightsCondition sc τ' y yp e) (he : e ≤ e') : FullImpl.ArithmeticSearchHeightsCondition sc τ' y yp e' :=
  fun X hX => ZeroFreeHalfPlane.TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ (h X hX) he fun _ _ hP E hE hτ => (hP E hE hτ).trans he

theorem actInProof_28 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ : ℝ} (h : Le act ξ (FamImpl.smul 1 y) δ) : Le act ξ y δ := by
  refine ⟨h.1, fun A X modInProof => ?_⟩
  have e : (FamImpl.smul 1 y).Y X = y.Y X := one_smul _ _
  have := h.2 A X modInProof
  rwa [e] at this

end ArtinLSeries.CutOutInWeightImpl.matrixInProof_102.EnvRpowLeOneOfOneLeOfNonposTheory_2

namespace ArtinLSeries.CutOutInWeightImpl.matrixInProof_102
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl ArtinLSeries.ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2

theorem distLeE : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup Q Q₂ : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q] [NeZero Q₂],
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 → LogCondition_3 β r sc envInProof US FixMemMvPolynomialSymplecticGroup Q →
    h * sc.T ^ 2 * Q₂ ≤ Q → zc ≤ Real.log Q₂ → envInProof ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ →
    ∀ (labOfApply : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup (dotProductInProof h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)))
      (J₂ : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc Q₂ ((matrixInProof_145 (β := β) h η k₀ x).of_applyInProof h η)) (α : Φ × Fin (r + 1)),
      Le zMod_2 (detEqFromCols h η β r k₀ Q labOfApply α) (FamImpl.productSubmodules fun b : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => (J₂ (α, b.2)).toNeZeroSubmoduleZModDigitsData.toFamImpl)
        (C * ResidueFamilyEstimates.oneInProof sc 6 + C * η * Real.sqrt (r * Θ * (artinLSeriesCutOutInWeight β r + 1))) := by
  obtain ⟨cS, hS⟩ := ArtinLSeries.CutOutInWeightImpl.HPosRpowNegOneTheory.topBound_3
  obtain ⟨cF, hF⟩ := coreMembership
  obtain ⟨gam_2, hadmImpl⟩ := IndicatorLeSelfPunitProdTheory.zModGeRangeIdentity
  obtain ⟨cBImpl, hB⟩ := logConditionGtCore
  refine ⟨max 1000 (max cS (max cF (max gam_2 cBImpl))), 100, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc FixMemMvPolynomialSymplecticGroup Q Q₂ _ _ _ hN hR hSd hQ₂ actInProof_36 envInProof_7 hLogLeU_2 hY labOfApply J₂ α
  have hRS := hR.mono ((le_max_left cS _).trans (le_max_right 1000 _))
  have injectiveAlgebraMap_26 := hR.mono (((le_max_left cF _).trans (le_max_right cS _)).trans (le_max_right 1000 _))
  have hRT := hR.mono ((((le_max_left gam_2 cBImpl).trans (le_max_right cF _)).trans (le_max_right cS _)).trans
    (le_max_right 1000 _))
  have hAlgebraMapMemO := hR.mono ((((le_max_right gam_2 cBImpl).trans (le_max_right cF _)).trans (le_max_right cS _)).trans
    (le_max_right 1000 _))
  obtain ⟨hIntermediateFieldIdentity_5, rationalPoint_11⟩ := hB hN hAlgebraMapMemO hSd labOfApply α
  obtain ⟨-, -, -, -, hcTImpl, hSqrtIdentity_7, -, hExpIdentity_6⟩ := hS hN hRS.env hRS.realInProof_8 hRS.hLe_21
  obtain ⟨hOneLeMul_3, -, -, xleInProof, -⟩ := hSd
  have hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc := hR.env.subfieldIdentity_2
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity) hscImpl.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hscImpl.1
  obtain ⟨matrixInj, hBEqFieldSimp, hMatrixInjPowBound, -, -, -⟩ := powBoundInProof_161 hscImpl
  have hValueNonneg_56 : ResidueFamilyEstimates.oneInProof sc 7 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num)
  have hValueNonneg_40 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 := Real.rpow_nonneg hT0Impl.le _
  have hPowEqPowLePowRight_4 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have hLeTransIdentity_69 : ResidueFamilyEstimates.oneInProof sc 5 ≤ ResidueFamilyEstimates.oneInProof sc 6 / 200 := le_trans (le_mul_of_one_le_left hExpIdentity_6 hPowEqPowLePowRight_4) matrixInj
  have hByIdentity_459 : 1 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hAevalGtElim : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have hCastPosIdentity_3 : (0 : ℝ) < Q₂ := Nat.cast_pos.mpr (NeZero.pos Q₂)
  have hr1 : (1 : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (artinLSeriesCutOutInWeight β r)]
  have hLeTransIdentity_37 : (Q : ℝ) ≤ FixMemMvPolynomialSymplecticGroup := by
    refine le_trans ?_ hOneLeMul_3
    have h4 : (1 : ℝ) ≤ 4 ^ artinLSeriesCutOutInWeight β r := one_le_pow₀ (by norm_num)
    have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
    have h1 : (1 : ℝ) ≤ 4 ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 := by
      have := mul_le_mul h4 hr1 zero_le_one (by linarith)
      have := mul_le_mul this hExpBound_10 zero_le_one (by linarith)
      linarith
    calc (Q : ℝ) = 1 * Q := (one_mul _).symm
      _ ≤ 4 ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 * Q := mul_le_mul_of_nonneg_right h1 hAevalGtElim.le
  have hLogEqLogNonneg_57 : 0 ≤ Real.log FixMemMvPolynomialSymplecticGroup := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne FixMemMvPolynomialSymplecticGroup))
  have hLogLePow_12 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.log_le_log hAevalGtElim hLeTransIdentity_37
    linarith
  have hLogIdentity_22 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := hLogLeU_2.trans hR.hUSLePow
  have hTT : sc.T ≤ sc.T ^ 2 := by
    calc sc.T = sc.T * 1 := (mul_one _).symm
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_left coefficientNormInProof hT0Impl.le
      _ = sc.T ^ 2 := (sq _).symm
  have hPowEqBy_797 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₂ := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · exact le_trans (mul_le_mul_of_nonneg_left hTT (mul_nonneg (by norm_num) hy)) hY
    · have h0 : 10 * sc.Y ^ sc.n * sc.T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hT0Impl.le
      exact h0.trans (mul_pos sc.valuePos_2 hCastPosIdentity_3).le
  have hnm : (Fintype.card (Unit × Fin (artinLSeriesCutOutInWeight β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
    have := hcTImpl
    have hi : (0 : ℝ) ≤ (((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    have hAddNeZero : ((2 * r : ℝ≥0) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    rw [hAddNeZero] at this
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
    linarith
  obtain ⟨hyS, hyR⟩ := fullGtCore hscImpl Q₂ 1 (by rw [NNReal.coe_one]; exact hPowEqPowLePowRight_4)
    (a' := fun b : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => (matrixInProof_145 (β := β) h η k₀ (α, b.2)).of_applyInProof h η)
    (fun b => (J₂ (α, b.2)).of_applyInProof) (fun b => (J₂ (α, b.2)).le_one) (fun b => J₂ (α, b.2)) hnm hPowEqBy_797
    (fun _ => hLogIdentity_22)
  have hε : 11 * ResidueFamilyEstimates.oneInProof sc 6 ≤ 1 / 10 := by linarith
  have hONonneg_2 : 0 ≤ 4 * ResidueFamilyEstimates.oneInProof sc 5 := by linarith
  have hPrimrecSuccIdentity : 4 * ResidueFamilyEstimates.oneInProof sc 5 ≤ 1 := by linarith
  have hRationalPointIdentity := FamilyOperations.rationalPoint hyR le_rfl le_rfl (show 1 / sc.T ≤ 4 * ResidueFamilyEstimates.oneInProof sc 5 by linarith)
  have hHySIdentity := EnvRpowLeOneOfOneLeOfNonposTheory_2.fullInProof_5 hyS (show ResidueFamilyEstimates.oneInProof sc 6 ≤ 11 * ResidueFamilyEstimates.oneInProof sc 6 by linarith)
  have hτ : 0 < sc.τ / sc.T := div_pos sc.valuePos_2 hT0Impl
  have tendstoAtTop_25 : sc.τ / sc.T ≤ sc.τ := div_le_self sc.valuePos_2.le coefficientNormInProof
  have hq : ∀ _ : Unit × Fin (artinLSeriesCutOutInWeight β r + 1), 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * Q₂ := fun _ => by
    rw [div_mul_eq_mul_div, le_div_iff₀ hT0Impl]
    exact hPowEqBy_797
  have hh1Impl : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hR.env.maxBound
  have hQ' : ∀ _ : Unit × Fin (artinLSeriesCutOutInWeight β r + 1), (Q₂ : ℝ) ≤ sc.τ / sc.T * Q := fun _ => by
    rw [div_mul_eq_mul_div, le_div_iff₀ hT0Impl]
    have listHeightLog : 0 < h := by linarith
    have hAlgebraMapIdentity_16 : h⁻¹ * Q ≤ sc.τ * Q := mul_le_mul_of_nonneg_right hR.env.hLe_13 hAevalGtElim.le
    have h2 : sc.T ^ 2 * Q₂ ≤ h⁻¹ * Q := by
      rw [le_inv_mul_iff₀ listHeightLog]
      linarith
    have h3 := mul_le_mul_of_nonneg_left hTT hCastPosIdentity_3.le
    linarith
  have hG1Impl : (1 : ℝ) ≤ sc.G := coefficientNormInProof.trans sc.maxBound
  have hΛ : sc.G ^ 1000 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_right₀ hG1Impl (le_max_left 1000 _)) hR.env.hPowBound_16
  have eqvInProof_54 : ∀ P : Nat.Primes, Eqv fun E : MixedSampleSpace → Unit × Fin (artinLSeriesCutOutInWeight β r + 1) → ZMod ((P : ℕ) ^ sc.n) =>
      coreInProof_34 h η β r k₀ w sc.n (α.2 : ℕ) P E := fun P =>
    HantiConstSmulTheory.zModGtUniv (w := w) P sc.n onePointZMod_3 (fun v => some (onePointZMod_3 v)) (rangeIdentity_4 h β r)
      (fun _ => (artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ b => dotProductInProof h η β r k₀ (α.2 : ℕ) (b.2 : ℕ))
      (fun _ b => (labOfApply (α, b.2)).of_applyInProof) _ (0, 1)
  have isAlgebraicInProof_148 := fun P : Nat.Primes => HantiConstSmulTheory.zModGtCore_2 (w := w) P sc.n
    (fun b : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => (matrixInProof_145 (β := β) h η k₀ (α, b.2)).of_applyInProof h η)
    (fun b => (J₂ (α, b.2)).of_applyInProof) 1 (some 0)
  have hD : sc.ω.EvalGtNcardCondition (1 / 4) fun P => DistSubmoduleCondition (ResidueFamilyEstimates.oneInProof sc 1 + 2 * (10 * η * Real.sqrt (r * Θ * (artinLSeriesCutOutInWeight β r + 1))))
      (fun E : MixedSampleSpace → Unit × Fin (artinLSeriesCutOutInWeight β r + 1) → ZMod ((P : ℕ) ^ sc.n) => coreInProof_34 h η β r k₀ w sc.n (α.2 : ℕ) P E)
      (fun E => (1 : ℝ≥0) • ShiftedCoefficientFamilies.coreInProof_5 (w := w) P sc.n
        (fun φ l => (matrixInProof_145 (β := β) h η k₀ (α, l)).of_applyInProof h η) E (some 0)) := by
    refine ZeroFreeHalfPlane.TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ (ZeroFreeHalfPlane.TotalDegreeRegularCondition.arithmeticInProof_4 _ fun P hP => ?_) (by norm_num) fun _ _ hQ => hQ
    refine EnvRpowLeOneOfOneLeOfNonposTheory_2.distDistBound_3 (hF hN injectiveAlgebraMap_26 P hP (α.2 : ℕ)).1 fun E hE => ?_
    rw [one_smul]
    exact hadmImpl hN hRT P hP (α.2 : ℕ) E hE
  have hLe := FullImpl.zMod_166 hscImpl hτ tendstoAtTop_25 hnm hq (fun _ => hLogIdentity_22) hQ' (fun _ => hLogLePow_12) hΛ hε hONonneg_2 hPrimrecSuccIdentity
    rationalPoint_11 hRationalPointIdentity eqvInProof_54 isAlgebraicInProof_148 hIntermediateFieldIdentity_5 hHySIdentity hD
  refine FamilyOperations.actInProof (EnvRpowLeOneOfOneLeOfNonposTheory_2.actInProof_28 hLe) ?_
  have hS0 : 0 ≤ η * Real.sqrt (r * Θ * (artinLSeriesCutOutInWeight β r + 1)) := mul_nonneg hN.hValuePos_2.le (Real.sqrt_nonneg _)
  linarith

end ArtinLSeries.CutOutInWeightImpl.matrixInProof_102
