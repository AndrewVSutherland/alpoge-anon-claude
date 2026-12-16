module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.GaloisPrimeEstimates.ScaleParameters.SpanUniv
public import P.ResidueBoxProfiles.SqrtDistanceBounds.AddLeMatrix
public import P.ResidueBoxFamilies.FamilyClosenessBounds.LogBound2
public import P.ResidueBoxProfiles.SqrtDistanceBounds.CastAddEqV
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.SqrtBoxTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

private theorem submoduleIdentity_243 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] (c : ℝ≥0) (y : FamImpl w Γ) :
    submoduleInProof_46 (FamImpl.smul c y) = c * submoduleInProof_46 y := by
  unfold submoduleInProof_46
  split_ifs with h
  · exact valuationIdentity_3 _ _
  · simp

private theorem submoduleNonneg_7 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] (y : FamImpl w Γ) : 0 ≤ submoduleInProof_46 y := by
  unfold submoduleInProof_46
  split_ifs
  · exact valueNonneg _
  · exact le_refl _

private theorem submoduleLeRangeIoi_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ}
    [NeZero q] {a : σ → ℕ → ℝ → ℝ≥0} (ζ : ∀ x, NeZeroFamZModCellData w sc q (a x)) (hζ : ∀ x, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ x)) :
    submoduleInProof_46 (FamImpl.productSubmodules fun x => (ζ x).toFamImpl) ^ 2 ≤
      ∑ x, rangeIoi sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T := by
  have hT : (0 : ℝ) < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hR0Impl : 0 ≤ ∑ x, rangeIoi sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T :=
    add_nonneg (Finset.sum_nonneg fun x _ => valueNonneg_60 _ _ _) (div_nonneg (Nat.cast_nonneg _) hT.le)
  unfold submoduleInProof_46
  split_ifs with h
  · obtain ⟨hU, hI⟩ := (iffCardSubmoduleIndep (E := fun x o => h.choose o x)).mp h.choose_spec
    have hx : ∀ x, ((ζ x).toFamImpl.Y fun o => h.choose o x).firstMoment = 0 ∧
        IsFixedByStabilizer (fun o => h.choose o x) ((ζ x).toFamImpl.Y fun o => h.choose o x) :=
      fun x => ⟨(ζ x).toFamImpl.mean _ (hU x), (ζ x).toFamImpl.fix _ (hU x)⟩
    obtain ⟨-, hn, -⟩ := zMod_8 hI hx hx
    have hper : ∀ x, radius ((ζ x).toFamImpl.Y fun o => h.choose o x) ^ 2 ≤ rangeIoi sc.n (a x) (a x) + 1 / sc.T :=
      fun x => by
        have := (hζ x).powEqFinrank _ (hU x)
        linarith [(abs_le.mp this).2]
    show radius (boxSum Finset.univ fun x => (ζ x).toFamImpl.Y fun o => h.choose o x) ^ 2 ≤ _
    rw [hn]
    calc ∑ x, radius ((ζ x).toFamImpl.Y fun o => h.choose o x) ^ 2
        ≤ ∑ x, (rangeIoi sc.n (a x) (a x) + 1 / sc.T) := Finset.sum_le_sum fun x _ => hper x
      _ = ∑ x, rangeIoi sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  · simpa using hR0Impl

theorem ofApplySubmodule {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {q₁ elimInProof_9 : ℕ} [NeZero q₁] [NeZero elimInProof_9]
    (ζ : ∀ x : SubringOrderExponentTestData Φ β r, NeZeroFamZModCellData w sc q₁ ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η)) (hζ : ∀ x, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ x))
    (v : Fin 3) (Z : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9) (hZImpl : IsUniformLocal Z) :
    radius ((setoidInProof (some (onePointZMod_3 v)) elimInProof_9 (FamImpl.productSubmodules fun x => (ζ x).toFamImpl)).Y Z) ^ 2 ≤
      ∑ x : SubringOrderExponentTestData Φ β r, rangeIoi sc.n ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η) ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η) +
        (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) / sc.T := by
  rw [← submoduleIdentity_5 _ Z hZImpl]
  set P := FamImpl.productSubmodules fun x => (ζ x).toFamImpl with hP
  have hle : submoduleInProof_46 (setoidInProof (β := β) (some (onePointZMod_3 v)) elimInProof_9 P) ≤ submoduleInProof_46 P := by
    unfold setoidInProof
    rw [submoduleIdentity_243]
    have h1 := ShiftedCoefficientFamilies.submoduleBound_13 (q' := fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9) (some (onePointZMod_3 v)) (2 * r : ℝ≥0)
      (FamImpl.smul (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) P)
    rw [submoduleIdentity_243] at h1
    by_cases hρ : (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) = 0
    · rw [hρ, inv_zero, NNReal.coe_zero, zero_mul]
      exact submoduleNonneg_7 _
    · calc ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹ : ℝ≥0) * submoduleInProof_46 _ ≤ ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹ : ℝ≥0) * ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0) * submoduleInProof_46 P) :=
            mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
        _ = submoduleInProof_46 P := by
            rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]
  have h0 := submoduleNonneg_7 (setoidInProof (β := β) (some (onePointZMod_3 v)) elimInProof_9 P)
  calc submoduleInProof_46 (setoidInProof (some (onePointZMod_3 v)) elimInProof_9 P) ^ 2 ≤ submoduleInProof_46 P ^ 2 := pow_le_pow_left₀ h0 hle 2
    _ ≤ _ := submoduleLeRangeIoi_2 ζ hζ

def ElimNeZeroCondition : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup Q q₁ elimInProof_9 : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q] [NeZero q₁] [NeZero elimInProof_9],
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q ≤ FixMemMvPolynomialSymplecticGroup → 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * elimInProof_9 ≤ q₁ →
    sc.T ^ C * elimInProof_9 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → envInProof ≤ Real.log FixMemMvPolynomialSymplecticGroup → Real.log FixMemMvPolynomialSymplecticGroup ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log elimInProof_9 → envInProof ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η),
        ∀ (v : Fin 3) (B' : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q) (Z : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9),
          IsUniformLocal (fun o => (B' o, Z o)) →
            Real.sqrt (∑ x : SubringOrderExponentTestData Φ β r, rangeIoi sc.n ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η) ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η)) - C * ResidueFamilyEstimates.oneInProof sc 5 ≤ radius ((setoidInProof (some (onePointZMod_3 v)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_2 (B' o) (Z o)))

theorem rangeIoiNonneg_5 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ rangeIoi n a b := by
  unfold rangeIoi
  exact Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
    div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)

theorem powBoundInProof_887 {s e x : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e) (h : s - e ≤ x) :
    s ^ 2 - 2 * s * e ≤ x ^ 2 := by
  rcases le_or_gt e s with uniformPoints | uniformPoints
  · have h0 : 0 ≤ s - e := by linarith
    have h1 : (s - e) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h0 h 2
    nlinarith
  · nlinarith

theorem nLePow_3 {Θ T : ℝ} {c : ℕ} (hT : 1 ≤ T) (hc : 729 ≤ c) (hΘ : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 729 : ℝ) := by
  rcases le_or_gt Θ 1 with h1 | h1
  · exact h1.trans (Real.one_le_rpow hT (by norm_num))
  · have hPowEqPowLePowRight_69 : Θ ^ (729 : ℕ) ≤ T := (pow_le_pow_right₀ h1.le hc).trans hΘ
    have hFrameIdentity_4 : 0 ≤ Θ := by linarith
    calc Θ = (Θ ^ (729 : ℕ)) ^ (1 / 729 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hFrameIdentity_4]; norm_num
      _ ≤ T ^ (1 / 729 : ℝ) := Real.rpow_le_rpow (by positivity) hPowEqPowLePowRight_69 (by norm_num)

theorem mulLePow_57 {Θ : ℝ} {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} (hc : 729 ≤ c) (hΘ : Θ ^ c ≤ sc.T) :
    Θ * ResidueFamilyEstimates.oneInProof sc 5 ≤ ResidueFamilyEstimates.oneInProof sc 6 ^ 2 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have h1 := nLePow_3 hT hc hΘ
  unfold ResidueFamilyEstimates.oneInProof
  have e : (sc.T ^ (-((1 / 3 : ℝ) ^ 6))) ^ 2 = sc.T ^ ((1 / 729 : ℝ) + -((1 / 3 : ℝ) ^ 5)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
  rw [e, Real.rpow_add hT0Impl]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hT0Impl.le _)

def ElimNeZeroCondition_6 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup Q q₁ elimInProof_9 : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q] [NeZero q₁] [NeZero elimInProof_9],
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q ≤ FixMemMvPolynomialSymplecticGroup → 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * elimInProof_9 ≤ q₁ →
    sc.T ^ C * elimInProof_9 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → envInProof ≤ Real.log FixMemMvPolynomialSymplecticGroup → Real.log FixMemMvPolynomialSymplecticGroup ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log elimInProof_9 → envInProof ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η),
        ∀ (v : Fin 3) (B' : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q) (Z : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9),
          IsUniformLocal (fun o => (B' o, Z o)) →
            (∑ x : SubringOrderExponentTestData Φ β r, rangeIoi sc.n ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η) ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η)) - C * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ radius ((setoidInProof (some (onePointZMod_3 v)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_2 (B' o) (Z o))) ^ 2

theorem ofApplyRangeIoi {c : ℕ} {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup]
    (hR : ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0)
    (J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η)) :
    (∑ x : SubringOrderExponentTestData Φ β r, rangeIoi sc.n ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η) ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η)) ≤ Θ * (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) := by
  obtain ⟨X, Y, hXY, -⟩ := ZeroFreeHalfPlane.PrimesRightInvTheory.existsSubmoduleZMod_3 FixMemMvPolynomialSymplecticGroup FixMemMvPolynomialSymplecticGroup
  have hX : IsUniformLocal X := ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.computableGt hXY
  calc (∑ x : SubringOrderExponentTestData Φ β r, rangeIoi sc.n ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η) ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η)) ≤ ∑ _x : SubringOrderExponentTestData Φ β r, Θ :=
        Finset.sum_le_sum fun x _ => (ArtinLSeries.ResidueFamilyEstimates.ContinuousCoeContinuousOnInvTheory.logBound_81 (J x) hX).trans hR.env.hLogBound_7
    _ = Θ * (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl

theorem maxElim (h₁ : ElimNeZeroCondition) : ElimNeZeroCondition_6 := by
  obtain ⟨c₁, C₁, h₁⟩ := h₁
  set K : ℝ := 4 * |C₁| with hK
  refine ⟨max c₁ 729, max C₁ K, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc FixMemMvPolynomialSymplecticGroup Q q₁ elimInProof_9 _ _ _ _ hN hR hOneLeMul_3 hq₁ hQ hY hl₁ hl₂ wrapInProof boxAnti elimInProof_180 lamBoundCBound
    J v B' Z hU
  have hR₁ := hR.mono (le_max_left c₁ 729)
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hQ₁ : sc.T ^ C₁ * (elimInProof_9 : ℝ) ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (le_max_left _ _))
      (Nat.cast_nonneg _)) hQ
  have hA := h₁ hN hR₁ hOneLeMul_3 hq₁ hQ₁ hY hl₁ hl₂ wrapInProof boxAnti elimInProof_180 lamBoundCBound J v B' Z hU
  have hB := ofApplyRangeIoi hR J
  set N : ℝ := (∑ x : SubringOrderExponentTestData Φ β r, rangeIoi sc.n ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η) ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η)) with hXIdentity_2
  set x : ℝ := radius ((setoidInProof (some (onePointZMod_3 v)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_2 (B' o) (Z o))) with hxdef
  set M : ℝ := (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) with hM
  have hM0Impl : 0 ≤ M := Nat.cast_nonneg _
  have hFrameIdentity_4 : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.realInProof_8
  have hExpIdentity_6 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_nonneg (by linarith) _
  have hValueNonneg_40 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 ^ 2 := sq_nonneg _
  have hHasStrictFDerivAtEqCongrFderiv : Θ * ResidueFamilyEstimates.oneInProof sc 5 ≤ ResidueFamilyEstimates.oneInProof sc 6 ^ 2 :=
    mulLePow_57 (le_max_right _ _) hR.env.hPowBound_10
  have hPowEqLeTrans_6 : ResidueFamilyEstimates.oneInProof sc 5 ≤ ResidueFamilyEstimates.oneInProof sc 6 ^ 2 := by
    have := mulLePow_57 (Θ := 1) (sc := sc) (c := 729) le_rfl (by rw [one_pow]; exact coefficientNormInProof)
    simpa using this
  have inlInr : 0 ≤ N := by
    rw [hXIdentity_2]; exact Finset.sum_nonneg fun _ _ => rangeIoiNonneg_5 _ _ _
  have hs := powBoundInProof_887 (Real.sqrt_nonneg N) (mul_nonneg (abs_nonneg C₁) hExpIdentity_6)
    (le_trans (by nlinarith [le_abs_self C₁, Real.sqrt_nonneg N]) hA)
  rw [Real.sq_sqrt inlInr] at hs
  have hsN : Real.sqrt N ≤ (1 + Θ) * M := by
    rw [Real.sqrt_le_left (by positivity)]
    rcases Nat.eq_zero_or_pos (Fintype.card (SubringOrderExponentTestData Φ β r)) with h0 | h0
    · have : M = 0 := by rw [hM, h0]; simp
      rw [this] at hB ⊢; nlinarith
    · have h1 : (1 : ℝ) ≤ M := by rw [hM]; exact_mod_cast h0
      nlinarith
  have hkeyImpl : 2 * Real.sqrt N * (|C₁| * ResidueFamilyEstimates.oneInProof sc 5) ≤ K * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M := by
    have h3 : 2 * Real.sqrt N * (|C₁| * ResidueFamilyEstimates.oneInProof sc 5) ≤ 2 * ((1 + Θ) * M) * (|C₁| * ResidueFamilyEstimates.oneInProof sc 5) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (abs_nonneg _) hExpIdentity_6)
    have h4 : 2 * ((1 + Θ) * M) * (|C₁| * ResidueFamilyEstimates.oneInProof sc 5) =
        2 * |C₁| * M * (ResidueFamilyEstimates.oneInProof sc 5 + Θ * ResidueFamilyEstimates.oneInProof sc 5) := by ring
    have h5 : 2 * |C₁| * M * (ResidueFamilyEstimates.oneInProof sc 5 + Θ * ResidueFamilyEstimates.oneInProof sc 5) ≤ 2 * |C₁| * M * (2 * ResidueFamilyEstimates.oneInProof sc 6 ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6Impl : 2 * |C₁| * M * (2 * ResidueFamilyEstimates.oneInProof sc 6 ^ 2) = K * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M := by rw [hK]; ring
    linarith
  have hfin : K * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M ≤ max C₁ K * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hValueNonneg_40) hM0Impl
  linarith

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.SqrtBoxTheory
