module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.SqrtDistanceBounds.OfApplyFam
public import P.ResidueBoxProfiles.SqrtDistanceBounds.ElimNeZeroCondition5
public import P.ResidueBoxProfiles.SqrtDistanceBounds.DistLeSqrt
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

namespace LogNegEqLogCeilZeroTheory

theorem submoduleIdentity_65 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] (c : ℝ≥0) (y : FamImpl w Γ) :
    submoduleInProof_46 (FamImpl.smul c y) = c * submoduleInProof_46 y := by
  unfold submoduleInProof_46
  split_ifs with h
  · exact valuationIdentity_3 _ _
  · simp

theorem submoduleNonneg_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] (y : FamImpl w Γ) : 0 ≤ submoduleInProof_46 y := by
  unfold submoduleInProof_46
  split_ifs
  · exact valueNonneg _
  · exact le_refl _

theorem submoduleLeRangeIoi {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ}
    [NeZero q] {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ x, w.AtTopMeasureCondition sc q (a x)) :
    submoduleInProof_46 (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl) ^ 2 ≤
      ∑ x, rangeIoi sc.n (a x) (a x) + (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) := by
  have he := sc.valuePos
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hR0Impl : 0 ≤ ∑ x, rangeIoi sc.n (a x) (a x) + (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) :=
    add_nonneg (Finset.sum_nonneg fun x _ => valueNonneg_60 _ _ _)
      (mul_nonneg (Nat.cast_nonneg _) (by positivity))
  unfold submoduleInProof_46
  split_ifs with h
  · obtain ⟨hU, hI⟩ := (iffCardSubmoduleIndep (E := fun x o => h.choose o x)).mp h.choose_spec
    have hx : ∀ x, ((J x).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y fun o => h.choose o x).firstMoment = 0 ∧
        IsFixedByStabilizer (fun o => h.choose o x) ((J x).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y fun o => h.choose o x) :=
      fun x => ⟨(J x).toNeZeroSubmoduleZModDigitsData.toFamImpl.mean _ (hU x), (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl.fix _ (hU x)⟩
    obtain ⟨-, hn, -⟩ := zMod_8 hI hx hx
    have hper : ∀ x, radius ((J x).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y fun o => h.choose o x) ^ 2 ≤
        rangeIoi sc.n (a x) (a x) + 100 * sc.e * sc.T := fun x => by
      have h2 := (abs_le.mp (PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul w (J x) (hU x))).2
      change radius ((J x).Y fun o => h.choose o x) ^ 2 ≤ _
      linarith
    show radius (boxSum Finset.univ fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y fun o => h.choose o x) ^ 2 ≤ _
    rw [hn]
    calc ∑ x, radius ((J x).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y fun o => h.choose o x) ^ 2
        ≤ ∑ x, (rangeIoi sc.n (a x) (a x) + 100 * sc.e * sc.T) := Finset.sum_le_sum fun x _ => hper x
      _ = ∑ x, rangeIoi sc.n (a x) (a x) + (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · simpa using hR0Impl

theorem setoidLeRangeIoi {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q Q : ℕ} [NeZero q] [NeZero Q] {a : SubringOrderExponentTestData Φ β r → ℕ → ℝ → ℝ≥0} (J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc q (a x))
    (v : SpecAlgebraicClosureCarrier) (X : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q) (hX : IsUniformLocal X) :
    radius ((setoidInProof v Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X) ^ 2 ≤
      ∑ x, rangeIoi sc.n (a x) (a x) + (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * (100 * sc.e * sc.T) := by
  rw [← submoduleIdentity_5 _ X hX]
  set P := FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl with hP
  have hle : submoduleInProof_46 (setoidInProof (β := β) v Q P) ≤ submoduleInProof_46 P := by
    unfold setoidInProof
    rw [submoduleIdentity_65]
    have h1 := ShiftedCoefficientFamilies.submoduleBound_13 (q' := fun _ : SubringOrderExponentTestData Φ β r => Q) v (2 * r : ℝ≥0)
      (FamImpl.smul (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) P)
    rw [submoduleIdentity_65] at h1
    by_cases hρ : (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) = 0
    · rw [hρ, inv_zero, NNReal.coe_zero, zero_mul]
      exact submoduleNonneg_2 _
    · calc ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹ : ℝ≥0) * submoduleInProof_46 _ ≤ ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹ : ℝ≥0) * ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0) * submoduleInProof_46 P) :=
            mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
        _ = submoduleInProof_46 P := by
            rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]
  calc submoduleInProof_46 (setoidInProof v Q P) ^ 2 ≤ submoduleInProof_46 P ^ 2 := pow_le_pow_left₀ (submoduleNonneg_2 _) hle 2
    _ ≤ _ := submoduleLeRangeIoi J

theorem mulLePow_131 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) : 100 * sc.e * sc.T ≤ ResidueFamilyEstimates.oneInProof sc 6 ^ 2 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have he0 := sc.valuePos
  have he : sc.e ≤ sc.T ^ (-20 : ℝ) := hscImpl.2.2
  have hsq : sc.T ^ (2 : ℝ) = sc.T * sc.T := by rw [Real.rpow_two, sq]
  have h1 : 100 * sc.e * sc.T ≤ sc.T ^ (-20 : ℝ) * sc.T ^ (2 : ℝ) := by
    rw [hsq]
    have ha : sc.e * sc.T * 100 ≤ sc.e * sc.T * sc.T := mul_le_mul_of_nonneg_left hT (by positivity)
    have hb : sc.e * (sc.T * sc.T) ≤ sc.T ^ (-20 : ℝ) * (sc.T * sc.T) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    nlinarith [ha, hb]
  have h2 : sc.T ^ (-20 : ℝ) * sc.T ^ (2 : ℝ) = sc.T ^ (-18 : ℝ) := by
    rw [← Real.rpow_add hT0Impl]; norm_num
  have h3 : ResidueFamilyEstimates.oneInProof sc 6 ^ 2 = sc.T ^ (-((1 / 3 : ℝ) ^ 6) * 2) := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  rw [h3]
  calc 100 * sc.e * sc.T ≤ sc.T ^ (-18 : ℝ) := h1.trans h2.le
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)

theorem sqrtBound_71 {sc : UltrafilterTendstoAtTopRepData} {M : ℝ} (hT : 1 ≤ sc.T) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) :
    ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt M ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
  have hT0Impl : 0 < sc.T := by linarith
  have hs : Real.sqrt M ≤ sc.T ^ (1 / 2000 : ℝ) := by
    calc Real.sqrt M ≤ Real.sqrt (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = sc.T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0Impl.le]; norm_num
  have he1 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 1 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  calc ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt M ≤ ResidueFamilyEstimates.oneInProof sc 1 * sc.T ^ (1 / 2000 : ℝ) := mul_le_mul_of_nonneg_left hs he1
    _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 2000) := by unfold ResidueFamilyEstimates.oneInProof; rw [Real.rpow_add hT0Impl]
    _ ≤ ResidueFamilyEstimates.oneInProof sc 5 := by unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

end LogNegEqLogCeilZeroTheory

def ElimNeZeroCondition_9 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup Q realInProof_114 Q₂ elimInProof_9 : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q] [NeZero realInProof_114] [NeZero Q₂] [NeZero elimInProof_9],
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q ≤ FixMemMvPolynomialSymplecticGroup → 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q₂ ≤ realInProof_114 →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h * sc.T ^ 2 * Q ≤ Q₂ →
    envInProof ≤ Real.log FixMemMvPolynomialSymplecticGroup → Real.log FixMemMvPolynomialSymplecticGroup ≤ US → envInProof ≤ Real.log realInProof_114 → Real.log realInProof_114 + 10 * Real.log sc.T ≤ US →
    ∀ J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η), ∀ J₂ : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc realInProof_114 ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η),
      ∀ (v : Fin 3) (A : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂) (B' : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q)
          (Z : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9), IsUniformLocal (fun o => (A o, (B' o, Z o))) →
          radius ((setoidInProof (some (onePointZMod_3 v)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_2 (B' o) (Z o))) ^ 2 ≤ radius ((setoidInProof (some (onePointZMod_3 v)) Q₂ (FamImpl.productSubmodules fun x => (J₂ x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y A) ^ 2 + C * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ)

theorem filterLeDist_2 : ElimNeZeroCondition_9 := by
  obtain ⟨c₁, hK⟩ := HcLeDsimpTheory.logBound_143
  refine ⟨max c₁ 729, 9, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc FixMemMvPolynomialSymplecticGroup Q realInProof_114 Q₂ elimInProof_9 _ _ _ _ _ hN hR hOneLeMul_3 elimInProof_179 hY hQ₂ hl₁ hl₂ wrapInProof boxAnti
    J J₂ v A B' Z hU
  have hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc := hR.env.subfieldIdentity_2
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hM0Impl : (0 : ℝ) ≤ (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) := Nat.cast_nonneg _
  have hValueNonneg_40 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 ^ 2 := sq_nonneg _
  have hBZ : IsUniformLocal fun o => (B' o, Z o) := FamilyOperations.comapGt FamilyOperations.toFunInvFunMap _ hU
  have hX : IsUniformLocal fun o => zMod_2 (B' o) (Z o) := by
    have h0 := addGt_25 (q := fun _ : SubringOrderExponentTestData Φ β r => Q) hBZ (fun d α => ((d α).val : ZMod Q))
    exact h0
  have hupImpl := LogNegEqLogCeilZeroTheory.setoidLeRangeIoi J (some (onePointZMod_3 v)) _ hX
  have hMulLeMulOfNonnegLeftIdentity_47 := mul_le_mul_of_nonneg_left (LogNegEqLogCeilZeroTheory.mulLePow_131 hscImpl) hM0Impl
  have hG0Impl : 0 ≤ ∑ x : SubringOrderExponentTestData Φ β r, rangeIoi sc.n ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η)
      ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η) := Finset.sum_nonneg fun _ _ => valueNonneg_60 _ _ _
  suffices hlowImpl : ∑ x : SubringOrderExponentTestData Φ β r, rangeIoi sc.n ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η)
      ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η) ≤
      radius ((setoidInProof (some (onePointZMod_3 v)) Q₂ (FamImpl.productSubmodules fun x => (J₂ x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y A) ^ 2 +
        8 * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) by
    have h9Impl : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 =
        ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) := mul_comm _ _
    nlinarith [hupImpl, hMulLeMulOfNonnegLeftIdentity_47, hlowImpl, h9Impl]
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  · have hE : ∑ x : SubringOrderExponentTestData Φ β r, rangeIoi sc.n ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η)
        ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η) = 0 := by
      rw [Finset.univ_eq_empty, Finset.sum_empty]
    rw [hE]
    positivity
  have algebraMapInProof_148 : (1 : ℝ) ≤ artinLSeriesCutOutInWeight_2 β r := by
    have h1 := SqrtBoxTheory.oneBound_111 hN
    unfold artinLSeriesCutOutInWeight_2
    exact_mod_cast le_trans h1 (Nat.le_add_right _ _)
  have hR₁ := hR.mono (le_max_left c₁ 729)
  have hLogNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  obtain ⟨labOfApply, valuationAlgebraMap_5⟩ := hK hN hR₁ wrapInProof (by linarith) J₂
  have hh1Impl : 1 ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hR.env.maxBound
  have hT2Impl : 1 ≤ sc.T ^ 2 := one_le_pow₀ coefficientNormInProof
  have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hhT : 1 ≤ h * sc.T ^ 2 := one_le_mul_of_one_le_of_one_le hh1Impl hT2Impl
  have hAddBound_19 : (Q : ℝ) ≤ Q₂ := by nlinarith [mul_le_mul_of_nonneg_right hhT hAevalGtElim]
  have hAlgebraMapIdentity_16 : sc.τ * Q ≤ sc.τ * Q₂ := mul_le_mul_of_nonneg_left hAddBound_19 sc.valuePos_2.le
  have hCardEqGcongr_2 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₂ := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hSqrtBound_2 | hSqrtBound_2
    · have hTT : sc.T ≤ sc.T ^ 2 := by nlinarith
      have : 10 * sc.Y ^ sc.n * sc.T ≤ 10   * sc.Y ^ sc.n * sc.T ^ 2 :=
        mul_le_mul_of_nonneg_left hTT (by positivity)
      linarith
    · have h1 : 10 * sc.Y ^ sc.n * sc.T < 0 := by nlinarith
      have h2 : 0 ≤ sc.τ * Q₂ := mul_nonneg sc.valuePos_2.le (Nat.cast_nonneg _)
      linarith
  have hLogLePow_20 : Real.log realInProof_114 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [hR.hUSLePow]
  have hA : IsUniformLocal A := FamilyOperations.comapGt FamilyOperations.toFunInvFunMap_2 _ hU
  have hl := SqrtBoxTheory.ofApplyFam hN hscImpl hR.env.hCardLePow J₂ labOfApply valuationAlgebraMap_5 elimInProof_179 hCardEqGcongr_2 hLogLePow_20 v A hA
  have kInProof : (artinLSeriesCutOutInWeight_2 β r : ℝ) ≠ 0 := by positivity
  have hδ : (artinLSeriesCutOutInWeight_2 β r : ℝ) * ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) / (artinLSeriesCutOutInWeight_2 β r : ℝ) =
      ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by field_simp
  have depInProof_131 := LogNegEqLogCeilZeroTheory.sqrtBound_71 coefficientNormInProof hR.env.hCardLePow
  have hExpIdentity_6 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  have hDivLeSelfIdentity_4 : ResidueFamilyEstimates.oneInProof sc 5 / (artinLSeriesCutOutInWeight_2 β r : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 5 := div_le_self hExpIdentity_6 algebraMapInProof_148
  rw [hδ] at hl
  set G : ℝ := ∑ x : SubringOrderExponentTestData Φ β r, rangeIoi sc.n ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η)
      ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η) with hGdef
  set M : ℝ := (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) with hMdefImpl
  set x₂ : ℝ := radius ((setoidInProof (some (onePointZMod_3 v)) Q₂ (FamImpl.productSubmodules fun x => (J₂ x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y A) with hx₂
  have ha : Real.sqrt G - 2 * ResidueFamilyEstimates.oneInProof sc 5 ≤ x₂ := by linarith
  have hs := SqrtBoxTheory.powBoundInProof_887 (Real.sqrt_nonneg G) (by positivity) ha
  rw [Real.sq_sqrt hG0Impl] at hs
  have hB : G ≤ Θ * M := SqrtBoxTheory.ofApplyRangeIoi hR J
  have hFrameIdentity_4 : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.realInProof_8
  have hM1 : (1 : ℝ) ≤ M := by
    rw [hMdefImpl]
    exact_mod_cast Fintype.card_pos
  have hsN : Real.sqrt G ≤ (1 + Θ) * M := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hHasStrictFDerivAtEqCongrFderiv : Θ * ResidueFamilyEstimates.oneInProof sc 5 ≤ ResidueFamilyEstimates.oneInProof sc 6 ^ 2 :=
    SqrtBoxTheory.mulLePow_57 (le_max_right _ _) hR.env.hPowBound_10
  have hPowEqLeTrans_6 : ResidueFamilyEstimates.oneInProof sc 5 ≤ ResidueFamilyEstimates.oneInProof sc 6 ^ 2 := by
    have := SqrtBoxTheory.mulLePow_57 (Θ := 1) (sc := sc) (c := 729) le_rfl (by rw [one_pow]; exact coefficientNormInProof)
    simpa using this
  have hkeyImpl : 2 * Real.sqrt G * (2 * ResidueFamilyEstimates.oneInProof sc 5) ≤ 8 * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M := by
    have h3 : 2 * Real.sqrt G * (2 * ResidueFamilyEstimates.oneInProof sc 5) ≤ 2 * ((1 + Θ) * M) * (2 * ResidueFamilyEstimates.oneInProof sc 5) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 : 2 * ((1 + Θ) * M) * (2 * ResidueFamilyEstimates.oneInProof sc 5) = 4 * M * (ResidueFamilyEstimates.oneInProof sc 5 + Θ * ResidueFamilyEstimates.oneInProof sc 5) := by ring
    have h5 : 4 * M * (ResidueFamilyEstimates.oneInProof sc 5 + Θ * ResidueFamilyEstimates.oneInProof sc 5) ≤ 4 * M * (2 * ResidueFamilyEstimates.oneInProof sc 6 ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6Impl : 4 * M * (2 * ResidueFamilyEstimates.oneInProof sc 6 ^ 2) = 8 * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M := by ring
    linarith
  linarith

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2
