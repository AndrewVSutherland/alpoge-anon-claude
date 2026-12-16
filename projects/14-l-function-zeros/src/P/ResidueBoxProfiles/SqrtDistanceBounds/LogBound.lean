module
public import P.ResidueBoxProfiles.SqrtDistanceBounds.Matrix
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.HcLeDsimpTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

theorem mulIdentity_458 (n : ℕ) (c d : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    rangeIoi n (c • a) (d • b) = (c : ℝ) * d * rangeIoi n a b := by
  unfold rangeIoi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem ofApplyIdentity_2 (c : ℝ≥0) (P : MatrixInProof) (h η : ℝ) : (c • P).of_applyInProof h η = c • P.of_applyInProof h η := by
  funext j μ
  by_cases hμ : 0 < μ <;> simp [MatrixInProof.of_applyInProof, hμ]

theorem distLeSqrt_5 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc q a) (J' : w.AtTopMeasureCondition sc q b) (c d : ℝ≥0) (hcd : c • a = d • b) {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) :
    dist (c • J.Y X) (d • J'.Y X) ≤ ((c : ℝ) + d) * Real.sqrt (100 * sc.e * sc.T) := by
  have h1 := J.rangeIoiLeMul w hX
  have h2 := J'.rangeIoiLeMul w hX
  have h3 := J.matrixLeDist_2 w J' hX
  set E := 100 * sc.e * sc.T with hE
  have hE0 : 0 ≤ E := by
    have := sc.valuePos
    have : (0 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
    positivity
  have hG : (c : ℝ) ^ 2 * rangeIoi sc.n a a + (d : ℝ) ^ 2 * rangeIoi sc.n b b -
      2 * (c * d * rangeIoi sc.n a b) = 0 := by
    have e1 : (c : ℝ) ^ 2 * rangeIoi sc.n a a = rangeIoi sc.n (c • a) (c • a) := by
      rw [mulIdentity_458]; ring
    have e2 : (d : ℝ) ^ 2 * rangeIoi sc.n b b = rangeIoi sc.n (d • b) (d • b) := by
      rw [mulIdentity_458]; ring
    have e3Impl : (c : ℝ) * d * rangeIoi sc.n a b = rangeIoi sc.n (c • a) (d • b) := by
      rw [mulIdentity_458]
    rw [e1, e2, e3Impl, hcd]
    ring
  have hd2Impl : dist (c • J.Y X) (d • J'.Y X) ^ 2 =
      (c : ℝ) ^ 2 * radius (J.Y X) ^ 2 + (d : ℝ) ^ 2 * radius (J'.Y X) ^ 2 - 2 * (c * d * conePairing (J.Y X) (J'.Y X)) := by
    have hip : conePairing (c • J.Y X) (d • J'.Y X) = c * d * conePairing (J.Y X) (J'.Y X) := by
      rw [matrixIdentity_9]
    rw [← hip]
    unfold conePairing
    rw [valuationIdentity_3, valuationIdentity_3]
    ring
  have hc0 : (0 : ℝ) ≤ c := c.2
  have hd0Impl : (0 : ℝ) ≤ d := d.2
  have hb1 := abs_le.1 h1
  have hb2 := abs_le.1 h2
  have coeffInProof_53 := abs_le.1 h3
  have hsq : dist (c • J.Y X) (d • J'.Y X) ^ 2 ≤ (((c : ℝ) + d) * Real.sqrt E) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hE0, hd2Impl]
    have k1Impl : (c : ℝ) ^ 2 * radius (J.Y X) ^ 2 ≤ (c : ℝ) ^ 2 * (rangeIoi sc.n a a + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have k2Impl : (d : ℝ) ^ 2 * radius (J'.Y X) ^ 2 ≤ (d : ℝ) ^ 2 * (rangeIoi sc.n b b + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have k3 : (c : ℝ) * d * (rangeIoi sc.n a b - E) ≤ c * d * conePairing (J.Y X) (J'.Y X) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc0 hd0Impl)
    nlinarith [hG]
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (add_nonneg hc0 hd0Impl) (Real.sqrt_nonneg _))
    (by norm_num)).1 hsq

theorem logBound_143 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ} {Q : ℕ} [NeZero Q],
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    envInProof ≤ Real.log Q → Real.log Q ≤ US →
    ∀ J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc Q ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η),
      ∃ labOfApply : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc Q ((matrixInProof_441 h η β r k₀ x).of_applyInProof h η),
        CondSuccCondition (FamImpl.smul (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl))
          (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) labOfApply)
          ((artinLSeriesCutOutInWeight_2 β r : ℝ) * ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))) := by
  refine ⟨3, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc Q _ hN hR hlo hupImpl J
  have labOfApply : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc Q ((matrixInProof_441 h η β r k₀ x).of_applyInProof h η) := fun x =>
    Classical.choice ((hR.logInProof_10 _ (matrixInProof_618 hN x)).1 Q hlo hupImpl)
  refine ⟨labOfApply, fun X hX => ?_⟩
  set ρ : ℝ≥0 := (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) with hMaxSqrtEqMax
  set ofRealIdentity : SubringOrderExponentTestData Φ β r → ℝ≥0 := fun x => ((artinLSeriesCutOutInWeight β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + (2 * r : ℝ≥0) with hcx
  have hX' : IsUniformLocal fun o (x : SubringOrderExponentTestData Φ β r) => (fun x o => X o x) x o := hX
  obtain ⟨hu, hI⟩ := iffCardSubmoduleIndep.1 hX'
  have hHahnSeriesIdentity : (FamImpl.smul ρ (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X =
      boxSum Finset.univ fun x => ρ • (J x).Y fun o => X o x := by
    show ρ • boxSum _ _ = _
    rw [IndepIsDenseTheory.spanIdentity_3]
    rfl
  have hOneIdentity_12 : (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) labOfApply).Y X = boxSum Finset.univ fun x => ofRealIdentity x • (labOfApply x).Y fun o => X o x := rfl
  rw [hHahnSeriesIdentity, hOneIdentity_12]
  have hfx : ∀ (x : SubringOrderExponentTestData Φ β r) (t : ℝ≥0) (y : w.A.M.F), IsFixedByStabilizer (fun o => X o x) y → y.firstMoment = 0 →
      IsFixedByStabilizer (fun o => X o x) (t • y) ∧ (t • y).firstMoment = 0 := fun x t y hy hm =>
    ⟨(submoduleMatrixIsClosed _).1.smul t _ hy, by rw [L2Filtration.mulIdentity_2, hm, mul_zero]⟩
  obtain ⟨hd, -, -⟩ := distIdentity_26 w.A hI (x := fun x => ρ • (J x).Y fun o => X o x)
    (x' := fun x => ofRealIdentity x • (labOfApply x).Y fun o => X o x)
    (fun x => hfx x ρ _ ((J x).fix _ (hu x)) ((J x).mean _ (hu x)))
    (fun x => hfx x (ofRealIdentity x) _ ((labOfApply x).fix _ (hu x)) ((labOfApply x).mean _ (hu x)))
  set E : ℝ := 100 * sc.e * sc.T with hE
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hE0 : 0 ≤ E := by have := sc.valuePos; positivity
  have kInProof : (0 : ℝ) ≤ ρ := ρ.2
  have hByIdentity_768 : ∀ x, (ofRealIdentity x : ℝ) ≤ ρ := by
    intro x
    have hle : ofRealIdentity x ≤ ρ := by
      rw [hcx, hMaxSqrtEqMax]
      dsimp only
      unfold artinLSeriesCutOutInWeight_2
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      gcongr
      exact_mod_cast Nat.sub_le _ _
    exact_mod_cast hle
  have submoduleZMod_127 : ∀ x, dist (ρ • (J x).Y fun o => X o x) (ofRealIdentity x • (labOfApply x).Y fun o => X o x) ≤ 2 * ρ * Real.sqrt E := by
    intro x
    have hrel : ρ • (matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η = ofRealIdentity x • (matrixInProof_441 h η β r k₀ x).of_applyInProof h η := by
      rw [← ofApplyIdentity_2, ← ofApplyIdentity_2, matrixIdentity_477 hN x]
    refine (distLeSqrt_5 (J x) (labOfApply x) ρ (ofRealIdentity x) hrel (hu x)).trans ?_
    have := hByIdentity_768 x
    have := Real.sqrt_nonneg E
    nlinarith
  have hsum : ∑ x, dist (ρ • (J x).Y fun o => X o x) (ofRealIdentity x • (labOfApply x).Y fun o => X o x) ^ 2 ≤
      (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * (2 * ρ * Real.sqrt E) ^ 2 := by
    have : ∀ x ∈ (Finset.univ : Finset (SubringOrderExponentTestData Φ β r)),
        dist (ρ • (J x).Y fun o => X o x) (ofRealIdentity x • (labOfApply x).Y fun o => X o x) ^ 2 ≤ (2 * ρ * Real.sqrt E) ^ 2 :=
      fun x _ => pow_le_pow_left₀ dist_nonneg (submoduleZMod_127 x) 2
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have he : sc.e ≤ (sc.T ^ 3)⁻¹ := by exact_mod_cast hR.env.addLeLog
  have hT0Impl : 0 < sc.T := by linarith
  have hEle : E ≤ 100 / sc.T ^ 2 := by
    rw [hE]
    have h1 : sc.e * sc.T ≤ (sc.T ^ 3)⁻¹ * sc.T := mul_le_mul_of_nonneg_right he hT0Impl.le
    have h2 : (sc.T ^ 3)⁻¹ * sc.T = 1 / sc.T ^ 2 := by field_simp
    rw [h2] at h1
    have : 100 * sc.e * sc.T = 100 * (sc.e * sc.T) := by ring
    rw [this, div_eq_mul_one_div 100]
    linarith
  have insertInProof_7 : Real.sqrt E ≤ 10 / sc.T := by
    rw [Real.sqrt_le_left (by positivity)]
    calc E ≤ 100 / sc.T ^ 2 := hEle
      _ = (10 / sc.T) ^ 2 := by ring
  set t := sc.T ^ (1 / 3 : ℝ) with ht
  have ht0Impl : 0 < t := Real.rpow_pos_of_pos hT0Impl _
  have addBound_7 : t ^ 3 = sc.T := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hLogIdentity_12 : 20 ≤ t := by
    by_contra hlt
    push Not at hlt
    have : t ^ 3 < 20 ^ 3 := pow_lt_pow_left₀ hlt ht0Impl.le (by norm_num)
    have h2 : (20 : ℝ) ^ 3 ≤ 10 ^ 5000 :=
      (show (20 : ℝ) ^ 3 ≤ 10 ^ 4 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h1 : (20 : ℝ) ^ 3 ≤ sc.T := h2.trans hR.env.subfieldIdentity_2.1
    linarith
  have hErrBound : ResidueFamilyEstimates.oneInProof sc 1 = t⁻¹ := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [ht, ← Real.rpow_neg hT0Impl.le]
    norm_num
  have hPowEqOneLeTwoPow : 2 * Real.sqrt E ≤ ResidueFamilyEstimates.oneInProof sc 1 := by
    rw [hErrBound]
    have h1 : 2 * Real.sqrt E ≤ 20 / sc.T := by
      have : (20 : ℝ) / sc.T = 2 * (10 / sc.T) := by ring
      linarith
    refine h1.trans ?_
    rw [← addBound_7, div_le_iff₀ (by positivity)]
    have e : t⁻¹ * t ^ 3 = t ^ 2 := by field_simp
    rw [e]
    nlinarith
  have hM0Impl : (0 : ℝ) ≤ Fintype.card (SubringOrderExponentTestData Φ β r) := by positivity
  have hfin : dist (boxSum Finset.univ fun x => ρ • (J x).Y fun o => X o x)
      (boxSum Finset.univ fun x => ofRealIdentity x • (labOfApply x).Y fun o => X o x) ^ 2 ≤
      ((artinLSeriesCutOutInWeight_2 β r : ℝ) * ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))) ^ 2 := by
    rw [hd]
    refine hsum.trans ?_
    have hρr : (ρ : ℝ) = artinLSeriesCutOutInWeight_2 β r := by simp [hMaxSqrtEqMax]
    have hk : (2 * ρ * Real.sqrt E) ^ 2 ≤ ((ρ : ℝ) * ResidueFamilyEstimates.oneInProof sc 1) ^ 2 := by
      have : 0 ≤ 2 * (ρ : ℝ) * Real.sqrt E := by positivity
      refine pow_le_pow_left₀ this ?_ 2
      nlinarith
    have e : ((artinLSeriesCutOutInWeight_2 β r : ℝ) * ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))) ^ 2 =
        (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * ((ρ : ℝ) * ResidueFamilyEstimates.oneInProof sc 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hM0Impl, hρr]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hk hM0Impl
  have hr0 : 0 ≤ (artinLSeriesCutOutInWeight_2 β r : ℝ) * ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by
    have : 0 ≤ ResidueFamilyEstimates.oneInProof sc 1 := by rw [hErrBound]; positivity
    positivity
  exact (pow_le_pow_iff_left₀ dist_nonneg hr0 (by norm_num)).1 hfin

end ArtinLSeries.CutOutInWeightImpl.HcLeDsimpTheory
