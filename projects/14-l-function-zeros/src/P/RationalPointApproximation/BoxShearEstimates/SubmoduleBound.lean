module

public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt
public import P.RationalPointApproximation.BoxShearEstimates.ResLeSum
public import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeDist
public import P.GaloisPrimeEstimates.ScaleParameters.NegLeNegTransLt2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.MeasureTheoryBigOperatorsTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem logInProof_56 (ω : TotalDegreeRegularCondition) {x y : w.A.M.F} {R R' B B' e e' S : ℝ} (hS : 100 ≤ S) (hR : R ≤ S)
    (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) (hx : w.IsHomogeneousSubalgebraCondition x R B e)
    (hy : w.IsHomogeneousSubalgebraCondition y R' B' e') :
    w.IsHomogeneousSubalgebraCondition (x ⊞₂ y) (R + R' + 1 / S) (B + B' + 10 ^ 4 * (R + R' + 1) * Real.log S) (e + e' + 1 / S) := by
  obtain ⟨u, hu, hdu⟩ := hx
  obtain ⟨v, hvImpl, hRangeNotMem⟩ := hy
  have hS0 : 0 < S := by linarith
  obtain ⟨z, hz, hDistStrictBound, -⟩ := isRatLeDist w.bGt ω hS le_rfl (by rw [div_le_one hS0]; linarith)
    hR hR' hB hB' hΛ hu hvImpl
  refine ⟨z, hz, ?_⟩
  calc dist z (x ⊞₂ y) ≤ dist z (u ⊞₂ v) + dist (u ⊞₂ v) (x ⊞₂ y) := dist_triangle _ _ _
    _ ≤ 1 / S + (dist u x + dist v y) := add_le_add hDistStrictBound (distBound _ _ _ _)
    _ ≤ e + e' + 1 / S := by linarith

private theorem powBoundInProof_674 {T : ℝ} (hT : 100 ≤ T) : toFunToLex (2 * (3 * (T ^ 4)⁻¹)) T ≤ T⁻¹ / 2 := by
  have hT0Impl : 0 < T := by linarith
  unfold toFunToLex
  have r : (2 * (3 * (T ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (T ^ 3)⁻¹ := by
    rw [show 2 * (3 * (T ^ 4)⁻¹) = 6 * (T ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast T 4, ← Real.rpow_mul hT0Impl.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have e3Impl : 2 * (3 * (T ^ 4)⁻¹) * T = 6 * (T ^ 3)⁻¹ := by field_simp; ring
  have e4 : (T⁻¹ / 2) ^ 2 = (T ^ 3)⁻¹ * (T / 4) := by field_simp; ring
  rw [e3Impl, e4]
  have h3 : 0 < (T ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ T / 4 by linarith) h3.le
  linarith

theorem submoduleBound_57 {sc : UltrafilterTendstoAtTopRepData} (he : sc.e ≤ (sc.T ^ 2)⁻¹) {tgtInProof mvPolynomialInProof_1060 : ℕ} [NeZero tgtInProof] [NeZero mvPolynomialInProof_1060]
    {a c : ℕ → ℝ → ℝ≥0} (submoduleSubmoduleZMod : w.AtTopMeasureCondition sc tgtInProof a) (Jy : w.AtTopMeasureCondition sc mvPolynomialInProof_1060 c) {B : MixedSampleSpace → ZMod tgtInProof} {V : MixedSampleSpace → ZMod mvPolynomialInProof_1060}
    (hB : IsUniformLocal B) (hV : IsUniformLocal V) :
    sc.ω.EvalGtNcardCondition (3 / sc.T) fun P =>
      ∀ E F : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal E → IsUniformLocal F →
        eventProbability (fun o => E o ≠ submoduleInProof_2 _ (lieLeNorm B) o) ≤ 3 * (sc.T ^ 4)⁻¹ →
        eventProbability (fun o => F o ≠ submoduleInProof_2 _ (lieLeNorm V) o) ≤ 3 * (sc.T ^ 4)⁻¹ →
        dist (w.A.reduceFiltration P (submoduleSubmoduleZMod.Y B ⊞₂ Jy.Y V)) (w.coneImpl P sc.n a E ⊞₂ w.coneImpl P sc.n c F) ≤ 5 / sc.T := by
  classical
  have hT := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have he0 := sc.valuePos
  have hG : sc.T ≤ sc.G := sc.maxBound
  have hTi : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have hInvPosIdentity : 0 < sc.T⁻¹ := by positivity
  have he1 : sc.e ≤ sc.T⁻¹ / 100 := by
    have : (sc.T ^ 2)⁻¹ = sc.T⁻¹ * sc.T⁻¹ := by rw [sq, mul_inv]
    rw [this] at he
    nlinarith
  have hτ' : sc.τ ≤ 3 * (sc.T ^ 4)⁻¹ := by
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h1 : sc.e / sc.T ≤ sc.T⁻¹ := by
      rw [div_le_iff₀ hT0Impl]
      have : sc.T⁻¹ * sc.T = 1 := inv_mul_cancel₀ hT0Impl.ne'
      nlinarith
    have h2 := pow_le_pow_left₀ h0 h1 4
    have h3 : (0 : ℝ) ≤ (sc.T ^ 4)⁻¹ := by positivity
    rw [← inv_pow] at h3 ⊢
    linarith [sc.hPowBound_2]
  have hτ2 : 2 * (3 * (sc.T ^ 4)⁻¹) ≤ 1 := by
    have : (sc.T ^ 4)⁻¹ ≤ sc.T⁻¹ := by
      rw [← inv_pow]; exact pow_le_of_le_one hInvPosIdentity.le (by linarith) (by norm_num)
    linarith
  have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
  have hPY : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
    pow_le_pow_left₀ (hP0 P hP).le (sc.existsComputableEffectiveCase P hP).2 _
  have hq : ∀ (Q : ℕ) [NeZero Q], 10 * sc.Y ^ sc.n ≤ sc.τ * Q →
      ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / Q ≤ sc.τ := by
    intro Q _ hQ P hP
    have hAevalGtElim : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    rw [div_le_iff₀ hAevalGtElim]
    have := hPY P hP
    have : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by have := hP0 P hP; positivity
    linarith
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.existsComputableEffectiveCase P hP).2
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ sc.T := sc.hLogLeT
  obtain ⟨hOfApplyLeOne_3, hOfApplyLeOne_4⟩ := PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.negLeNegTransLt w submoduleSubmoduleZMod.toNeZeroSubmoduleZModDigitsData submoduleSubmoduleZMod.of_applyInProof submoduleSubmoduleZMod.le_one hτ' hτ2 (hq tgtInProof submoduleSubmoduleZMod.hat) hh
  obtain ⟨hOfApplyLeOne, hOfApplyLeOne_2⟩ := PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.negLeNegTransLt w Jy.toNeZeroSubmoduleZModDigitsData Jy.of_applyInProof Jy.le_one hτ' hτ2 (hq mvPolynomialInProof_1060 Jy.hat) hh
  have isIntegralInProof_183 := hOfApplyLeOne_3.names B hB
  have indepInProof_45 := hOfApplyLeOne.names V hV
  rw [hOfApplyLeOne_4] at isIntegralInProof_183
  rw [hOfApplyLeOne_2] at indepInProof_45
  obtain ⟨yx, hyx, hdx⟩ := submoduleSubmoduleZMod.approx B hB
  obtain ⟨matrixInProof_43, hyyImpl, hdy⟩ := Jy.approx V hV
  set S := sc.G * sc.T ^ 2 with hSdef
  have hT2Impl : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith
  have hG0Impl : 0 ≤ sc.G := by linarith
  have hGT : sc.G * (100 * sc.T) ≤ S := mul_le_mul_of_nonneg_left hT2Impl hG0Impl
  have hS1 : 100 * sc.T ≤ S := by nlinarith
  have hS : 100 ≤ S := by nlinarith
  have hS0 : 0 < S := by linarith
  have hBallMembership_3 : sc.G ≤ S := by nlinarith
  have hΛ : S ^ 10 ≤ sc.ω.Λ := by
    have h1 : S ≤ sc.G / sc.e := by
      rw [le_div_iff₀ he0, hSdef]
      have : sc.e * sc.T ^ 2 ≤ 1 := by
        have h := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 2)
        rwa [inv_mul_cancel₀ (by positivity)] at h
      nlinarith
    have h2 : S ^ 10 ≤ (sc.G / sc.e) ^ 10 := pow_le_pow_left₀ hS0.le h1 10
    have h3 : (sc.G / sc.e) ^ 10 ≤ (sc.G / sc.e) ^ 20 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith [sc.hPowBound]
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  obtain ⟨z, -, hz, hDepGtIdentity⟩ := isRatLeDist w.bGt sc.ω hS le_rfl hδ1 hBallMembership_3 hBallMembership_3 hBallMembership_3 hBallMembership_3 hΛ hyx hyyImpl
  have hδ : 1 / S ≤ sc.T⁻¹ / 100 := by
    rw [div_le_iff₀ hS0]
    have : sc.T⁻¹ * sc.T = 1 := inv_mul_cancel₀ hT0Impl.ne'
    nlinarith
  have hk := powBoundInProof_674 hT
  have hallImpl := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω isIntegralInProof_183 indepInProof_45) hDepGtIdentity
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hallImpl ?_ ?_
  · rw [show (3 : ℝ) / sc.T = 3 * sc.T⁻¹ from div_eq_mul_inv _ _]; linarith
  rintro P - ⟨⟨hx, hy⟩, hz1Impl, -⟩ E F hE hF hMaxEqBy hFNotMemP
  have hxE := hx E ⟨hE, hMaxEqBy⟩
  have nonnegativeGt := hy F ⟨hF, hFNotMemP⟩
  have d1 : dist (w.A.reduceFiltration P (submoduleSubmoduleZMod.Y B ⊞₂ Jy.Y V)) (w.A.reduceFiltration P z) ≤ sc.e + sc.e + 1 / S := by
    refine (w.distBound_9 P _ _).trans ?_
    calc dist (submoduleSubmoduleZMod.Y B ⊞₂ Jy.Y V) z ≤ dist (submoduleSubmoduleZMod.Y B ⊞₂ Jy.Y V) (yx ⊞₂ matrixInProof_43) + dist (yx ⊞₂ matrixInProof_43) z :=
          dist_triangle _ _ _
      _ ≤ (dist (submoduleSubmoduleZMod.Y B) yx + dist (Jy.Y V) matrixInProof_43) + 1 / S := by
          refine add_le_add (distBound _ _ _ _) ?_
          rw [dist_comm]; exact hz
      _ ≤ sc.e + sc.e + 1 / S := by rw [dist_comm (submoduleSubmoduleZMod.Y B), dist_comm (Jy.Y V)]; linarith
  have d3 : dist (w.A.reduceFiltration P yx ⊞₂ w.A.reduceFiltration P matrixInProof_43) (w.A.reduceFiltration P (submoduleSubmoduleZMod.Y B) ⊞₂ w.A.reduceFiltration P (Jy.Y V)) ≤
      sc.e + sc.e :=
    (distBound _ _ _ _).trans (add_le_add ((w.distBound_9 P _ _).trans hdx) ((w.distBound_9 P _ _).trans hdy))
  have mulLePow : dist (w.A.reduceFiltration P (submoduleSubmoduleZMod.Y B) ⊞₂ w.A.reduceFiltration P (Jy.Y V)) (w.coneImpl P sc.n a E ⊞₂ w.coneImpl P sc.n c F) ≤
      (sc.e + 4 * toFunToLex (2 * (3 * (sc.T ^ 4)⁻¹)) sc.T) + (sc.e + 4 * toFunToLex (2 * (3 * (sc.T ^ 4)⁻¹)) sc.T) :=
    (distBound _ _ _ _).trans (add_le_add hxE nonnegativeGt)
  have d := dist_triangle4 (w.A.reduceFiltration P (submoduleSubmoduleZMod.Y B ⊞₂ Jy.Y V)) (w.A.reduceFiltration P z)
    (w.A.reduceFiltration P yx ⊞₂ w.A.reduceFiltration P matrixInProof_43) (w.coneImpl P sc.n a E ⊞₂ w.coneImpl P sc.n c F)
  have hDistTriangleIdentity_2 := dist_triangle (w.A.reduceFiltration P yx ⊞₂ w.A.reduceFiltration P matrixInProof_43)
    (w.A.reduceFiltration P (submoduleSubmoduleZMod.Y B) ⊞₂ w.A.reduceFiltration P (Jy.Y V)) (w.coneImpl P sc.n a E ⊞₂ w.coneImpl P sc.n c F)
  rw [show (5 : ℝ) / sc.T = 5 * sc.T⁻¹ from div_eq_mul_inv _ _]
  linarith

end ArtinLSeries.BoxShearEstimates.MeasureTheoryBigOperatorsTheory_2
