module
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.ResidueConePoints.PrimewiseSpans.InlIdentity
public import P.ResidueConePoints.PrimewiseSpans.DistEqCone
public import P.GaloisPrimeEstimates.ParameterInequalities.DistLeMul
public import P.GaloisPrimeEstimates.ParameterInequalities.SqrtLog
import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity
import P.RationalPointApproximation.BoxShearEstimates.InjectiveGtMatrix
import P.ResidueGeometry.UnipotentAveraging.DistBound
import P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem polynomialIdentityEqRes_6 (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (y : w.W.M.F) :
    w.polynomialIdentity P y = (w.res (w.pairNode P hP)).resInProof y := by
  unfold PairMemDomUpperData.polynomialIdentity
  rw [dif_pos hP]
  rfl

private theorem polynomialIdentityIdentity_26 (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (A : ℝ≥0) (y : w.W.M.F) :
    w.polynomialIdentity P (y.truncate A) = (w.polynomialIdentity P y).truncate A := by
  rw [polynomialIdentityEqRes_6 w hP, polynomialIdentityEqRes_6 w hP]
  exact DepSubalgebraEndDegreeDepData.resIdentity_10 _ A y

private theorem polynomialIdentityIdentity_33 (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (y : w.W.M.F) :
    w.polynomialIdentity P y.shiftByNegFirstMoment = (w.polynomialIdentity P y).shiftByNegFirstMoment := by
  rw [polynomialIdentityEqRes_6 w hP, polynomialIdentityEqRes_6 w hP]
  exact DepSubalgebraEndDegreeDepData.resIdentity_6 _ y

private theorem polynomialIdentityIdentity_29 (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (y : w.W.M.F) :
    (w.polynomialIdentity P y).firstMoment = y.firstMoment ∧ radius (w.polynomialIdentity P y) = radius y := by
  rw [polynomialIdentityEqRes_6 w hP]
  exact SubmoduleMaskElimMaskData.resIdentity_2 w.toSubmoduleMaskElimMaskData (w.pairNode P hP) y

theorem addBound_168 (w : PairMemDomUpperData L) {P : Nat.Primes} {n : ℕ} {τ₁ τ₂ : ℝ} {E E' : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)}
    {V : σ → MixedSampleSpace → 𝓞 L} (hE : w.SubmoduleCondition_2 P n τ₁ E V) (hEImpl : w.SubmoduleCondition_2 P n τ₂ E' V) (α : σ) :
    eventProbability (fun o => E α o ≠ E' α o) ≤ τ₁ + τ₂ := by
  have h := ENNRealIsDenseTheory.addBound_10 (hE.2 α) (hEImpl.2 α)
  refine le_trans (ENNRealIsDenseTheory.measureRealMonoSubmoduleLe fun o ho => ?_) h
  by_contra hc
  push_neg at hc
  exact ho (hc.1.trans hc.2.symm)

theorem PairMemDomUpperData.sqrtLog_3 (w : PairMemDomUpperData L) {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → MixedSampleSpace → 𝓞 L} (ht : w.lamInProof ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) {ν : ℝ} (hν : 1 ≤ ν) (hPowBound_82 : ν ≤ S ^ 2)
    (sqrtLog_7 : ∀ P ∈ ω.S, ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), (IsUniformLocal fun o α => E α o) →
      radius (w.derivationInProof.lNeCard P n (a P) E) ≤ ν)
    (E : (P : Nat.Primes) → σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.SubmoduleCondition_2 P n (4 * rankLeMinpoly S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ S + 1) (hgeImpl : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (aevalInProof_80 : ω.EvalGtNcardCondition (S⁻¹ ^ 9) fun P => dist (w.polynomialIdentity P y) (w.derivationInProof.lNeCard P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.PrimesIsRatCondition ω S n a V (20 * ν * Real.sqrt (1 + Real.log (ν * S)) + (e * (1 + 1 / S) + 1 / S)) B (e + 1 / S) := by
  classical
  obtain ⟨⟨hS, -, -, -⟩, hIn, -⟩ := hreg
  have hS0 : 0 < S := by linarith
  obtain ⟨-, hcard, htP⟩ := ht
  have h7 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := ω.naturalInProof
  have hA0Impl : 0 ≤ 20 * ν * Real.sqrt (1 + Real.log (ν * S)) := by positivity
  have hAle : 20 * ν * Real.sqrt (1 + Real.log (ν * S)) ≤ S ^ 3 - 2 * S ^ 2 := sqrtLePow_2 hS hν hPowBound_82
  have htail : ∀ P ∈ ω.S, ∀ E' : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), (IsUniformLocal fun o α => E' α o) →
      dist (w.derivationInProof.lNeCard P n (a P) E') ((w.derivationInProof.lNeCard P n (a P) E').truncate (20 * ν * Real.sqrt (1 + Real.log (ν * S))).toNNReal) ≤
        1 / (3 * S) := fun P hP E' hEImpl =>
    distLeMul_20 (fun k => w.derivationInProof.integrableLeDoubleFactorial_2 P (h7 P hP) (htP P hP).1 hEImpl k) hS hν hPowBound_82 (sqrtLog_7 P hP E' hEImpl)
  generalize hAEqAdd : 20 * ν * Real.sqrt (1 + Real.log (ν * S)) = A at hA0Impl hAle htail ⊢
  have ha0 : ((A.toNNReal : ℝ≥0) : ℝ) = A := Real.coe_toNNReal _ hA0Impl
  have he0 : 0 ≤ e := le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hg P)) hgeImpl
  have hInvPosIdentity_3 : 0 < S⁻¹ := inv_pos.2 hS0
  have hLeSupRightIdentity : S⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have hsS : S⁻¹ * S = 1 := inv_mul_cancel₀ hS0.ne'
  have hMatrixEqLeRfl : 1 / S = S⁻¹ := one_div S
  have hMulEqOneDiv : 1 / (3 * S) = S⁻¹ / 3 := by rw [one_div, mul_inv]; ring
  have spanUniv_33 : ∀ P ∈ ω.S, ∀ E' : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), (IsUniformLocal fun o α => E' α o) →
      (w.derivationInProof.lNeCard P n (a P) E').firstMoment = 0 := fun P hP E' hEImpl => w.derivationInProof.valueEqZero_71 P (h7 P hP) (htP P hP).1 hEImpl
  have hSupIdentity : ∀ P ∈ ω.S, ∀ E' : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), (IsUniformLocal fun o α => E' α o) →
      dist ((w.polynomialIdentity P y).truncate A.toNNReal) (w.derivationInProof.lNeCard P n (a P) E') ≤
        dist (w.polynomialIdentity P y) (w.derivationInProof.lNeCard P n (a P) E') + 1 / (3 * S) := by
    intro P hP E' hEImpl
    have h1 : dist ((w.polynomialIdentity P y).truncate A.toNNReal) ((w.derivationInProof.lNeCard P n (a P) E').truncate A.toNNReal) ≤
        dist (w.polynomialIdentity P y) (w.derivationInProof.lNeCard P n (a P) E') := by
      simpa using (L2Filtration.lipschitzWithGtLam A.toNNReal).dist_le_mul (w.polynomialIdentity P y) (w.derivationInProof.lNeCard P n (a P) E')
    have h2 := htail P hP E' hEImpl
    rw [dist_comm] at h2
    exact (dist_triangle _ ((w.derivationInProof.lNeCard P n (a P) E').truncate A.toNNReal) _).trans (add_le_add h1 h2)
  have hPowLeX : S⁻¹ ^ 9 ≤ S⁻¹ / 2 := by
    have h8Impl : S⁻¹ ^ 8 ≤ 1 / 2 :=
      le_trans (pow_le_of_le_one hInvPosIdentity_3.le (by linarith) (by norm_num)) (by linarith)
    calc S⁻¹ ^ 9 = S⁻¹ ^ 8 * S⁻¹ := pow_succ _ _
      _ ≤ 1 / 2 * S⁻¹ := by gcongr
      _ = S⁻¹ / 2 := by ring
  have hε : S⁻¹ ^ 9 < 1 := by linarith
  obtain ⟨P0, hP0, hAevalGtElim, hg0⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.sumBound_12 ω aevalInProof_80 hε g hg hgeImpl
  have hDivNeZeroDistinct : g P0 ≤ e * (1 + 1 / S) := by
    refine hg0.trans ?_
    rw [div_le_iff₀ (by linarith), hMatrixEqLeRfl]
    have k1Impl : e * S⁻¹ ^ 9 ≤ e * (S⁻¹ / 2) := mul_le_mul_of_nonneg_left hPowLeX he0
    have k2Impl : e * S⁻¹ * S⁻¹ ^ 9 ≤ e * S⁻¹ * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg he0 hInvPosIdentity_3.le)
    have : e * (1 + S⁻¹) * (1 - S⁻¹ ^ 9) = e + e * S⁻¹ - e * S⁻¹ ^ 9 - e * S⁻¹ * S⁻¹ ^ 9 := by ring
    rw [this]; linarith
  have hToNNRealEqBy_3 : |(y.truncate A.toNNReal).firstMoment| ≤ e * (1 + 1 / S) + 1 / S := by
    have hToNNReal_3 : IsUniformLocal fun o α => E P0 α o := (hE P0 hP0).1
    have h1 := (ArithmeticProofFramework.ResidueGeometry.distBound_2 (MatrixTranslateIsSymmPhaseCases.matrixIdentity_7 _) ((w.polynomialIdentity P0 y).truncate A.toNNReal)
      (spanUniv_33 P0 hP0 (E P0) hToNNReal_3)).2
    have hm : ((w.polynomialIdentity P0 y).truncate A.toNNReal).firstMoment = (y.truncate A.toNNReal).firstMoment := by
      rw [← polynomialIdentityIdentity_26 w (hIn hP0), (polynomialIdentityIdentity_29 w (hIn hP0) _).1]
    rw [hm] at h1
    have h2 := hSupIdentity P0 hP0 (E P0) hToNNReal_3
    have hs2Impl : S⁻¹ ^ 2 + 1 / (3 * S) ≤ 1 / S := by rw [hMulEqOneDiv, hMatrixEqLeRfl]; nlinarith
    linarith [hAevalGtElim]
  have hyr : w.IsRat (y.truncate A.toNNReal).shiftByNegFirstMoment (A + (e * (1 + 1 / S) + 1 / S)) B := by
    refine (hy.inlConditionLeDist A.toNNReal).mono ?_ le_rfl
    rw [ha0]; linarith [hToNNRealEqBy_3]
  have houseCoeff : A + (e * (1 + 1 / S) + 1 / S) ≤ S ^ 3 := by
    have h1 : e * (1 + 1 / S) ≤ (S + 1) * (1 + 1 / 100) :=
      mul_le_mul he (by rw [hMatrixEqLeRfl]; linarith) (by positivity) (by linarith)
    have h2 : 1 / S ≤ 1 / 100 := by rw [hMatrixEqLeRfl]; exact hLeSupRightIdentity
    nlinarith
  set Q : Nat.Primes → Prop := fun P => dist (w.polynomialIdentity P y) (w.derivationInProof.lNeCard P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2 with hQEqAdd
  set c0 : ℝ := S⁻¹ ^ 2 + S⁻¹ ^ 4 + 1 / (3 * S) with hc0
  have hC0NeDivNeZero : 0 ≤ c0 := by positivity
  have hAddIdentity_34 : 0 ≤ A + (e * (1 + 1 / S) + 1 / S) + ν := by positivity
  refine ⟨(y.truncate A.toNNReal).shiftByNegFirstMoment, fun P => g P + c0 + (if ¬ Q P then A + (e * (1 + 1 / S) + 1 / S) + ν else 0),
    hyr, ?_, ?_, ?_⟩
  · intro P
    dsimp only
    split_ifs <;> linarith [hg P]
  · dsimp only
    have hw : ∀ P, ω.w P * (g P + c0 + (if ¬ Q P then A + (e * (1 + 1 / S) + 1 / S) + ν else 0)) =
        ω.w P * g P + ω.w P * c0 + (if ¬ Q P then ω.w P * (A + (e * (1 + 1 / S) + 1 / S) + ν) else 0) := by
      intro P; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun P _ => hw P), Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ω.expLeAdd, ← Finset.sum_filter, ← Finset.sum_mul]
    have hUnivGtGood : ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P ≤ S⁻¹ ^ 9 := by
      have h := aevalInProof_80
      unfold TotalDegreeRegularCondition.EvalGtNcardCondition at h
      convert h using 3
    have hLeadingCoeffNeMulNeZero : 0 ≤ ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P := Finset.sum_nonneg fun P _ => ω.nonneg P
    have hb : (∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P) * (A + (e * (1 + 1 / S) + 1 / S) + ν) ≤
        S⁻¹ ^ 9 * (2 * S ^ 3) := by
      have : A + (e * (1 + 1 / S) + 1 / S) + ν ≤ 2 * S ^ 3 := by nlinarith
      exact mul_le_mul hUnivGtGood this hAddIdentity_34 (by positivity)
    have h6Impl : S⁻¹ ^ 9 * (2 * S ^ 3) = 2 * S⁻¹ ^ 6 := by
      rw [show S⁻¹ ^ 9 * (2 * S ^ 3) = 2 * S⁻¹ ^ 6 * (S⁻¹ * S) ^ 3 by ring, hsS]; ring
    have hfin : c0 + 2 * S⁻¹ ^ 6 ≤ 1 / S := by
      rw [hc0, hMulEqOneDiv, hMatrixEqLeRfl]
      have q2Impl : S⁻¹ ^ 2 ≤ S⁻¹ / 100 := by nlinarith
      have q4Impl : S⁻¹ ^ 4 ≤ S⁻¹ / 100 := by
        have : S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one hInvPosIdentity_3.le (by linarith) (by norm_num)
        linarith
      have q6 : S⁻¹ ^ 6 ≤ S⁻¹ / 100 := by
        have : S⁻¹ ^ 6 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one hInvPosIdentity_3.le (by linarith) (by norm_num)
        linarith
      linarith
    linarith
  · intro P hP E' hEImpl
    dsimp only
    have hred : w.polynomialIdentity P (y.truncate A.toNNReal).shiftByNegFirstMoment = ((w.polynomialIdentity P y).truncate A.toNNReal).shiftByNegFirstMoment := by
      rw [polynomialIdentityIdentity_33 w (hIn hP), polynomialIdentityIdentity_26 w (hIn hP)]
    rw [hred]
    have hInfinitePlaceIdentity : IsUniformLocal fun o α => E' α o := hEImpl.1
    by_cases hq : Q P
    · have h1 := (ArithmeticProofFramework.ResidueGeometry.distBound_2 (MatrixTranslateIsSymmPhaseCases.matrixIdentity_7 _) ((w.polynomialIdentity P y).truncate A.toNNReal)
        (spanUniv_33 P hP E' hInfinitePlaceIdentity)).1
      have h2 := hSupIdentity P hP E' hInfinitePlaceIdentity
      have inlInProof_57 : 0 ≤ 5 * rankLeMinpoly S := by unfold rankLeMinpoly; positivity
      have hτ1 : 5 * rankLeMinpoly S ≤ 1 := by
        unfold rankLeMinpoly
        have : S⁻¹ ^ 20 ≤ S⁻¹ := pow_le_of_le_one hInvPosIdentity_3.le (by linarith) (by norm_num)
        linarith
      have hd := w.derivationInProof.distLeCard P (htP P hP).1 (ϱ := S) (fun α m μ => (htP P hP).2.1 α m μ) (hE P hP).1 hInfinitePlaceIdentity
        inlInProof_57 hτ1 (fun α => by have := ZeroFreeHalfPlane.Field.QuantitativeImpl.addBound_168 w (hE P hP) hEImpl α; linarith)
      have hLogNonneg : 0 ≤ (n : ℝ) * Real.log P := mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast (P.2.one_lt.le)))
      have hk := mulLePow_5 hS inlInProof_57 le_rfl hLogNonneg (htP P hP).2.2.1
      have hκ : 0 ≤ toFunToLex (5 * rankLeMinpoly S) (n * Real.log P) := Real.sqrt_nonneg _
      have h3 : dist (w.derivationInProof.lNeCard P n (a P) (E P)) (w.derivationInProof.lNeCard P n (a P) E') ≤ S⁻¹ ^ 4 := by
        calc dist (w.derivationInProof.lNeCard P n (a P) (E P)) (w.derivationInProof.lNeCard P n (a P) E')
            ≤ 4 * S * Fintype.card σ * toFunToLex (5 * rankLeMinpoly S) (n * Real.log P) := hd
          _ ≤ 4 * S * S * toFunToLex (5 * rankLeMinpoly S) (n * Real.log P) := by gcongr
          _ ≤ S⁻¹ ^ 4 := hk
      have hq' : dist (w.polynomialIdentity P y) (w.derivationInProof.lNeCard P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2 := hq
      have h4 : dist (w.polynomialIdentity P y) (w.derivationInProof.lNeCard P n (a P) E') ≤ g P + S⁻¹ ^ 2 + S⁻¹ ^ 4 :=
        (dist_triangle _ (w.derivationInProof.lNeCard P n (a P) (E P)) _).trans (add_le_add hq' h3)
      simp only [hq, not_true_eq_false, if_false, add_zero]
      rw [hc0]
      linarith
    · have hn1 : radius (((w.polynomialIdentity P y).truncate A.toNNReal).shiftByNegFirstMoment) ≤ A + (e * (1 + 1 / S) + 1 / S) := by
        rw [← hred, (polynomialIdentityIdentity_29 w (hIn hP) _).2]
        exact (hyr.range.filterLeB w.W.mass).1
      have hn2 := sqrtLog_7 P hP E' hInfinitePlaceIdentity
      have h5 := distLeAdd_12 (((w.polynomialIdentity P y).truncate A.toNNReal).shiftByNegFirstMoment) (w.derivationInProof.lNeCard P n (a P) E')
      have h6Impl : dist (((w.polynomialIdentity P y).truncate A.toNNReal).shiftByNegFirstMoment) (w.derivationInProof.lNeCard P n (a P) E') ≤
          A + (e * (1 + 1 / S) + 1 / S) + ν := h5.trans (add_le_add hn1 hn2)
      simp only [hq, not_false_eq_true, if_true]
      linarith [hg P]

end ZeroFreeHalfPlane.Field.QuantitativeImpl
