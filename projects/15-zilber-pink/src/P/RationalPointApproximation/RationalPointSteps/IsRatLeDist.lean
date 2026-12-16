module
public import P.RationalPointApproximation.RationalPointSteps.NeZeroSubmoduleZModDigitsData
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.RationalPointApproximation.RationalPointSteps.LatStep
public import P.RationalPointApproximation.RationalPointSteps.ToExt2
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl.MulNonnegIffOfPosLeftHRTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AbsLtOfSqLtSqIntegralSubRightEqTheory

theorem natAbsIdentity_5 (w : PairMemDomUpperData L) (y : w.W.M.F) (c : ℝ) : w.heightImpl (y.shift c) = w.heightImpl y := by
  simp only [Ext.heightImpl, L2Filtration.natAbsEqStep]
  rw [MeasureTheory.integral_sub_right_eq_self (fun a => w.onePoint (y.step a)) c]

theorem addLeDist (w : PairMemDomUpperData L) {y : w.W.M.F} {R B δ : ℝ} (hy : w.IsRat y R B) (hδ : 0 < δ) :
    ∃ y', w.RangeStepCondition y' ∧ StepLogCondition y' δ (R + 2 * δ) ∧ w.heightImpl y' ≤ B ∧ dist y' y ≤ 2 * δ ∧ |y'.firstMoment| ≤ 2 * δ ∧
      y.shift (-(2 * δ)) ≤ y' ∧ y' ≤ y := by
  have hm : totalRank (w.W.M.Sub Unit) = 1 := subEqOne_2 w
  obtain ⟨θ, hθ, hD⟩ := Ext.mulIdentity_24 (h := w.toExt) hy.fin hδ
  have hdist : dist ((y.discretize δ θ hδ).shift (-θ)) y ≤ 2 * δ := by
    have h1 := L2Filtration.distIdentity_14 hm (y.discretize δ θ hδ) (-θ)
    have h2 := L2Filtration.distLeMul (θ := θ) hδ y
    rw [hm, Real.sqrt_one, mul_one] at h2
    have h3 := dist_triangle ((y.discretize δ θ hδ).shift (-θ)) (y.discretize δ θ hδ) y
    rw [dist_comm (y.discretize δ θ hδ) y] at h3
    rw [h1, abs_neg, abs_of_nonneg hθ.1] at h3
    linarith [hθ.2]
  refine ⟨(y.discretize δ θ hδ).shift (-θ), natAbsInProof_8 w (Ext.inlBound_3 (h := w.toExt) hδ hy.fin) _,
    ?_, ?_, hdist, ?_, ?_, ?_⟩
  · refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
    · simp only [L2Filtration.natAbsEqStep, L2Filtration.inlBoundEqStep, sub_neg_eq_add, add_sub_cancel_right]
      rw [mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
    · simp only [L2Filtration.natAbsEqStep, L2Filtration.inlBoundEqStep, sub_neg_eq_add, add_sub_cancel_right]
      refine top_le_iff.1 ?_
      calc (⊤ : w.W.M.Sub Unit) = y.step (-R) := hy.range.1.symm
        _ ≤ _ := y.anti ?_
      have h := Int.ceil_lt_add_one (-(R + 2 * δ) / δ)
      have h' : δ * ⌈-(R + 2 * δ) / δ⌉ < δ * (-(R + 2 * δ) / δ + 1) := mul_lt_mul_of_pos_left h hδ
      rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at h'
      linarith [hθ.2]
    · simp only [L2Filtration.natAbsEqStep, L2Filtration.inlBoundEqStep, sub_neg_eq_add, add_sub_cancel_right]
      apply hy.range.2
      have h := Int.le_ceil (a / δ)
      have h' : δ * (a / δ) ≤ δ * ⌈a / δ⌉ := mul_le_mul_of_nonneg_left h hδ.le
      rw [mul_div_cancel₀ _ hδ.ne'] at h'
      linarith [hθ.1]
  · rw [natAbsIdentity_5]; exact hD.trans hy.ht
  · exact ((ResidueGeometry.distBound_2 hm _ hy.mean).2).trans hdist
  · intro a
    simp only [L2Filtration.natAbsEqStep, L2Filtration.inlBoundEqStep, sub_neg_eq_add, add_sub_cancel_right]
    apply y.anti
    have h := Int.ceil_lt_add_one (a / δ)
    have h' : δ * ⌈a / δ⌉ < δ * (a / δ + 1) := mul_lt_mul_of_pos_left h hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at h'
    linarith [hθ.2]
  · intro a
    simp only [L2Filtration.natAbsEqStep, L2Filtration.inlBoundEqStep, sub_neg_eq_add, add_sub_cancel_right]
    apply y.anti
    have h := Int.le_ceil (a / δ)
    have h' : δ * (a / δ) ≤ δ * ⌈a / δ⌉ := mul_le_mul_of_nonneg_left h hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at h'
    linarith [hθ.1]

theorem powBoundInProof_714 {S δ ρ B B' L c d Λ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (kInProof : 0 < ρ)
    (realInProof_79 : ρ ≤ 2 * S) (hB0 : 0 ≤ B) (hB0' : 0 ≤ B') (hB : B ≤ S) (hB' : B' ≤ S) (hL0Impl : 0 ≤ L)
    (hL : L ≤ 3 * Real.log S) (hc0 : 0 ≤ c) (hc : c ≤ S) (hd0Impl : 0 ≤ d) (hd : d ≤ S) (hΛ : S ^ 10 ≤ Λ) :
    d * (B + B' + c * ρ * L) / (δ ^ 2 / (32 * ρ) * Λ) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hLogBound_44 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have hCBound_4 : c * ρ ≤ S * (2 * S) := mul_le_mul hc realInProof_79 kInProof.le hS0.le
  have hMulIdentity_155 : c * ρ * L ≤ S * (2 * S) * (3 * S) :=
    mul_le_mul hCBound_4 (hL.trans (by linarith)) hL0Impl (by positivity)
  have extInProof_4 : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have e6 : S * (2 * S) * (3 * S) = 6 * S ^ 3 := by ring
  have hN : B + B' + c * ρ * L ≤ 8 * S ^ 3 := by linarith
  have inlInr : 0 ≤ B + B' + c * ρ * L := by positivity
  have hDLeN : d * (B + B' + c * ρ * L) ≤ S * (8 * S ^ 3) := mul_le_mul hd hN inlInr hS0.le
  have hAddEqMulNonneg_5 : 0 ≤ d * (B + B' + c * ρ * L) := mul_nonneg hd0Impl inlInr
  have a1 : 32 * ρ * (d * (B + B' + c * ρ * L)) ≤ 32 * (2 * S) * (S * (8 * S ^ 3)) :=
    mul_le_mul (by linarith) hDLeN hAddEqMulNonneg_5 (by positivity)
  have h2 : (100 : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by norm_num) hS 2
  have h3 : 1 ≤ (S * δ) ^ 3 := one_le_pow₀ hSd
  have a3 : 512 * S ^ 5 ≤ S ^ 7 := by
    calc 512 * S ^ 5 ≤ S ^ 2 * S ^ 5 := mul_le_mul_of_nonneg_right (by norm_num at h2; linarith) (by positivity)
      _ = S ^ 7 := by ring
  have a4Impl : S ^ 7 ≤ δ ^ 3 * Λ := by
    calc S ^ 7 = S ^ 7 * 1 := by ring
      _ ≤ S ^ 7 * (S * δ) ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = S ^ 10 * δ ^ 3 := by ring
      _ ≤ Λ * δ ^ 3 := mul_le_mul_of_nonneg_right hΛ (by positivity)
      _ = δ ^ 3 * Λ := by ring
  have ackBound_2 : 32 * (2 * S) * (S * (8 * S ^ 3)) = 512 * S ^ 5 := by ring
  have ackBound_3 : d * (B + B' + c * ρ * L) * (32 * ρ) = 32 * ρ * (d * (B + B' + c * ρ * L)) := by ring
  rw [div_le_iff₀ (by positivity)]
  rw [show δ * (δ ^ 2 / (32 * ρ) * Λ) = δ ^ 3 * Λ / (32 * ρ) by field_simp, le_div_iff₀ (by positivity)]
  linarith

end AbsLtOfSqLtSqIntegralSubRightEqTheory

open AbsLtOfSqLtSqIntegralSubRightEqTheory in
set_option maxHeartbeats 400000 in
theorem isRatLeDist_3 (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (hω : w.subalgebraInProof ω) {S δ : ℝ} (hS : 100 ≤ S)
    (hc : w.algebraMapInProof ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ} (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S)
    (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) {y z : w.W.M.F} (hy : w.IsRat y R B) (hz : w.IsRat z R' B') :
    ∃ v, w.IsRat v (R + R' + δ) (B + B' + 10 * w.algebraMapInProof * (R + R' + 1) * Real.log S) ∧ dist v (y ⊞₂ z) ≤ δ ∧
      StepCondition_3 (R' + δ) v y ∧
      ω.EvalGtNcardCondition δ fun P => dist (w.polynomialIdentity P v) (w.polynomialIdentity P y ⊞₂ w.polynomialIdentity P z) ≤ δ ∧
        dist y z ≤ dist (w.polynomialIdentity P y) (w.polynomialIdentity P z) + δ := by
  classical
  have hS0 : 0 < S := by linarith
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hm : totalRank (w.W.M.Sub Unit) = 1 := subEqOne_2 w
  have hR0Impl : 0 ≤ R := hy.range.sizeLePow hm
  have hValueNonneg_79 : 0 ≤ R' := hz.range.sizeLePow hm
  have hB0 : 0 ≤ B := (Ext.heightNonneg (h := w.toExt) hy.fin).trans hy.ht
  have hB0' : 0 ≤ B' := (Ext.heightNonneg (h := w.toExt) hz.fin).trans hz.ht
  have hc0 : 0 ≤ w.algebraMapInProof := le_trans (by norm_num) w.algebraMapInProof_5.hundred
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.algebraMapInProof_5.finrankPos
  obtain ⟨algebraMapInProof_148, realInProof_79, differentiableOnEqExp⟩ := maxBound_7 hS hδ hδ₁ hR0Impl hValueNonneg_79 hR hR'
  have hd0Impl : 0 < δ / 40 := by positivity
  obtain ⟨y', xEqZero, my, algebraMapIdentity_8, valueEqZero_14, eyImpl, ly, uy⟩ := addLeDist w hy hd0Impl
  obtain ⟨z', subringInProof_8, idealMvPolynomial, SizedSubringUnivDescPochhammerClass, totalDegreeEqElim, ez, mvPolynomialInProof_15, valuationEqOne_12⟩ := addLeDist w hz hd0Impl
  have hMultiplicityEqBy := le_max_left R R'
  have hLeMaxRightIdentity_5 := le_max_right R R'
  generalize hMaxSqrtEqMax : max R R' + 2 * (δ / 40) = ρ at algebraMapInProof_148 realInProof_79 differentiableOnEqExp
  have hTopLeIffIdentity_2 : StepLogCondition y' (δ / 40) ρ := ⟨my.1, top_le_iff.1 (my.2.1.symm.trans_le (y'.anti (by linarith))),
    fun a ha => my.2.2 a (by linarith)⟩
  have hTopLeIffIdentity : StepLogCondition z' (δ / 40) ρ := ⟨idealMvPolynomial.1, top_le_iff.1 (idealMvPolynomial.2.1.symm.trans_le (z'.anti (by linarith))),
    fun a ha => idealMvPolynomial.2.2 a (by linarith)⟩
  have hyr : StepCondition y' (R + 2 * (δ / 40)) := ⟨my.2.1, my.2.2⟩
  have hzr : StepCondition z' (R' + 2 * (δ / 40)) := ⟨idealMvPolynomial.2.1, idealMvPolynomial.2.2⟩
  have hNormBound_5 : δ / 40 ≤ ρ := by linarith
  have hDominantModulusEqLtOfLeOfNe : 0 < ρ := lt_of_lt_of_le hd0Impl hNormBound_5
  have fb : w.RangeStepCondition (y' ⊞₂ z') := Ext.piFiniteIccLe (h := w.toExt) xEqZero subringInProof_8
  have key : ∀ s : Finset (valuationSubringInProof L), w.heightImpl (y' ⊞₂ z') + ∑ q ∈ s, w.logCard q * w.resMatrix q y' z' ρ ≤
      B + B' + w.algebraMapInProof * ρ * Real.log (2 * ρ / (δ / 40)) := by
    intro s
    have k := w.algebraMapInProof_5.box y' z' (δ / 40) ρ hd0Impl hNormBound_5 xEqZero subringInProof_8 hTopLeIffIdentity_2 hTopLeIffIdentity (toExtInProof_7 w) s
      (by intro _ _ _ hq; simp [toExtInProof_7] at hq)
    simp only [suppLogEqHeight_2] at k
    linarith
  have hD0 := Ext.heightNonneg (h := w.toExt) fb
  have hLogBound_40 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hL0Impl : 0 ≤ Real.log (2 * ρ / (δ / 40)) := Real.log_nonneg (by rw [le_div_iff₀ hd0Impl]; linarith)
  have hLogIdentity_66 : ρ * Real.log (2 * ρ / (δ / 40)) ≤ (R + R' + 1) * (3 * Real.log S) :=
    (mul_le_mul_of_nonneg_left differentiableOnEqExp hDominantModulusEqLtOfLeOfNe.le).trans (mul_le_mul_of_nonneg_right algebraMapInProof_148 (by positivity))
  have hAlgebraMapEqBy_32 : w.algebraMapInProof * ρ * Real.log (2 * ρ / (δ / 40)) ≤ w.algebraMapInProof * ((R + R' + 1) * (3 * Real.log S)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hLogIdentity_66 hc0
  have spanUniv_33 : (y ⊞₂ z).firstMoment = 0 := by rw [L2Filtration.addIdentity, hy.mean, hz.mean]; ring
  have hbbImpl : dist (y' ⊞₂ z') (y ⊞₂ z) ≤ 4 * (δ / 40) := by
    have := RadialMetricAction.distBound y' z' y z; linarith
  have hwq : dist (y' ⊞₂ z').shiftByNegFirstMoment (y ⊞₂ z) ≤ 4 * (δ / 40) :=
    ((ResidueGeometry.distBound_2 hm (y' ⊞₂ z') spanUniv_33).1).trans hbbImpl
  have hFinrankIdentity_15 : |(y' ⊞₂ z').firstMoment| ≤ 4 * (δ / 40) := by
    rw [L2Filtration.addIdentity]; have := abs_add_le y'.firstMoment z'.firstMoment; linarith
  have forAllDataDetIdentity : z' ≤ L2Filtration.const (R' + 2 * (δ / 40)) := xLeConst hzr
  have hConstIdentity : L2Filtration.const (-(R' + 2 * (δ / 40))) ≤ z' := constLeX hzr
  have hctr : (y' ⊞₂ z').shiftByNegFirstMoment = (y' ⊞₂ z').shift (-(y' ⊞₂ z').firstMoment) := rfl
  have charZeroSubEqZero := abs_le.1 hFinrankIdentity_15
  have hlo : y.shift (-(R' + δ)) ≤ (y' ⊞₂ z').shiftByNegFirstMoment := by
    rw [hctr]; intro a
    have h1 : y'.shift (-(R' + 2 * (δ / 40))) ≤ y' ⊞₂ z' := by
      rw [← L2Filtration.constEqNatAbs]; exact L2Filtration.boxInclusion le_rfl hConstIdentity
    have e1 := h1 (a + (y' ⊞₂ z').firstMoment)
    have e2 := ly (a + (y' ⊞₂ z').firstMoment + (R' + 2 * (δ / 40)))
    simp only [L2Filtration.natAbsEqStep, sub_neg_eq_add] at e1 e2 ⊢
    calc y.step (a + (R' + δ))
        ≤ y.step (a + (y' ⊞₂ z').firstMoment + (R' + 2 * (δ / 40)) + 2 * (δ / 40)) := y.anti (by linarith)
      _ ≤ y'.step (a + (y' ⊞₂ z').firstMoment + (R' + 2 * (δ / 40))) := e2
      _ ≤ (y' ⊞₂ z').step (a + (y' ⊞₂ z').firstMoment) := e1
  have hhi : (y' ⊞₂ z').shiftByNegFirstMoment ≤ y.shift (R' + δ) := by
    rw [hctr]; intro a
    have h1 : y' ⊞₂ z' ≤ y'.shift (R' + 2 * (δ / 40)) := by
      rw [← L2Filtration.constEqNatAbs]; exact L2Filtration.boxInclusion le_rfl forAllDataDetIdentity
    have e1 := h1 (a + (y' ⊞₂ z').firstMoment)
    have e2 := uy (a + (y' ⊞₂ z').firstMoment - (R' + 2 * (δ / 40)))
    simp only [L2Filtration.natAbsEqStep, sub_neg_eq_add] at e1 e2 ⊢
    calc (y' ⊞₂ z').step (a + (y' ⊞₂ z').firstMoment)
        ≤ y'.step (a + (y' ⊞₂ z').firstMoment - (R' + 2 * (δ / 40))) := e1
      _ ≤ y.step (a + (y' ⊞₂ z').firstMoment - (R' + 2 * (δ / 40))) := e2
      _ ≤ y.step (a - (R' + δ)) := y.anti (by linarith)
  refine ⟨(y' ⊞₂ z').shiftByNegFirstMoment, ?_, by linarith, fun a => ⟨?_, ?_⟩, ?_⟩
  · have k := key ∅
    rw [Finset.sum_empty, add_zero] at k
    refine (Ext.IsRat.isMaximalIffAlgebraMap (h := w.toExt) fb (hyr.box hzr)).mono ?_ ?_
    · linarith
    · have hprodImpl : 0 ≤ w.algebraMapInProof * ((R + R' + 1) * Real.log S) := by positivity
      linarith
  · have h := hlo a
    simp only [L2Filtration.natAbsEqStep, sub_neg_eq_add] at h
    exact h
  · have h := hhi a
    simp only [L2Filtration.natAbsEqStep] at h
    exact h
  have hCoefficientNormEqMulPos : 0 < δ ^ 2 / (32 * ρ) := by positivity
  set f : Nat.Primes → ℝ := fun P => if hP : P ∈ w.submoduleAddSubmonoid then w.resMatrix (w.pairNode P hP) y' z' ρ else 0 with hf
  have rEqZero : ∀ P, 0 ≤ f P := by
    intro P
    simp only [hf]
    split_ifs with hP
    · exact (distNonneg_2 w _ xEqZero subringInProof_8 hDominantModulusEqLtOfLeOfNe).1
    · exact le_rfl
  have hSp : ∀ P ∈ ω.S, P ∈ w.submoduleAddSubmonoid := fun P hP => hω (Finset.mem_coe.2 hP)
  have hfP : ∀ P (hP : P ∈ w.submoduleAddSubmonoid), f P = w.resMatrix (w.pairNode P hP) y' z' ρ := by
    intro P hP; simp only [hf, dif_pos hP]
  have hcard0 : (0 : ℝ) < Fintype.card w.D := by
    have : 0 < Fintype.card w.D := Fintype.card_pos_iff.2 w.b.index_nonempty
    exact_mod_cast this
  let s : Finset (valuationSubringInProof L) := ω.S.attach.image fun P => w.pairNode P.1 (hSp P.1 P.2)
  have hinj : ∀ a ∈ ω.S.attach, ∀ b ∈ ω.S.attach,
      w.pairNode a.1 (hSp a.1 a.2) = w.pairNode b.1 (hSp b.1 b.2) → a = b :=
    fun a _ b _ hab => Subtype.ext (congrArg (fun q : valuationSubringInProof L => q.1.P) hab)
  have hMatrix_2 : ∑ P ∈ ω.S, f P * Real.log P =
      (Fintype.card w.D : ℝ) * ∑ q ∈ s, w.logCard q * w.resMatrix q y' z' ρ := by
    calc ∑ P ∈ ω.S, f P * Real.log P = ∑ P ∈ ω.S.attach, f P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P => f P * Real.log P)).symm
      _ = ∑ P ∈ ω.S.attach, (Fintype.card w.D : ℝ) *
            (w.logCard (w.pairNode P.1 (hSp P.1 P.2)) * w.resMatrix (w.pairNode P.1 (hSp P.1 P.2)) y' z' ρ) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [hfP P.1 (hSp P.1 P.2)]
          have hw : w.logCard (w.pairNode P.1 (hSp P.1 P.2)) = Real.log ((P.1 : ℕ) : ℝ) / Fintype.card w.D := rfl
          rw [hw]
          field_simp
      _ = (Fintype.card w.D : ℝ) * ∑ q ∈ s, w.logCard q * w.resMatrix q y' z' ρ := by
          rw [Finset.sum_image hinj, Finset.mul_sum]
  have hFinitePlaceEqLog : ∑ P ∈ ω.S, f P * Real.log P ≤
      (Fintype.card w.D : ℝ) * (B + B' + w.algebraMapInProof * ρ * Real.log (2 * ρ / (δ / 40))) := by
    rw [hMatrix_2]
    have k := key s
    exact mul_le_mul_of_nonneg_left (by linarith) hcard0.le
  have hmkImpl := ω.mulGt f rEqZero hCoefficientNormEqMulPos hFinitePlaceEqLog
  have hε := powBoundInProof_714 hS hδ hDominantModulusEqLtOfLeOfNe realInProof_79 hB0 hB0' hB hB' hL0Impl differentiableOnEqExp hc0 hc hcard0.le (hdc.trans hc) hΛ
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hmkImpl hε fun P errInProof_14 hP => ?_
  have hAttach_2 := hSp P errInProof_14
  have hP' : f P < δ ^ 2 / (32 * ρ) := hP
  rw [hfP P hAttach_2] at hP'
  obtain ⟨-, hb1, hb2⟩ := distNonneg_2 w (w.pairNode P hAttach_2) xEqZero subringInProof_8 hDominantModulusEqLtOfLeOfNe
  simp only [polynomialIdentityIffValuation w hAttach_2]
  have hfK : 8 * ρ * w.resMatrix (w.pairNode P hAttach_2) y' z' ρ < δ ^ 2 / 4 := by
    have h1 := mul_lt_mul_of_pos_left hP' (by positivity : (0 : ℝ) < 8 * ρ)
    have h2 : 8 * ρ * (δ ^ 2 / (32 * ρ)) = δ ^ 2 / 4 := by field_simp; ring
    linarith
  have hryImpl : dist (w.resInProof (w.pairNode P hAttach_2) y') (w.resInProof (w.pairNode P hAttach_2) y) ≤ 2 * (δ / 40) :=
    (SubmoduleMaskElimMaskData.distBound_3 (h := w.toSubmoduleMaskElimMaskData) (p := w.pairNode P hAttach_2) y' y).trans valueEqZero_14
  have hDistLeE : dist (w.resInProof (w.pairNode P hAttach_2) z') (w.resInProof (w.pairNode P hAttach_2) z) ≤ 2 * (δ / 40) :=
    (SubmoduleMaskElimMaskData.distBound_3 (h := w.toSubmoduleMaskElimMaskData) (p := w.pairNode P hAttach_2) z' z).trans totalDegreeEqElim
  constructor
  · have h1 : dist (w.resInProof (w.pairNode P hAttach_2) (y' ⊞₂ z').shiftByNegFirstMoment) (w.resInProof (w.pairNode P hAttach_2) (y' ⊞₂ z')) ≤
        8 * (δ / 40) := by
      refine (SubmoduleMaskElimMaskData.distBound_3 (h := w.toSubmoduleMaskElimMaskData) (p := w.pairNode P hAttach_2) _ _).trans ?_
      have := dist_triangle (y' ⊞₂ z').shiftByNegFirstMoment (y ⊞₂ z) (y' ⊞₂ z')
      have := dist_comm (y ⊞₂ z) (y' ⊞₂ z')
      linarith
    have h2 : dist (w.resInProof (w.pairNode P hAttach_2) (y' ⊞₂ z'))
        (w.resInProof (w.pairNode P hAttach_2) y' ⊞₂ w.resInProof (w.pairNode P hAttach_2) z') < δ / 2 := by
      have hsq : dist (w.resInProof (w.pairNode P hAttach_2) (y' ⊞₂ z'))
          (w.resInProof (w.pairNode P hAttach_2) y' ⊞₂ w.resInProof (w.pairNode P hAttach_2) z') ^ 2 < (δ / 2) ^ 2 := by
        nlinarith [hb1]
      exact (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have h3 := RadialMetricAction.distBound (w.resInProof (w.pairNode P hAttach_2) y') (w.resInProof (w.pairNode P hAttach_2) z')
      (w.resInProof (w.pairNode P hAttach_2) y) (w.resInProof (w.pairNode P hAttach_2) z)
    have := dist_triangle4 (w.resInProof (w.pairNode P hAttach_2) (y' ⊞₂ z').shiftByNegFirstMoment) (w.resInProof (w.pairNode P hAttach_2) (y' ⊞₂ z'))
      (w.resInProof (w.pairNode P hAttach_2) y' ⊞₂ w.resInProof (w.pairNode P hAttach_2) z')
      (w.resInProof (w.pairNode P hAttach_2) y ⊞₂ w.resInProof (w.pairNode P hAttach_2) z)
    have h3Impl : dist (w.resInProof (w.pairNode P hAttach_2) y' ⊞₂ w.resInProof (w.pairNode P hAttach_2) z')
        (w.resInProof (w.pairNode P hAttach_2) y ⊞₂ w.resInProof (w.pairNode P hAttach_2) z) ≤
        dist (w.resInProof (w.pairNode P hAttach_2) y') (w.resInProof (w.pairNode P hAttach_2) y) +
          dist (w.resInProof (w.pairNode P hAttach_2) z') (w.resInProof (w.pairNode P hAttach_2) z) := h3
    show dist (w.resInProof (w.pairNode P hAttach_2) (y' ⊞₂ z').shiftByNegFirstMoment)
      (w.resInProof (w.pairNode P hAttach_2) y ⊞₂ w.resInProof (w.pairNode P hAttach_2) z) ≤ δ
    linarith
  · have hD := dist_nonneg (x := w.resInProof (w.pairNode P hAttach_2) y') (y := w.resInProof (w.pairNode P hAttach_2) z')
    have hsq : dist y' z' ^ 2 < (dist (w.resInProof (w.pairNode P hAttach_2) y') (w.resInProof (w.pairNode P hAttach_2) z') + δ / 2) ^ 2 := by
      nlinarith [hb2]
    have hle : dist y' z' < dist (w.resInProof (w.pairNode P hAttach_2) y') (w.resInProof (w.pairNode P hAttach_2) z') + δ / 2 :=
      (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have t1 := dist_triangle4 y y' z' z
    have t2 := dist_triangle4 (w.resInProof (w.pairNode P hAttach_2) y') (w.resInProof (w.pairNode P hAttach_2) y)
      (w.resInProof (w.pairNode P hAttach_2) z) (w.resInProof (w.pairNode P hAttach_2) z')
    have c1 := dist_comm y y'
    have c2 := dist_comm z' z
    have c3Impl := dist_comm (w.resInProof (w.pairNode P hAttach_2) z) (w.resInProof (w.pairNode P hAttach_2) z')
    show dist y z ≤ dist (w.resInProof (w.pairNode P hAttach_2) y) (w.resInProof (w.pairNode P hAttach_2) z) + δ
    linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
