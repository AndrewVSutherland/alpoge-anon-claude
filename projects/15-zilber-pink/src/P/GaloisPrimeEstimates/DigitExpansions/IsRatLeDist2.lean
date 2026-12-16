module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.RationalPointApproximation.RationalPointSteps.LatStep
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A}

namespace AbsLtOfSqLtSqIntegralSubRightEqTheory

theorem xLeConst {L : Type} [CompleteRankLattice L] {x : L2Filtration L} {R : ℝ} (h : StepCondition x R) : x ≤ L2Filtration.const R := by
  intro a
  rw [L2Filtration.constEqBot]
  split_ifs with ha
  · exact le_top
  · exact le_of_eq (h.2 a (not_le.mp ha))

theorem constLeX {L : Type} [CompleteRankLattice L] {x : L2Filtration L} {R : ℝ} (h : StepCondition x R) : L2Filtration.const (-R) ≤ x := by
  intro a
  rw [L2Filtration.constEqBot]
  split_ifs with ha
  · calc (⊤ : L) = x.step (-R) := h.1.symm
      _ ≤ x.step a := x.anti ha
  · exact bot_le

theorem natAbsIdentity_5 (y : A.M.F) (c : ℝ) : d.D (y.shift c) = d.D y := by
  simp only [ArakelovDegree.D, L2Filtration.natAbsEqStep]
  rw [MeasureTheory.integral_sub_right_eq_self (fun a => d.deg (y.step a)) c]

theorem addLeDist (hA : d.NumberFieldAlgebraMapCondition 2000) {y : A.M.F} {R B δ : ℝ} (hy : IsRat d y R B) (hδ : 0 < δ) :
    ∃ y', A.IsFiniteStepGenerated y' ∧ StepLogCondition y' δ (R + 2 * δ) ∧ d.D y' ≤ B ∧ dist y' y ≤ 2 * δ ∧ |y'.firstMoment| ≤ 2 * δ ∧
      y.shift (-(2 * δ)) ≤ y' ∧ y' ≤ y := by
  have hm : totalRank (A.M.Sub Unit) = 1 := subEqOne A
  obtain ⟨θ, hθ, hD⟩ := d.mulIdentity_24 hy.fin hδ
  have hdist : dist ((y.discretize δ θ hδ).shift (-θ)) y ≤ 2 * δ := by
    have h1 := L2Filtration.distIdentity_14 hm (y.discretize δ θ hδ) (-θ)
    have h2 := L2Filtration.distLeMul (θ := θ) hδ y
    rw [hm, Real.sqrt_one, mul_one] at h2
    have h3 := dist_triangle ((y.discretize δ θ hδ).shift (-θ)) (y.discretize δ θ hδ) y
    rw [dist_comm (y.discretize δ θ hδ) y] at h3
    rw [h1, abs_neg, abs_of_nonneg hθ.1] at h3
    linarith [hθ.2]
  refine ⟨(y.discretize δ θ hδ).shift (-θ), (hy.fin.inlBound θ hδ).natAbsInProof _,
    ?_, ?_, hdist, ?_, ?_, ?_⟩
  · refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
    · simp only [L2Filtration.natAbsEqStep, L2Filtration.inlBoundEqStep, sub_neg_eq_add, add_sub_cancel_right]
      rw [mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
    · simp only [L2Filtration.natAbsEqStep, L2Filtration.inlBoundEqStep, sub_neg_eq_add, add_sub_cancel_right]
      refine top_le_iff.1 ?_
      calc (⊤ : A.M.Sub Unit) = y.step (-R) := hy.range.1.symm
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

theorem maxBound_7 {S δ R R' : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (hR0Impl : 0 ≤ R) (hValueNonneg_79 : 0 ≤ R')
    (hR : R ≤ S) (hR' : R' ≤ S) :
    max R R' + 2 * (δ / 40) ≤ R + R' + 1 ∧ max R R' + 2 * (δ / 40) ≤ 2 * S ∧
      Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ 3 * Real.log S := by
  have hS0 : 0 < S := by linarith
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hmax : max R R' ≤ R + R' := max_le (by linarith) (by linarith)
  have hMaxEqMaxLe_3 : max R R' ≤ S := max_le hR hR'
  have hm0 : 0 ≤ max R R' := le_trans hR0Impl (le_max_left R R')
  refine ⟨by linarith, by linarith, ?_⟩
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have h2 : 2 * (max R R' + 2 * (δ / 40)) / (δ / 40) ≤ S ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : 80 * S * 1 ≤ 80 * S * (S * δ) := mul_le_mul_of_nonneg_left hSd (by positivity)
    have h4 : S ^ 3 * (δ / 40) = S * (S * δ) * (S / 40) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hSd (by positivity : (0 : ℝ) ≤ S * (S / 40))]
  calc Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ Real.log (S ^ 3) :=
        Real.log_le_log (by positivity) h2
    _ = 3 * Real.log S := by rw [Real.log_pow]; norm_num


theorem powBoundInProof_605 {S δ ρ B B' L Λ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (kInProof : 0 < ρ) (realInProof_79 : ρ ≤ 2 * S)
    (hB0 : 0 ≤ B) (hB0' : 0 ≤ B') (hB : B ≤ S) (hB' : B' ≤ S) (hL0Impl : 0 ≤ L) (hL : L ≤ 3 * Real.log S)
    (hΛ : S ^ 10 ≤ Λ) : (B + B' + 2000 * ρ * L) / (δ ^ 2 / (32 * ρ) * Λ) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hLogBound_44 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have h6Impl : ρ * L ≤ 2 * S * (3 * S) := mul_le_mul realInProof_79 (hL.trans (by linarith)) hL0Impl (by positivity)
  have extInProof_4 : S ≤ S ^ 2 := by nlinarith
  have hN : B + B' + 2000 * ρ * L ≤ 13000 * S ^ 2 := by nlinarith
  have h3 : 1 ≤ (S * δ) ^ 3 := one_le_pow₀ hSd
  have h4 : (100 : ℝ) ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) hS 4
  have a1 : 32 * ρ * (B + B' + 2000 * ρ * L) ≤ 32 * (2 * S) * (13000 * S ^ 2) :=
    mul_le_mul (by linarith) hN (by positivity) (by positivity)
  have a3 : 832000 * S ^ 3 ≤ S ^ 7 := by
    calc 832000 * S ^ 3 ≤ S ^ 4 * S ^ 3 := mul_le_mul_of_nonneg_right (by norm_num at h4; linarith) (by positivity)
      _ = S ^ 7 := by ring
  have a4Impl : S ^ 7 ≤ δ ^ 3 * Λ := by
    calc S ^ 7 = S ^ 7 * 1 := by ring
      _ ≤ S ^ 7 * (S * δ) ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = S ^ 10 * δ ^ 3 := by ring
      _ ≤ Λ * δ ^ 3 := mul_le_mul_of_nonneg_right hΛ (by positivity)
      _ = δ ^ 3 * Λ := by ring
  rw [div_le_iff₀ (by positivity)]
  rw [show δ * (δ ^ 2 / (32 * ρ) * Λ) = δ ^ 3 * Λ / (32 * ρ) by field_simp, le_div_iff₀ (by positivity)]
  nlinarith

end AbsLtOfSqLtSqIntegralSubRightEqTheory

open AbsLtOfSqLtSqIntegralSubRightEqTheory in
set_option maxHeartbeats 400000 in
theorem isRatLeDist_3 (hA : d.NumberFieldAlgebraMapCondition 2000) (ω : TotalDegreeRegularCondition) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ}
    (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) {y z : A.M.F}
    (hy : IsRat d y R B) (hz : IsRat d z R' B') :
    ∃ w, IsRat d w (R + R' + δ) (B + B' + 10 ^ 4 * (R + R' + 1) * Real.log S) ∧ dist w (y ⊞₂ z) ≤ δ ∧
      StepCondition_3 (R' + δ) w y ∧
      ω.EvalGtNcardCondition δ fun P => dist (A.reduceFiltration P w) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P z) ≤ δ ∧
        dist y z ≤ dist (A.reduceFiltration P y) (A.reduceFiltration P z) + δ := by
  classical
  have hS0 : 0 < S := by linarith
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hm : totalRank (A.M.Sub Unit) = 1 := subEqOne A
  have hR0Impl : 0 ≤ R := hy.range.sizeLePow hm
  have hValueNonneg_79 : 0 ≤ R' := hz.range.sizeLePow hm
  have hB0 : 0 ≤ B := (d.valueNonneg_4 hy.fin).trans hy.ht
  have hB0' : 0 ≤ B' := (d.valueNonneg_4 hz.fin).trans hz.ht
  obtain ⟨algebraMapInProof_148, realInProof_79, differentiableOnEqExp⟩ := maxBound_7 hS hδ hδ₁ hR0Impl hValueNonneg_79 hR hR'
  have hd0Impl : 0 < δ / 40 := by positivity
  obtain ⟨y', xEqZero, my, algebraMapIdentity_8, valueEqZero_14, eyImpl, ly, uy⟩ := addLeDist hA hy hd0Impl
  obtain ⟨z', subringInProof_8, idealMvPolynomial, SizedSubringUnivDescPochhammerClass, totalDegreeEqElim, ez, mvPolynomialInProof_15, valuationEqOne_12⟩ := addLeDist hA hz hd0Impl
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
  have prodMulDistribHprod := hA.box y' z' (δ / 40) ρ hd0Impl hNormBound_5 xEqZero subringInProof_8 hTopLeIffIdentity_2 hTopLeIffIdentity
  have hsum := d.summableGtLog_2 hd0Impl xEqZero subringInProof_8 hTopLeIffIdentity_2 hTopLeIffIdentity
  have hULtSubalgebra : ∀ P : Nat.Primes, 0 ≤ A.scalarColumnImage P y' z' := fun P => ArithmeticGaussianGeometry.scalarColumnImageNonneg P y' z'
  have hLogLeS : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hPrimesIdentity_6 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.scalarColumnImage ℓ y' z' :=
    tsum_nonneg fun ℓ => mul_nonneg (hLogLeS ℓ) (hULtSubalgebra ℓ)
  have hD0 := d.valueNonneg_4 (xEqZero.box subringInProof_8)
  have key : d.D (y' ⊞₂ z') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.scalarColumnImage ℓ y' z' ≤
      B + B' + 2000 * ρ * Real.log (2 * ρ / (δ / 40)) := by
    unfold ArakelovDegree.primesLog at prodMulDistribHprod; linarith
  have hLogBound_40 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hL0Impl : 0 ≤ Real.log (2 * ρ / (δ / 40)) := Real.log_nonneg (by rw [le_div_iff₀ hd0Impl]; linarith)
  have hLogIdentity_66 : ρ * Real.log (2 * ρ / (δ / 40)) ≤ (R + R' + 1) * (3 * Real.log S) :=
    (mul_le_mul_of_nonneg_left differentiableOnEqExp hDominantModulusEqLtOfLeOfNe.le).trans (mul_le_mul_of_nonneg_right algebraMapInProof_148 (by positivity))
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
  · refine (IsRat.isMaximalIffAlgebraMap hA (xEqZero.box subringInProof_8) (hyr.box hzr)).mono ?_ ?_
    · linarith
    · nlinarith
  · have h := hlo a
    simp only [L2Filtration.natAbsEqStep, sub_neg_eq_add] at h
    exact h
  · have h := hhi a
    simp only [L2Filtration.natAbsEqStep] at h
    exact h
  have hCoefficientNormEqMulPos : 0 < δ ^ 2 / (32 * ρ) := by positivity
  have hFinitePlaceEqLog : ∑ P ∈ ω.S, A.scalarColumnImage P y' z' * Real.log P ≤ B + B' + 2000 * ρ * Real.log (2 * ρ / (δ / 40)) := by
    have hs : Summable fun P : Nat.Primes => A.scalarColumnImage P y' z' * Real.log P :=
      hsum.congr fun P => mul_comm _ _
    calc ∑ P ∈ ω.S, A.scalarColumnImage P y' z' * Real.log P ≤ ∑' P : Nat.Primes, A.scalarColumnImage P y' z' * Real.log P :=
          hs.sum_le_tsum ω.S fun P _ => mul_nonneg (hULtSubalgebra P) (hLogLeS P)
      _ = ∑' ℓ : Nat.Primes, Real.log ℓ * A.scalarColumnImage ℓ y' z' := tsum_congr fun P => mul_comm _ _
      _ ≤ _ := by linarith
  have hmkImpl := ω.mulGt (fun P => A.scalarColumnImage P y' z') hULtSubalgebra hCoefficientNormEqMulPos hFinitePlaceEqLog
  have hε := powBoundInProof_605 hS hδ hDominantModulusEqLtOfLeOfNe realInProof_79 hB0 hB0' hB hB' hL0Impl differentiableOnEqExp hΛ
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hmkImpl hε fun P _ hP => ?_
  have hP' : A.scalarColumnImage P y' z' < δ ^ 2 / (32 * ρ) := hP
  have hb := d.distLeScalarColumnImage hd0Impl xEqZero subringInProof_8 hTopLeIffIdentity_2 hTopLeIffIdentity P
  have hfK : 8 * ρ * A.scalarColumnImage P y' z' < δ ^ 2 / 4 := by
    have h1 := mul_lt_mul_of_pos_left hP' (by positivity : (0 : ℝ) < 8 * ρ)
    have h2 : 8 * ρ * (δ ^ 2 / (32 * ρ)) = δ ^ 2 / 4 := by field_simp; ring
    linarith
  have hryImpl : dist (A.reduceFiltration P y') (A.reduceFiltration P y) ≤ 2 * (δ / 40) := (distBound_3 P y' y).trans valueEqZero_14
  have hDistLeE : dist (A.reduceFiltration P z') (A.reduceFiltration P z) ≤ 2 * (δ / 40) := (distBound_3 P z' z).trans totalDegreeEqElim
  constructor
  · have h1 : dist (A.reduceFiltration P (y' ⊞₂ z').shiftByNegFirstMoment) (A.reduceFiltration P (y' ⊞₂ z')) ≤ 8 * (δ / 40) := by
      refine (distBound_3 P _ _).trans ?_
      have := dist_triangle (y' ⊞₂ z').shiftByNegFirstMoment (y ⊞₂ z) (y' ⊞₂ z')
      have := dist_comm (y ⊞₂ z) (y' ⊞₂ z')
      linarith
    have h2 : dist (A.reduceFiltration P (y' ⊞₂ z')) (A.reduceFiltration P y' ⊞₂ A.reduceFiltration P z') < δ / 2 := by
      have hsq : dist (A.reduceFiltration P (y' ⊞₂ z')) (A.reduceFiltration P y' ⊞₂ A.reduceFiltration P z') ^ 2 < (δ / 2) ^ 2 := by
        nlinarith [hb.1]
      exact (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have h3 := RadialMetricAction.distBound (A.reduceFiltration P y') (A.reduceFiltration P z') (A.reduceFiltration P y) (A.reduceFiltration P z)
    have := dist_triangle4 (A.reduceFiltration P (y' ⊞₂ z').shiftByNegFirstMoment) (A.reduceFiltration P (y' ⊞₂ z')) (A.reduceFiltration P y' ⊞₂ A.reduceFiltration P z')
      (A.reduceFiltration P y ⊞₂ A.reduceFiltration P z)
    linarith
  · have e1 := RadialMetricAction.integrableOnEqIoi y' z'
    have e2 := RadialMetricAction.integrableOnEqIoi (A.reduceFiltration P y') (A.reduceFiltration P z')
    rw [ArithmeticGaussianGeometry.resIdentity_3, ArithmeticGaussianGeometry.resIdentity_3] at e2
    have hD := dist_nonneg (x := A.reduceFiltration P y') (y := A.reduceFiltration P z')
    have hsq : dist y' z' ^ 2 < (dist (A.reduceFiltration P y') (A.reduceFiltration P z') + δ / 2) ^ 2 := by
      nlinarith [hb.2]
    have hle : dist y' z' < dist (A.reduceFiltration P y') (A.reduceFiltration P z') + δ / 2 :=
      (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have t1 := dist_triangle4 y y' z' z
    have t2 := dist_triangle4 (A.reduceFiltration P y') (A.reduceFiltration P y) (A.reduceFiltration P z) (A.reduceFiltration P z')
    have c1 := dist_comm y y'
    have c2 := dist_comm z' z
    have c3Impl := dist_comm (A.reduceFiltration P z) (A.reduceFiltration P z')
    linarith

end ZeroFreeHalfPlane
