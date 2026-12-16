module
public import P.RationalPointApproximation.RationalPointSteps.NeZeroSubmoduleZModDigitsData
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.MulNonnegIffOfPosLeftHRTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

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

theorem subEqOne_2 (w : PairMemDomUpperData L) : ArithmeticProofFramework.totalRank (w.W.M.Sub Unit) = 1 := FiniteMassSubmoduleSystem.matrixEqRange.trans w.W.mass

theorem resEqOne (w : PairMemDomUpperData L) (q : valuationSubringInProof L) : ArithmeticProofFramework.totalRank ((w.A.res q.1.P).M.Sub Unit) = 1 :=
  FiniteMassSubmoduleSystem.matrixEqRange.trans (w.A.res q.1.P).mass

theorem distIdentity_31 (w : PairMemDomUpperData L) (q : valuationSubringInProof L) (y z : w.W.M.F) :
    dist y z ^ 2 = dist (w.resInProof q y) (w.resInProof q z) ^ 2 +
      2 * (conePairing (w.resInProof q y).shiftByNegFirstMoment (w.resInProof q z).shiftByNegFirstMoment - conePairing y.shiftByNegFirstMoment z.shiftByNegFirstMoment) := by
  obtain ⟨m1, n1⟩ := SubmoduleMaskElimMaskData.resIdentity_2 (h := w.toSubmoduleMaskElimMaskData) q y
  obtain ⟨prodEqMul, n2Impl⟩ := SubmoduleMaskElimMaskData.resIdentity_2 (h := w.toSubmoduleMaskElimMaskData) q z
  rw [L2Filtration.matrixIdentity_23 (resEqOne w q), L2Filtration.matrixIdentity_23 (subEqOne_2 w), m1, prodEqMul]
  unfold conePairing
  rw [n1, n2Impl]
  ring

theorem distNonneg_2 (w : PairMemDomUpperData L) (p : valuationSubringInProof L) {y z : w.W.M.F} (hy : w.RangeStepCondition y) (hz : w.RangeStepCondition z) {R : ℝ}
    (hR : 0 < R) :
    0 ≤ w.resMatrix p y z R ∧
      dist (w.resInProof p (y ⊞₂ z)) (w.resInProof p y ⊞₂ w.resInProof p z) ^ 2 ≤ 8 * R * w.resMatrix p y z R ∧
        dist y z ^ 2 ≤ dist (w.resInProof p y) (w.resInProof p z) ^ 2 + 8 * R * w.resMatrix p y z R := by
  have e := SubmoduleMaskElimMaskData.distEqMul_3 (h := w.toSubmoduleMaskElimMaskData) (p := p) hy hz hR
  have i := SubmoduleMaskElimMaskData.matrixBound_14 (h := w.toSubmoduleMaskElimMaskData) p y z
  have d := distIdentity_31 w p y z
  have s := sq_nonneg (dist (w.resInProof p (y ⊞₂ z)) (w.resInProof p y ⊞₂ w.resInProof p z))
  have h8Impl : 0 ≤ 8 * R * w.resMatrix p y z R := by linarith
  exact ⟨(mul_nonneg_iff_of_pos_left (by positivity)).1 h8Impl, by linarith, by linarith⟩

def toExtInProof_7 (w : PairMemDomUpperData L) : w.CharZeroInjectiveCondition := ⟨∅, fun _ => L2Point.o, fun q => (w.surjectiveIffValuation q).integralIdentityEqZero⟩

theorem suppLogEqHeight_2 (w : PairMemDomUpperData L) (x : w.W.M.F) : w.suppLog (toExtInProof_7 w) x = w.heightImpl x := by
  simp [SubmoduleMaskElimMaskData.suppLog, toExtInProof_7]

theorem natAbsInProof_8 (w : PairMemDomUpperData L) {y : w.W.M.F} (hy : w.RangeStepCondition y) (c : ℝ) : w.RangeStepCondition (y.shift c) := by
  refine ⟨hy.1.subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨a - c, by simp only [L2Filtration.natAbsEqStep]⟩
  · simp only [L2Filtration.natAbsEqStep]
    exact hy.2 (a - c)

theorem polynomialIdentityIffValuation (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (y : w.W.M.F) :
    w.polynomialIdentity P y = w.resInProof (w.pairNode P hP) y := by
  unfold PairMemDomUpperData.polynomialIdentity PairMemDomUpperData.pairNode
  rw [dif_pos hP]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.MulNonnegIffOfPosLeftHRTheory
