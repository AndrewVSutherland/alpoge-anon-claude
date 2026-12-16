module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field.ToFENNRealTheory.ToFOneLeTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

def mLeLog {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (Hp : ℕ) : ℝ :=
  ∑ v, h.heightImpl (E.z v) + ((E.sumR : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.sumR : ℝ) + 1)) +
    ((E.sumR : ℝ) + 1) * Real.log Hp

def heightLog (c : ℝ) {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (Hp : ℕ) : ℝ :=
  c * ((E.sumR : ℝ) + 1) * (∑ v, h.heightImpl (E.z v) +
    ((E.sumR : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.sumR : ℝ) + 1)) + ((E.sumR : ℝ) + 1) * Real.log Hp)

def heightLog_2 (c : ℝ) {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) : ℝ :=
  ∑ v, h.heightImpl (E.z v) + c * ((E.sumR : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.sumR : ℝ) + 1))

theorem heightNonneg_2 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) : 0 ≤ ∑ v, h.heightImpl (E.z v) :=
  Finset.sum_nonneg fun v _ => h.heightNonneg (E.fin v)

theorem logNonneg_26 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) : 0 ≤ Real.log (2 * E.H * ((E.sumR : ℝ) + 1)) := by
  apply Real.log_nonneg
  have h1 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h2 : (0 : ℝ) ≤ E.sumR := Nat.cast_nonneg _
  nlinarith

theorem valueNonneg_132 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) {Hp : ℕ} (hHp : 1 ≤ Hp) : 0 ≤ mLeLog h E Hp := by
  have h0 := heightNonneg_2 h E
  have h1 := logNonneg_26 h E
  have h2 : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
  have h3 : (0 : ℝ) ≤ E.sumR := Nat.cast_nonneg _
  unfold mLeLog
  positivity

theorem heightLogEqAdd (c : ℝ) {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (Hp : ℕ) :
    heightLog h c E Hp = c * ((E.sumR : ℝ) + 1) * mLeLog h E Hp := rfl

theorem heightLogBound_3 {c c' : ℝ} (hc : c ≤ c') {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) {Hp : ℕ} (hHp : 1 ≤ Hp) :
    heightLog h c E Hp ≤ heightLog h c' E Hp := by
  rw [heightLogEqAdd, heightLogEqAdd]
  have := valueNonneg_132 h E hHp
  have h3 : (0 : ℝ) ≤ E.sumR := Nat.cast_nonneg _
  have : 0 ≤ ((E.sumR : ℝ) + 1) * mLeLog h E Hp := by positivity
  nlinarith

theorem heightLogBound {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) {Hp : ℕ} (hHp : 1 ≤ Hp) :
    heightLog h c E 1 ≤ heightLog h c E Hp := by
  rw [heightLogEqAdd, heightLogEqAdd]
  have h2 : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
  have h3 : (0 : ℝ) ≤ E.sumR := Nat.cast_nonneg _
  have : mLeLog h E 1 ≤ mLeLog h E Hp := by
    unfold mLeLog
    simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
    nlinarith
  have : 0 ≤ c * ((E.sumR : ℝ) + 1) := by positivity
  exact mul_le_mul_of_nonneg_left ‹_› this

theorem heightLogIdentity (c c' : ℝ) {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (Hp : ℕ) :
    heightLog h c E Hp + heightLog h c' E Hp = heightLog h (c + c') E Hp := by
  rw [heightLogEqAdd, heightLogEqAdd, heightLogEqAdd]; ring

theorem heightLogBound_2 {c : ℝ} {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) {Hp : ℕ} (hHp : 1 ≤ Hp) :
    (2 * (E.sumR : ℝ) + 1) * heightLog_2 h c E ≤ heightLog h (2 * max 1 c) E Hp := by
  rw [heightLogEqAdd]
  have h0 := heightNonneg_2 h E
  have h1 := logNonneg_26 h E
  have h2 : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
  have h3 : (0 : ℝ) ≤ E.sumR := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ max 1 c := le_max_left _ _
  have hmcImpl : c ≤ max 1 c := le_max_right _ _
  have hg : heightLog_2 h c E ≤ max 1 c * mLeLog h E Hp := by
    unfold heightLog_2 mLeLog
    have a1 : ∑ v, h.heightImpl (E.z v) ≤ max 1 c * ∑ v, h.heightImpl (E.z v) := by nlinarith
    have a2 : c * ((E.sumR : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.sumR : ℝ) + 1)) ≤
        max 1 c * (((E.sumR : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.sumR : ℝ) + 1))) := by
      have : 0 ≤ ((E.sumR : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.sumR : ℝ) + 1)) := by positivity
      nlinarith
    have a3 : 0 ≤ max 1 c * (((E.sumR : ℝ) + 1) * Real.log Hp) := by positivity
    nlinarith
  have hb := valueNonneg_132 h E hHp
  have hg0 : 0 ≤ heightLog_2 h c E ∨ heightLog_2 h c E < 0 := le_or_gt _ _
  rcases hg0 with hg0 | hg0
  · calc (2 * (E.sumR : ℝ) + 1) * heightLog_2 h c E ≤ (2 * ((E.sumR : ℝ) + 1)) * heightLog_2 h c E := by nlinarith
      _ ≤ (2 * ((E.sumR : ℝ) + 1)) * (max 1 c * mLeLog h E Hp) := by
          apply mul_le_mul_of_nonneg_left hg; positivity
      _ = 2 * max 1 c * ((E.sumR : ℝ) + 1) * mLeLog h E Hp := by ring
  · have : 0 ≤ 2 * max 1 c * ((E.sumR : ℝ) + 1) * mLeLog h E Hp := by positivity
    nlinarith

end ZeroFreeHalfPlane.Field.ToFENNRealTheory.ToFOneLeTheory
