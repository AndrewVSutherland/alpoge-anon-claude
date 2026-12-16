module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogCardLeAdd
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field.ToFENNRealTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem heightEqRange {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) {p : L × L} (hp : p ≠ 0) :
    h.heightImpl (E.saturatedFiltration.fiber p) = ∑ j ∈ Finset.range (2 * E.sumR), -h.onePoint ((E.saturatedFiltration.fiber p).step (E.sumR - j)) := by
  classical
  haveI : Infinite L := inferInstance
  obtain ⟨hc, htop, hbot⟩ := BinaryForms.Data.onePointInfty E.toData hp
  set y := E.saturatedFiltration.fiber p with hy
  set R := E.sumR with hR
  have h0 : h.onePoint (⊤ : h.W.M.Sub Unit) = 0 := Ext.subEqZero_7 h.toExt
  have h1 : h.onePoint (⊥ : h.W.M.Sub Unit) = 0 := Ext.subEqZero_8 h.toExt
  have himgImpl : (Finset.range (2 * R)).image (fun j : ℕ => (R : ℤ) - j) = Finset.Ioc (-(R : ℤ)) R := by
    ext n
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · intro hn
      exact ⟨(R - n).toNat, by omega, by omega⟩
  have hsum : ∑ j ∈ Finset.range (2 * R), -h.onePoint (y.step (R - j)) =
      ∑ n ∈ Finset.Ioc (-(R : ℤ)) R, -h.onePoint (y.step n) := by
    rw [← himgImpl, Finset.sum_image (fun i _ j _ hij => by simpa using hij)]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rfl
  rw [hsum]
  have hptImpl : ∀ a : ℝ, h.onePoint (y.step a) = ∑ n ∈ Finset.Ioc (-(R : ℤ)) R,
      (Set.Ioc ((n : ℝ) - 1) n).indicator (fun _ => h.onePoint (y.step n)) a := by
    intro a
    have hind : ∀ n : ℤ, (Set.Ioc ((n : ℝ) - 1) n).indicator (fun _ => h.onePoint (y.step n)) a =
        if ⌈a⌉ = n then h.onePoint (y.step a) else 0 := by
      intro n
      by_cases hn : ⌈a⌉ = n
      · have hmem : a ∈ Set.Ioc ((n : ℝ) - 1) n := by
          rw [← hn]
          exact ⟨by linarith [Int.ceil_lt_add_one a], Int.le_ceil a⟩
        rw [Set.indicator_of_mem hmem, if_pos hn, hc a, hn]
      · have hmem : a ∉ Set.Ioc ((n : ℝ) - 1) n := by
          rintro ⟨h1Impl, h2'⟩
          exact hn ((Int.ceil_eq_iff).2 ⟨by linarith, h2'⟩)
        rw [Set.indicator_of_notMem hmem, if_neg hn]
    rw [Finset.sum_congr rfl (fun n _ => hind n),
      Finset.sum_ite_eq (Finset.Ioc (-(R : ℤ)) R) ⌈a⌉ (fun _ => h.onePoint (y.step a))]
    by_cases hinImpl : ⌈a⌉ ∈ Finset.Ioc (-(R : ℤ)) R
    · rw [if_pos hinImpl]
    · rw [if_neg hinImpl]
      rw [Finset.mem_Ioc] at hinImpl
      rcases not_and_or.1 hinImpl with hlo | hhi
      · have hle : a ≤ -(R : ℝ) := by
          have : ⌈a⌉ ≤ -(R : ℤ) := not_lt.1 hlo
          have : (⌈a⌉ : ℝ) ≤ -(R : ℝ) := by exact_mod_cast this
          linarith [Int.le_ceil a]
        have : y.step a = ⊤ := top_unique (htop ▸ y.anti hle)
        rw [this, h0]
      · have hgeImpl : (R : ℝ) + 1 ≤ (⌈a⌉ : ℝ) := by
          have : (R : ℤ) + 1 ≤ ⌈a⌉ := by omega
          exact_mod_cast this
        have : y.step a = ⊥ := by
          rw [hc a]
          exact bot_unique (hbot ▸ y.anti hgeImpl)
        rw [this, h1]
  rw [show h.heightImpl y = -∫ a, h.onePoint (y.step a) from rfl]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hptImpl)]
  rw [MeasureTheory.integral_finset_sum _ (fun n _ =>
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).2
      (MeasureTheory.integrableOn_const (by simp)))]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MeasureTheory.integral_indicator_const _ measurableSet_Ioc]
  simp

end ZeroFreeHalfPlane.Field.ToFENNRealTheory
