module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.Image
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.HeightEqRange
public import P.RationalPointApproximation.FamilyOperations.DistLeRange
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.DimCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry

namespace SubmoduleMaskElimMaskData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem algebraMapGe_4 : ∃ c : ℝ, ∀ algebraMapInProof ≥ c, h.NumberFieldHouseCondition_7 algebraMapInProof := by
  obtain ⟨c1, hc1, hlev⟩ := ToFENNRealTheory.resDistinct h
  refine ⟨2 * c1, fun algebraMapInProof hAlgebraMapLeT => ?_⟩
  intro k E p Hp hp hHp h1 h2
  obtain ⟨ε, hε⟩ := hlev E p Hp hp hHp h1 h2
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hR0Impl : (0 : ℝ) ≤ E.sumR := Nat.cast_nonneg _
  have hClosedBallMembership : 0 ≤ ∑ v, h.heightImpl (E.z v) + ((E.sumR : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.sumR : ℝ) + 1)) +
      ((E.sumR : ℝ) + 1) * Real.log Hp := by
    have a : 0 ≤ ∑ v, h.heightImpl (E.z v) := Finset.sum_nonneg fun v _ => h.heightNonneg (E.fin v)
    have b : 0 ≤ Real.log (2 * E.H * ((E.sumR : ℝ) + 1)) := Real.log_nonneg (by nlinarith)
    have c : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
    have : 0 ≤ ((E.sumR : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.sumR : ℝ) + 1)) := mul_nonneg (by positivity) b
    have : 0 ≤ ((E.sumR : ℝ) + 1) * Real.log Hp := mul_nonneg (by positivity) c
    linarith
  have hkeyImpl : ((2 * E.sumR : ℕ) : ℝ) * ToFENNRealTheory.dimCondition h c1 E Hp ≤ h.algebraMapHeight algebraMapInProof E Hp := by
    unfold ToFENNRealTheory.dimCondition SubmoduleMaskElimMaskData.algebraMapHeight
    set X := ∑ v, h.heightImpl (E.z v) + ((E.sumR : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.sumR : ℝ) + 1)) +
      ((E.sumR : ℝ) + 1) * Real.log Hp
    have hc : 2 * c1 ≤ algebraMapInProof := hAlgebraMapLeT
    have hn : (0 : ℝ) ≤ ((E.sumR : ℝ) + 1) ^ 2 * X := mul_nonneg (by positivity) hClosedBallMembership
    have hcast : ((2 * E.sumR : ℕ) : ℝ) = 2 * (E.sumR : ℝ) := by push_cast; ring
    rw [hcast]
    have h3 : 2 * (E.sumR : ℝ) * (c1 * ((E.sumR : ℝ) + 1) * X) ≤ 2 * c1 * (((E.sumR : ℝ) + 1) ^ 2 * X) := by
      have := mul_nonneg (mul_nonneg hc1 (by positivity : (0 : ℝ) ≤ (E.sumR : ℝ) + 1)) hClosedBallMembership
      nlinarith
    calc 2 * (E.sumR : ℝ) * (c1 * ((E.sumR : ℝ) + 1) * X) ≤ 2 * c1 * (((E.sumR : ℝ) + 1) ^ 2 * X) := h3
      _ ≤ algebraMapInProof * (((E.sumR : ℝ) + 1) ^ 2 * X) := mul_le_mul_of_nonneg_right hc hn
      _ = algebraMapInProof * ((E.sumR : ℝ) + 1) ^ 2 * X := by ring
  have hP : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have e1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have e2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)
  refine ⟨ToFENNRealTheory.imageInProof h E p hp, ?_, ?_⟩
  · rw [ToFENNRealTheory.heightEqRange h E hP]
    refine le_trans ?_ hkeyImpl
    calc ∑ j ∈ Finset.range (2 * E.sumR), -h.onePoint ((E.saturatedFiltration.fiber ((p.1 : L), (p.2 : L))).step (E.sumR - j))
        ≤ ∑ _j ∈ Finset.range (2 * E.sumR), ToFENNRealTheory.dimCondition h c1 E Hp :=
          Finset.sum_le_sum fun j hj => (hε j (Finset.mem_range.1 hj)).2.2.1
      _ = ((2 * E.sumR : ℕ) : ℝ) * ToFENNRealTheory.dimCondition h c1 E Hp := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · refine ⟨fun q => ∑ j ∈ Finset.range (2 * E.sumR), ε j q,
      fun q => Finset.sum_nonneg fun j hj => (hε j (Finset.mem_range.1 hj)).1 q, fun s => ?_,
      fun q E' hE hq => ?_⟩
    · refine le_trans ?_ hkeyImpl
      calc ∑ q ∈ s, (∑ j ∈ Finset.range (2 * E.sumR), ε j q) * h.logCard q
          = ∑ j ∈ Finset.range (2 * E.sumR), ∑ q ∈ s, ε j q * h.logCard q := by
            simp_rw [Finset.sum_mul]
            exact Finset.sum_comm
        _ ≤ ∑ _j ∈ Finset.range (2 * E.sumR), ToFENNRealTheory.dimCondition h c1 E Hp :=
            Finset.sum_le_sum fun j hj => (hε j (Finset.mem_range.1 hj)).2.1 s
        _ = ((2 * E.sumR : ℕ) : ℝ) * ToFENNRealTheory.dimCondition h c1 E Hp := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · refine le_trans (ToFENNRealTheory.distLeRange_3 h E p q E' hE hq) ?_
      have matroidInProof_2 : (0 : ℝ) ≤ 4 * E.sumR := by positivity
      refine mul_le_mul_of_nonneg_left ?_ matroidInProof_2
      exact Finset.sum_le_sum fun j hj => (hε j (Finset.mem_range.1 hj)).2.2.2 q E' hE hq

end SubmoduleMaskElimMaskData

end ZeroFreeHalfPlane.Field
