module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.PadicValIntBound
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.JLtLog
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.HeightEqRange2
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.AddBound
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.HeightNonneg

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

end SubmoduleMaskElimMaskData

namespace SubmoduleMaskElimMaskData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem algebraMapGe_6 : ∃ c : ℝ, ∀ algebraMapInProof ≥ c, h.HeightLogCondition algebraMapInProof := by
  classical
  obtain ⟨c1, hc1, hstepImpl⟩ := HousePowIndexNonemptyTheory.jLtLog h
  obtain ⟨c2, hc2Impl, htop⟩ := HcomapToFTheory.heightNonneg_5 h
  refine ⟨c2 + 8 * c1, fun algebraMapInProof hAlgebraMapLeT => ?_⟩
  intro k E R Q hk hR1 hQ hR hH hg
  set d : ℝ := (Fintype.card h.D : ℝ) with hd
  have hd1Impl : (1 : ℝ) ≤ d := by
    have : 0 < Fintype.card h.D := by rw [← Module.finrank_eq_card_basis h.b]; exact Module.finrank_pos
    rw [hd]; exact_mod_cast this
  have hCardLeR : E.sumR = k * R := by
    simp [BinaryForms.Data.sumR, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  set m : ℝ := c1 * ((E.sumR : ℝ) + 1) * Real.log (4 * d * ((E.sumR : ℝ) + 1)) with hm
  have hD := SumBijNegInjTheory.heightEqRange_2 h E hQ hg
  have hsum : ∑ j ∈ Finset.range (2 * E.sumR), -h.onePoint ((E.ringHomBound ((Q : L), 1)).step ((E.sumR : ℝ) - j)) ≤
      ∑ j ∈ Finset.range (2 * E.sumR), (-(h.onePoint (E.sections (j + 1)) - h.onePoint (E.sections j)) +
        Real.log Q * (E.toData.saturatedHull (j + 1)).degree + m) :=
    Finset.sum_le_sum fun j hj => by
      have := hstepImpl E hQ hg (Finset.mem_range.1 hj)
      rw [hm]; linarith
  have hSeqEqRange : ∑ j ∈ Finset.range (2 * E.sumR), (h.onePoint (E.sections (j + 1)) - h.onePoint (E.sections j)) =
      h.onePoint (E.sections (2 * E.sumR)) - h.onePoint (E.sections 0) := Finset.sum_range_sub (fun j => h.onePoint (E.sections j)) _
  have hrhs : ∑ j ∈ Finset.range (2 * E.sumR), (-(h.onePoint (E.sections (j + 1)) - h.onePoint (E.sections j)) +
        Real.log Q * (E.toData.saturatedHull (j + 1)).degree + m) =
      -(h.onePoint (E.sections (2 * E.sumR)) - h.onePoint (E.sections 0)) +
        Real.log Q * ∑ j ∈ Finset.range (2 * E.sumR), (E.toData.saturatedHull (j + 1)).degree +
        ((2 * E.sumR : ℕ) : ℝ) * m := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, hSeqEqRange, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hrhs, ← hD, IntegralBiUnionFinsetVolumeRealIocTheory.valueEqZero_324 h E] at hsum
  have hΓ := htop E
  have torsionPoints := IntegralBiUnionFinsetVolumeRealIocTheory.rangeBound_6 h E
  have hoff := IntegralBiUnionFinsetVolumeRealIocTheory.oneNeZeroSupportMonomial h E hg hQ
  have hNatDegreeEqNatDegreeComp := IntegralBiUnionFinsetVolumeRealIocTheory.distBound_66 h E (p := ((Q : L), 1)) hoff.1
  rw [E.toData.stepIdentityUnusedVariablesEq hoff] at hNatDegreeEqNatDegreeComp
  have elimNode : ∀ v, (-(E.g v 0 1), E.g v 0 0) = (-((v : ℕ) : L), (1 : L)) := fun v => by
    simp [IntegralBiUnionFinsetVolumeRealIocTheory.aevalIdentityIdentity_6 h E hg]
  simp only [elimNode] at hNatDegreeEqNatDegreeComp
  have hMulLeMulOfNonnegLeftIdentity_18 := mul_le_mul_of_nonneg_left (torsionPoints.trans hNatDegreeEqNatDegreeComp) hL
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hToNNRealEqBy_2 : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hMulIdentity_21 : (E.sumR : ℝ) = k * R := by exact_mod_cast hCardLeR
  have coeffCondition_100 : (E.H : ℝ) = k := by exact_mod_cast hH
  obtain ⟨hCardEqBy_9, hA0Impl, hB0, hk3, hR2Impl, hValueEqZero_15⟩ := IntegralBiUnionFinsetVolumeRealIocTheory.addLePow_16 hd1Impl hk1Impl hToNNRealEqBy_2
  set Λ : ℝ := Real.log (4 * d * (k : ℝ) ^ 2 * R) with hΛ
  have hValueNonneg_23 : 0 ≤ Λ := Real.log_nonneg hCardEqBy_9
  have hLogLeAdd_3 : Real.log (2 * E.H * ((E.sumR : ℝ) + 1)) ≤ Λ := by
    rw [coeffCondition_100, hMulIdentity_21]; exact Real.log_le_log (by positivity) hA0Impl
  have hLogBound_43 : Real.log (4 * d * ((E.sumR : ℝ) + 1)) ≤ 2 * Λ := by
    rw [hMulIdentity_21, hΛ, ← Real.log_rpow (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hB0
  have hcast : ((2 * E.sumR : ℕ) : ℝ) = 2 * (E.sumR : ℝ) := by push_cast; ring
  rw [hcast] at hsum
  have hsq : (E.sumR : ℝ) ^ 2 = (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by rw [hMulIdentity_21]; ring
  have hClosedBallMembership : 0 ≤ (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by positivity
  have hX : (k : ℝ) ^ 2 * (R : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 * (R : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hk3 (by positivity)
  have hA : c2 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * ((E.sumR : ℝ) + 1)) ≤ c2 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ := by
    rw [hsq]
    calc c2 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (2 * E.H * ((E.sumR : ℝ) + 1))
        ≤ c2 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Λ := mul_le_mul_of_nonneg_left hLogLeAdd_3 (mul_nonneg hc2Impl hClosedBallMembership)
      _ ≤ c2 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hc2Impl) hValueNonneg_23
  have hLogNonneg : 0 ≤ Real.log (4 * d * ((E.sumR : ℝ) + 1)) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ E.sumR := Nat.cast_nonneg _
    nlinarith)
  have hB1 := IntegralBiUnionFinsetVolumeRealIocTheory.addBound_99 hc1 (by positivity) hMulIdentity_21 (by rw [hMulIdentity_21]; exact hR2Impl) hLogNonneg hLogBound_43
  have hPowIdentity_199 : ((k : ℝ) * R) ^ 2 = (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by ring
  rw [hPowIdentity_199] at hB1
  have hB : 2 * (E.sumR : ℝ) * m ≤ 8 * c1 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ := by
    rw [hm]
    refine hB1.trans ?_
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ 8 * c1)) hValueNonneg_23
    linarith [this]
  have hC : (c2 + 8 * c1) * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ ≤ algebraMapInProof * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAlgebraMapLeT (by positivity)) hValueNonneg_23
  have hC' : algebraMapInProof * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ = algebraMapInProof * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Λ := by ring
  have hAB : c2 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ + 8 * c1 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ =
      (c2 + 8 * c1) * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ := by ring
  show h.heightImpl (E.ringHomBound ((Q : L), 1)) ≤ ∑ v, h.heightImpl (E.z v) +
      Real.log Q * (∑ v, conePairing (E.z v) (E.saturatedFiltration.fiber (-((v : ℕ) : L), 1)) - radius (E.ringHomBound ((Q : L), 1)) ^ 2) +
      algebraMapInProof * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Λ
  linarith

end SubmoduleMaskElimMaskData

end ZeroFreeHalfPlane.Field
