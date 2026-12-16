module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.HeightEqRange
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogCardLeAdd
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ToFunInl
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.HeightNonneg
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.EHp
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry
namespace OneLeIsGaloisTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem heightBound_11 : ∃ c : ℝ, ∀ {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k), E.subalgebraMvPolynomial (0, 1) →
    h.heightImpl (E.ringHomBound (0, 1)) ≤ ∑ v, h.heightImpl (E.z v) + c * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * (E.sumR + 1)) := by
  obtain ⟨c₁, hc₁, hstepImpl⟩ := HcomapIteSelfTheory.addLeSupportMonomial h
  obtain ⟨c₂, hc₂, htop⟩ := HcomapToFTheory.heightNonneg_5 h
  refine ⟨c₂ + 8 * c₁, fun {k} E h₀ => ?_⟩
  set X : ℝ := Real.log (2 * E.H * (E.sumR + 1)) with hX
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hR0Impl : (0 : ℝ) ≤ E.sumR := Nat.cast_nonneg _
  have hA : 2 * ((E.sumR : ℝ) + 1) ≤ 2 * E.H * (E.sumR + 1) := by nlinarith
  have hB : (0 : ℝ) ≤ 2 * ((E.sumR : ℝ) + 1) := by positivity
  have hsq := pow_le_pow_left₀ hB hA 2
  have hsum : h.heightImpl (E.ringHomBound (0, 1)) =
      ∑ j ∈ Finset.range (2 * E.sumR), -h.onePoint ((E.sections (j + 1)).map (BinaryForms.monomialRow ((0 : L), (1 : L)) (j + 1))) := by
    have h1 := ToFENNRealTheory.heightEqRange h E h₀.1
    rw [BinaryForms.Data.stepIdentityUnusedVariablesEq E.toData h₀] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [RedDisjointEmptyLeftTheory.stepEqAdd E.toData h₀ j]
  have h0 : h.onePoint (E.sections 0) = 0 := by
    have : E.sections 0 = ⊤ := Subtype.ext (Subsingleton.elim _ _)
    rw [this]
    exact Ext.subEqZero_7 h.toExt
  have htermImpl : ∀ j ∈ Finset.range (2 * E.sumR),
      -h.onePoint ((E.sections (j + 1)).map (BinaryForms.monomialRow ((0 : L), (1 : L)) (j + 1))) ≤
        (h.onePoint (E.sections j) - h.onePoint (E.sections (j + 1))) + c₁ * (2 * (E.sumR : ℝ)) * (2 * X) := by
    intro j hj
    have hj' : j + 1 ≤ 2 * E.sumR := Finset.mem_range.1 hj
    have hjR : (j : ℝ) + 1 ≤ 2 * (E.sumR : ℝ) := by exact_mod_cast hj'
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hpos : 0 < 2 * ((j : ℝ) + 1) := by positivity
    have differentiableOnEqExp : Real.log (2 * ((j : ℝ) + 1)) ≤ 2 * X := by
      calc Real.log (2 * ((j : ℝ) + 1)) ≤ Real.log ((2 * E.H * (E.sumR + 1)) ^ 2) :=
            Real.log_le_log hpos (by nlinarith)
        _ = 2 * X := by rw [Real.log_pow, hX]; push_cast; ring
    have hAlgebraMapNeZero : 0 ≤ Real.log (2 * ((j : ℝ) + 1)) := Real.log_nonneg (by linarith)
    have hm : c₁ * ((j : ℝ) + 1) * Real.log (2 * ((j : ℝ) + 1)) ≤ c₁ * (2 * (E.sumR : ℝ)) * (2 * X) := by
      have hmm := mul_le_mul hjR differentiableOnEqExp hAlgebraMapNeZero (by positivity)
      calc c₁ * ((j : ℝ) + 1) * Real.log (2 * ((j : ℝ) + 1))
          = c₁ * (((j : ℝ) + 1) * Real.log (2 * ((j : ℝ) + 1))) := by ring
        _ ≤ c₁ * ((2 * (E.sumR : ℝ)) * (2 * X)) := mul_le_mul_of_nonneg_left hmm hc₁
        _ = c₁ * (2 * (E.sumR : ℝ)) * (2 * X) := by ring
    have hs := hstepImpl E h₀ j
    linarith
  have hSeqEqRange : ∑ j ∈ Finset.range (2 * E.sumR), (h.onePoint (E.sections j) - h.onePoint (E.sections (j + 1))) =
      h.onePoint (E.sections 0) - h.onePoint (E.sections (2 * E.sumR)) :=
    Finset.sum_range_sub' (fun j => h.onePoint (E.sections j)) _
  have hle := Finset.sum_le_sum htermImpl
  rw [Finset.sum_add_distrib, hSeqEqRange, Finset.sum_const, Finset.card_range, nsmul_eq_mul, h0] at hle
  have hcast : ((2 * E.sumR : ℕ) : ℝ) = 2 * (E.sumR : ℝ) := by push_cast; ring
  rw [hcast] at hle
  have ht := htop E
  have e1 : 2 * (E.sumR : ℝ) * (c₁ * (2 * (E.sumR : ℝ)) * (2 * X)) = 8 * c₁ * ((E.sumR : ℝ) ^ 2 * X) := by ring
  have e2 : (c₂ + 8 * c₁) * (E.sumR : ℝ) ^ 2 * X = c₂ * ((E.sumR : ℝ) ^ 2 * X) + 8 * c₁ * ((E.sumR : ℝ) ^ 2 * X) := by
    ring
  have e3Impl : c₂ * (E.sumR : ℝ) ^ 2 * X = c₂ * ((E.sumR : ℝ) ^ 2 * X) := by ring
  rw [hsum, e2]
  rw [e1] at hle
  rw [e3Impl] at ht
  linarith

end OneLeIsGaloisTheory
end ZeroFreeHalfPlane.Field
