module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.FixedSubsystems.Measure
public import P.GaloisGeometryBaseChange.FixedSubsystems.DisjointIdentity
public import P.GaloisReductionEstimates.RationalPointHeights.InfinitePlaceEqZero
public import P.GaloisGeometryBaseChange.FixedSubsystems.DistBound
public import P.GaloisGeometryBaseChange.FixedSubsystems.PolynomialIffLeHeight

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

namespace SubmoduleMaskElimMaskData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem algebraMapGe_8 : ∃ c : ℝ, ∀ algebraMapInProof ≥ c, h.HeightDisjointCondition algebraMapInProof := by
  obtain ⟨C, hC⟩ := DisjointUnionRightRenamingTheory.polynomialIffLeHeight h
  refine ⟨C, fun algebraMapInProof hAlgebraMapLeT => ?_⟩
  intro S₀ R B κ δ J I' hCardIdentity_4 realInProof_63 hJImpl hB hDisjointIdentity_3 hR hB0 hκ hOneStrictBound_3 hδ hMulBound_30
  have hs : 0 < (B + 3) / κ := div_pos (by linarith) hκ
  have hEquivIdentity : 3 ≤ (B + 3) / κ := by
    rw [le_div_iff₀ hκ]
    linarith
  have hκs : κ * ((B + 3) / κ) = B + 3 := by field_simp
  have hinv : κ / (B + 3) = 1 / ((B + 3) / κ) := by rw [one_div_div]
  have hAddEqBy_74 : StepLogCondition S₀ δ (R + 1) := by
    obtain ⟨h1, h2, h3⟩ := realInProof_63
    refine ⟨h1, ?_, fun a ha => h3 a (by linarith)⟩
    exact top_le_iff.1 (h2 ▸ S₀.anti (by linarith))
  obtain ⟨subringMvPolynomial, ⟨hdisjInProof_5, hdisjInProof_3, K, hK, hKI⟩, hOneDivDiv_2, hOneDivDiv, hminImpl⟩ :=
    DisjointUnionRightRenamingTheory.distBound_167
      {u : h.W.M.F | h.RangeStepCondition u ∧ StepLogCondition u δ (R + 1) ∧ ∃ K : Finset MixedAlphabetIndex, ResidueGeometry.RenamingDisjointCondition K u ∧ Disjoint K I'}
      h.heightImpl (fun u hu => h.heightNonneg hu.1) ⟨hCardIdentity_4, hAddEqBy_74, J, hJImpl, hDisjointIdentity_3.symm⟩ hB hs
  refine ⟨subringMvPolynomial, hdisjInProof_5, hdisjInProof_3, ⟨K, hK, hKI⟩, ?_, hOneDivDiv_2, fun x hx hxm hxI hx0 => ?_⟩
  · have hd : dist subringMvPolynomial S₀ * ((B + 3) / κ) ≤ κ * ((B + 3) / κ) := by
      rw [hκs]
      nlinarith [dist_nonneg (x := subringMvPolynomial) (y := S₀)]
    exact le_of_mul_le_mul_right hd hs
  · have := hC subringMvPolynomial R ((B + 3) / κ) δ K I' hdisjInProof_5 hdisjInProof_3 hK hKI hR hEquivIdentity hδ (hinv ▸ hMulBound_30)
      (fun u hu1 hu2 hu3 => hminImpl u ⟨hu1, hu2, hu3⟩) x hx hxm hxI (hinv ▸ hx0)
    have hl : 0 ≤ R * Real.log (2 * R / δ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hm := mul_le_mul_of_nonneg_right hAlgebraMapLeT hl
    nlinarith

end SubmoduleMaskElimMaskData

end ZeroFreeHalfPlane.Field
