module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.AlgebraMapGe2
public import P.GaloisGeometryBaseChange.FixedSubsystems.Measure
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.Derivation
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ResE
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.AlgebraMapGe3
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.AlgebraMapGe
public import P.GaloisGeometryBaseChange.IntegralBasisCoordinates.AlgebraMapPos
public import P.RationalPointApproximation.RationalPointSteps.ToExt
public import P.GaloisGeometryBaseChange.FixedSubsystems.AlgebraMapGe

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

theorem algebraMapBound_3 (c₀ : ℝ) : ∃ (algebraMapInProof : ℝ) (m0 : ℕ), c₀ ≤ algebraMapInProof ∧ ModelCondition h algebraMapInProof m0 := by
  obtain ⟨c1, h1⟩ := h.algebraMapGe_2
  obtain ⟨c2, h2⟩ := h.measureInProof_4
  obtain ⟨c3Impl, h3⟩ := h.algebraMapGe_7
  obtain ⟨ofNatCond, h4⟩ := h.algebraMapGe
  obtain ⟨ofNatCond_2, h5⟩ := h.algebraMapGe_6
  obtain ⟨dvdRflAlg, h6Impl⟩ := h.algebraMapGe_4
  obtain ⟨dvdRflMk, h7⟩ := h.algebraMapGe_9
  obtain ⟨htFinrankBound, h8Impl⟩ := h.algebraMapGe_8
  obtain ⟨mkHu, h9Impl⟩ := h.algebraMapGe_5
  obtain ⟨valuePosOneNeZero, h10Impl⟩ := h.algebraMapGe_3
  obtain ⟨arithmeticConstantTuple_3, h11Impl⟩ := h.algebraMapGe_10
  obtain ⟨m0, hAddCommIdentity, hm0, h12⟩ := h.algebraMapPos
  have hD : (0 : ℝ) ≤ Fintype.card h.D := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m0 := Nat.cast_nonneg _
  have a0 := abs_nonneg c₀
  have ha := And.intro (And.intro (abs_nonneg c1) (abs_nonneg c2)) (And.intro (abs_nonneg c3Impl) (abs_nonneg ofNatCond))
  have hb := And.intro (And.intro (abs_nonneg ofNatCond_2) (abs_nonneg dvdRflAlg)) (And.intro (abs_nonneg dvdRflMk) (abs_nonneg htFinrankBound))
  have hc := And.intro (And.intro (abs_nonneg mkHu) (abs_nonneg valuePosOneNeZero)) (And.intro (abs_nonneg arithmeticConstantTuple_3) (abs_nonneg hAddCommIdentity))
  obtain ⟨⟨a1, a2⟩, a3, a4Impl⟩ := ha
  obtain ⟨⟨ackBound_2, ackBound_3⟩, a7, ackBound_5⟩ := hb
  obtain ⟨⟨valuationBoundContainsSpecialLe, hMulLeMulOfNonnegLeftIdentity_4⟩, hGcdDvdRightIdentity, hPowIdentity_21⟩ := hc
  set algebraMapInProof : ℝ := 100 + Fintype.card h.D + m0 + |c₀| + (|c1| + |c2| + |c3Impl| + |ofNatCond| + |ofNatCond_2| + |dvdRflAlg| + |dvdRflMk| + |htFinrankBound| + |mkHu| +
    |valuePosOneNeZero| + |arithmeticConstantTuple_3| + |hAddCommIdentity|) with hAlgebraMapLeT
  refine ⟨algebraMapInProof, m0, by linarith [le_abs_self c₀], ?_⟩
  exact
    { hundred := by linarith
      finrankPos := by linarith
      hM0Pos := hm0
      hAlgebraMapBound_2 := by linarith
      filterLocal := h1 algebraMapInProof (by linarith [le_abs_self c1])
      box := h2 algebraMapInProof (by linarith [le_abs_self c2])
      multiplicityLeMul := h3 algebraMapInProof (by linarith [le_abs_self c3Impl])
      subInProof_19 := h4 algebraMapInProof (by linarith [le_abs_self ofNatCond])
      algebraMapInProof_20 := h5  algebraMapInProof (by linarith [le_abs_self ofNatCond_2])
      node := h6Impl algebraMapInProof (by linarith [le_abs_self dvdRflAlg])
      algebraMapInProof_18 := h7 algebraMapInProof (by linarith [le_abs_self dvdRflMk])
      algebraMapInProof_21 := h8Impl algebraMapInProof (by linarith [le_abs_self htFinrankBound])
      goodReduction := h9Impl algebraMapInProof (by linarith [le_abs_self mkHu])
      cover := h10Impl algebraMapInProof (by linarith [le_abs_self valuePosOneNeZero])
      house := h11Impl algebraMapInProof (by linarith [le_abs_self arithmeticConstantTuple_3])
      short := h12 algebraMapInProof (by linarith [le_abs_self hAddCommIdentity]) }

end SubmoduleMaskElimMaskData

end ZeroFreeHalfPlane.Field
