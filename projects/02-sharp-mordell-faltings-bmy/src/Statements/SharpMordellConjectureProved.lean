import Statements.SharpMordellConjectureDefinitions
import P.PointedCurveHeights.FamilyHeightBounds.SharpMordellAllWithAck
import P.PointedCurveHeights.FamilyHeightBounds.SharpMordellDiscNestedBound
import P.PointedCurveHeights.CurvesDiscsAndForms.EvalTaylor
import P.PointedCurveHeights.CurvesDiscsAndForms.PairHeightDiagonal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace SharpMordellConjectureProof

theorem statement_eq_proof_type : _root_.SharpMordellConjecture.Statement ↔
    (((type_of% @_root_.Arithmetic.SmoothCurve.sharpMordellExplicit_ack) ∧
      (type_of% @_root_.Arithmetic.SmoothCurve.sharpMordellAllWith_ack)) ∧
    ((type_of% @_root_.Arithmetic.SmoothCurve.psiExists) ∧
      (type_of% @_root_.Arithmetic.SmoothCurve.sharpMordellAll) ∧
      (type_of% @_root_.Arithmetic.SmoothCurve.finiteBad)) ∧
    ((type_of% @_root_.Arithmetic.SmoothCurve.complete) ∧
      (type_of% @_root_.Arithmetic.SmoothCurve.comparable) ∧
      (type_of% @_root_.Arithmetic.SmoothCurve.psiOfOne) ∧
      (type_of% @_root_.Arithmetic.SmoothCurve.sharpMordellAllWith_nestedBound)) ∧
    ((type_of% @_root_.Arithmetic.SmoothCurve.discIsPsi) ∧
      (type_of% @_root_.Arithmetic.SmoothCurve.sharpMordellDisc_nestedBound) ∧
      (type_of% @_root_.Arithmetic.SmoothCurve.discsOfWeil) ∧
      (type_of% @_root_.Arithmetic.SmoothCurve.isGLB_discHeight)) ∧
    ((type_of% @_root_.Arithmetic.SmoothCurve.sharpMordellWith_ack) ∧
      (type_of% @_root_.Arithmetic.SmoothCurve.discMordell_ack) ∧
      (type_of% @_root_.Arithmetic.SmoothCurve.heightAckermannBounds) ∧
      (type_of% @_root_.Arithmetic.SmoothCurve.canonicalAckermannBounds) ∧
      (type_of% @_root_.Arithmetic.SmoothCurve.divisorAckermannBounds)) ∧
    ((type_of% @_root_.Arithmetic.SmoothCurve.weilOfDiscs) ∧
      (type_of% @_root_.Arithmetic.SmoothCurve.psiFibre) ∧
      (type_of% @_root_.Arithmetic.SmoothCurve.sharpMordell)) ∧
    ((type_of% @_root_.Arithmetic.SmoothCurve.pointedHeight) ∧
      (type_of% @_root_.Arithmetic.SmoothCurve.divisorForms) ∧
      (type_of% @_root_.Arithmetic.SmoothCurve.splittingProperties)) ∧
    ((type_of% @_root_.Arithmetic.MilnorWood.pointHeightDiagonal) ∧
      (type_of% @_root_.Arithmetic.MilnorWood.pairHeightDiagonal))) :=
  and_congr OneOfToNodalFamilyTheory.rootIff_14
    (and_congr OneOfToNodalFamilyTheory.rootIff_16
    (and_congr OneOfToNodalFamilyTheory.rootIff_12
    (and_congr OneOfToNodalFamilyTheory.iffRootSharpMordellConjecture_2
    (and_congr OneOfToNodalFamilyTheory.rootIff_9
    (and_congr OneOfToNodalFamilyTheory.rootIff_15
    (and_congr OneOfToNodalFamilyTheory.iffRootSharpMordellConjecture
    OneOfToNodalFamilyTheory.rootIff_13))))))

theorem theoremProved : SharpMordellConjecture.Statement :=
  statement_eq_proof_type.mpr ⟨⟨@_root_.Arithmetic.SmoothCurve.sharpMordellExplicit_ack, @_root_.Arithmetic.SmoothCurve.sharpMordellAllWith_ack⟩,
    ⟨@_root_.Arithmetic.SmoothCurve.psiExists, @_root_.Arithmetic.SmoothCurve.sharpMordellAll, @_root_.Arithmetic.SmoothCurve.finiteBad⟩,
    ⟨@_root_.Arithmetic.SmoothCurve.complete, @_root_.Arithmetic.SmoothCurve.comparable, @_root_.Arithmetic.SmoothCurve.psiOfOne, @_root_.Arithmetic.SmoothCurve.sharpMordellAllWith_nestedBound⟩,
    ⟨@_root_.Arithmetic.SmoothCurve.discIsPsi, @_root_.Arithmetic.SmoothCurve.sharpMordellDisc_nestedBound, @_root_.Arithmetic.SmoothCurve.discsOfWeil, @_root_.Arithmetic.SmoothCurve.isGLB_discHeight⟩,
    ⟨@_root_.Arithmetic.SmoothCurve.sharpMordellWith_ack, @_root_.Arithmetic.SmoothCurve.discMordell_ack, @_root_.Arithmetic.SmoothCurve.heightAckermannBounds, @_root_.Arithmetic.SmoothCurve.canonicalAckermannBounds, @_root_.Arithmetic.SmoothCurve.divisorAckermannBounds⟩,
    ⟨@_root_.Arithmetic.SmoothCurve.weilOfDiscs, @_root_.Arithmetic.SmoothCurve.psiFibre, @_root_.Arithmetic.SmoothCurve.sharpMordell⟩,
    ⟨@_root_.Arithmetic.SmoothCurve.pointedHeight, @_root_.Arithmetic.SmoothCurve.divisorForms, @_root_.Arithmetic.SmoothCurve.splittingProperties⟩,
    ⟨@_root_.Arithmetic.MilnorWood.pointHeightDiagonal, @_root_.Arithmetic.MilnorWood.pairHeightDiagonal⟩⟩

end SharpMordellConjectureProof
