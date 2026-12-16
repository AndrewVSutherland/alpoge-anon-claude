import P.TranscendenceValuations.CurvePlaces.PointsUniformCondition
import P.TranscendenceValuations.AlgebraicIndependenceCount.ForallMemRangeToSubfield
import P.TranscendenceValuations.CurvePlaces.Hprod
import P.TranscendenceValuations.CurvePlaces.CountableNatEmbedding
import P.TranscendenceValuations.CurvePlaces.MinimalPrimesVanishingIdeal
set_option autoImplicit false

noncomputable section
namespace UniformPoints.IdsDownTheory.Y
open MvPolynomial IntermediateField Set
open DynamicalSetting (AlgebraicClosureCarrier)

theorem uniformPoints_5 (matrixElim_5 : UniformPoints.Y.SubmoduleAevalCondition) (totalDegreeEqTrace : UniformPoints.Y.LieRingLieAlgebraCondition_2) (pow : UniformBounds.NumberFieldSubfieldCondition) (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (down : UniformBounds.SubringContainsSpecialLinear_2) (mNePolynomial : BoundedComplexity.MvPolynomialTotalDegreeCondition_3) (coeffEqSign : BoundedComplexity.SubringEqvCondition)
    (idsInProof : BoundedComplexity.SubringIdealCondition) (ids : BoundedComplexity.AlgebraicIndependentMatrixCondition) : UniformPoints.Y.SubmoduleUniformBoundsCondition_2 := by
  intro natDegreeBound wp
  obtain ⟨C₁, b1Impl, matrixElim_5⟩ := matrixElim_5 natDegreeBound
  obtain ⟨C₂, b2Impl, totalDegreeEqTrace⟩ := totalDegreeEqTrace
  refine ⟨_, fun _ => le_rfl, fun s => ?_⟩
  intro K ι _ _ _ _ _ N T η n hT smImpl hd
  obtain ⟨_, L, _, _, ξ, a', b', W, hξ, -, -, hW, nb, gt⟩ := hd
  have le : W ≤ adjoin K (range ξ) := hW.trans_le (isHomogeneousEqEval ξ a' b')
  clear hW
  obtain ⟨a, ha, a0, rfl⟩ := matrixElim_5 s K ι N T η n hT L ξ hξ W le gt
  obtain ⟨B, g, G, hB, hg, hG, hC⟩ := logHeightBound IsAlgebraicAdjoinSimpleLeIffTheory.W.addBound_29 (b1Impl s)
  obtain ⟨Ω, F, _, _, _, _, _, _, _, _, cl, al, _, e, mapMulMulNeZeroEq, rfl⟩ := algebraMapIdentity η
  obtain ⟨R, M, _, _, _, _, _, _, _, _, _, _, ρ, j, q, d, t, y, z, θ, ω, w, e', rfl, top, hX, aMemIntermediateField, fr, tt, hHe_4, c1, c2, tb, fkImpl, hAdjoinEqTopUnique,
    ⟨P, P0, derivationSubmodule, ePImpl⟩, hw, eq, gt', hEdge⟩ := pre mNePolynomial coeffEqSign idsInProof ids down F mapMulMulNeZeroEq smImpl n hT hξ ha a0 gt nb hB hg hG
  obtain ⟨r, tendstoGtAtTop, h1, h2, -⟩ := UnionSingletonRestrictScalarsTopTheory.V.lead tb.1 P0 derivationSubmodule ePImpl
  obtain ⟨D, d', u, θ', P', d0, explicitBounds_11, submoduleInProof_36, hx, p0, epImpl, l⟩ := totalDegreeEqTrace (BoundedComplexity.U 3 G + 2) AlgebraicClosureCarrier Ω R F M (Fin d) (Fin (N + 1) ⊕ ι) j q t y ω w e' cl al aMemIntermediateField fr
    tt hHe_4 ⟨c1, tb, fkImpl, θ, hAdjoinEqTopUnique, r.1, fun z => tendstoGtAtTop (Subtype.ext z), UnionSingletonRestrictScalarsTopTheory.V.valuationIffMul.2 ⟨h1, Fin.forall_fin_one.2 h2⟩⟩ c2 hw eq gt' hEdge
  obtain ⟨ζ, h3, h4, h5⟩ := fin pow sub (fun E _ _ _ => ValuationLeOneIffPowLePowLeftTheory.Y.supIdentity Ω K E) mapMulMulNeZeroEq top aMemIntermediateField D d0 submoduleInProof_36 (ack_pos 8 _)
    fun L _ _ _ _ => existsIntermediateFieldGeneralType wp aMemIntermediateField tt explicitBounds_11 submoduleInProof_36 hx p0 epImpl l L
  exact ⟨_, hC _ (b2Impl _), ζ, fun i => (hX _).1 (h3 i), fun x h => h4 x fun i => (hX _).2 (h i), h5⟩
end UniformPoints.IdsDownTheory.Y
