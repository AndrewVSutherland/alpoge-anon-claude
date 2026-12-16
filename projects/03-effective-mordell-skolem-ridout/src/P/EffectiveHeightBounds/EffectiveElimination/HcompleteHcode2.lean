module
public import P.EffectiveHeightBounds.EffectiveElimination.KeyTotalDegree
public import P.EffectiveHeightBounds.EffectiveElimination.ZeroLeTransLt
public import P.EffectiveHeightBounds.EffectiveElimination.MvPolynomialCastRingHom
public import P.EffectiveHeightBounds.EffectiveElimination.HprimHsize
public import P.EffectiveHeightBounds.EffectiveElimination.HprimOut
public import P.EffectiveHeightBounds.EffectiveElimination.ComputablePrimrec
public import P.EffectiveHeightBounds.EffectiveElimination.SupportIdentity
public import P.EffectiveHeightBounds.EffectiveElimination.IdealFiniteMinimalPrimesOfIs
public import P.EffectiveHeightBounds.EffectiveElimination.SubmonoidMvPolynomial
public import P.EffectiveHeightBounds.EffectiveElimination.IntermediateFieldAdjoin
public import P.EffectiveHeightBounds.EffectiveElimination.AevalNatDegree
public import P.EffectiveHeightBounds.EffectiveElimination.HcharMvPolynomial
public import P.EffectiveHeightBounds.EffectiveElimination.MvPolynomialRename
public import P.EffectiveHeightBounds.EffectiveElimination.HcharHshape
public import P.EffectiveHeightBounds.EffectiveElimination.HcertCore
public import P.EffectiveHeightBounds.EffectiveElimination.HconstAppendNil
public import P.EffectiveHeightBounds.PrimrecPolynomials.ConstIdentityLam
public import P.EffectiveHeightBounds.EffectiveElimination.HcompleteHcode

@[expose] public section

namespace Arithmetic.AbelianHeights

theorem dependentInProof_12 :
    MvPolynomialAevalCondition_23 dependentInProof_6 dependentInProof_4 :=
  arithmeticAbelianHeights_152 keyTotalDegree zeroLeTransLt_2
    mvPolynomialCastRingHom_4 hprimHsize

theorem computableCondition_112 : ComputableCondition_91 :=
  primrecToComp_5 keyTotalDegree zeroLeTransLt_2
    mvPolynomialCastRingHom_4 hprimHsize

theorem hprimOutGt :
    PrimeSubfieldCondition_23 (dependentInProof_2 dependentInProof_6)
      (dependentInProof dependentInProof_6 dependentInProof_4) (fun _ _ => 0) :=
  arithmeticAbelianHeightsGt_3 keyTotalDegree zeroLeTransLt_2
    mvPolynomialCastRingHom_4 hprimHsize hprimOut

theorem computableCondition_86 : ComputableCondition_40 :=
  computablePrimrec keyTotalDegree zeroLeTransLt_2
    mvPolynomialCastRingHom_4 hprimHsize hprimOut

theorem hcompleteHcode_2 : DeltaFoldrCondition :=
  hcompleteHcode constIdentityLam supportIdentity_19
    idealFiniteMinimalPrimesOfIs submonoidMvPolynomial intermediateFieldAdjoin_37
    aevalNatDegree hcharMvPolynomial keyTotalDegree
    zeroLeTransLt_2 mvPolynomialRename_11 hcharHshape
    hcertCore hconstAppendNil

end Arithmetic.AbelianHeights
