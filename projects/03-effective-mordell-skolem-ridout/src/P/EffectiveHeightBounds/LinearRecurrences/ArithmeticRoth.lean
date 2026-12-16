module
public import P.EffectiveHeightBounds.LinearRecurrences.NatDegreeSumLeOfForallLeNatDegree
public import P.EffectiveHeightBounds.LinearRecurrences.TorsionBoundFinrank
public import P.EffectiveHeightBounds.LinearRecurrences.InjectiveHij
public import P.EffectiveHeightBounds.LinearRecurrences.RecurrenceCharPolyHfdeg
public import P.EffectiveHeightBounds.LinearRecurrences.HAOfEq
public import P.EffectiveHeightBounds.LinearRecurrences.IsCompactExistsIsMinOn
public import P.EffectiveHeightBounds.LinearRecurrences.RangeFoldrComputable
public import P.EffectiveHeightBounds.LinearRecurrences.CardFactorial
public import P.EffectiveHeightBounds.LinearRecurrences.UnivImage
public import P.EffectiveHeightBounds.LinearRecurrences.UnfoldFormHeight
public import P.EffectiveHeightBounds.LinearRecurrences.FinrankFinrankPos
public import P.EffectiveHeightBounds.LinearRecurrences.ValueNonnegLogBound
public import P.EffectiveHeightBounds.LinearRecurrences.PushNot
public import P.EffectiveHeightBounds.LinearRecurrences.PolynomialHcont
public import P.EffectiveHeightBounds.LinearRecurrences.HTcardFinrank
public import P.EffectiveHeightBounds.LinearRecurrences.HRootHcont
public import P.EffectiveHeightBounds.LinearRecurrences.HeightIdentity2
public import P.EffectiveHeightBounds.LinearRecurrences.UnivFilter
public import P.EffectiveHeightBounds.LinearRecurrences.FinrankPiFinset
public import P.EffectiveHeightBounds.LinearRecurrences.UnivImage2
public import P.EffectiveHeightBounds.LinearRecurrences.FinrankNatDegree
public import P.EffectiveHeightBounds.SkolemAndPositivity.TorsionOrderTorsionOrderPos
public import P.EffectiveHeightBounds.LinearRecurrences.ExpIdentitySubmodule
public import P.EffectiveHeightBounds.LinearRecurrences.NormPowMetric
public import P.EffectiveHeightBounds.LinearRecurrences.ArithmeticRoth2
public import P.EffectiveHeightBounds.LinearRecurrences.HN

public section

noncomputable section
namespace Arithmetic.Roth.Subspace

theorem hlengthPushNot : NumberFieldStarRingEndCondition_4 :=
  hlength_2 torsionBoundFinrank torsionOrderTorsionOrderPos finrankPiFinset
    hTcardFinrank finrankFinrankPos_14 valueNonnegLogBound expIdentitySubmodule
    pushNotInProof_8 hRootHcont isCompactExistsIsMinOn natDegreeSumLeOfForallLeNatDegree
    polynomialHcont cardFactorial_12 finrankNatDegree

theorem univImageHeightIdentity (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : LiftPositivityCondition A C :=
  arithmeticRoth_101 A C recurrenceCharPolyHfdeg torsionOrderTorsionOrderPos univImage_12
    univImage_16 heightIdentity_11 valueNonnegLogBound unfoldFormHeight
    injectiveHij normPowMetric univFilter_44 hlengthPushNot

theorem univImageHeightIdentity_2 : ComputablePositivityThresholdWith :=
  arithmeticRoth_92 recurrenceCharPolyHfdeg torsionOrderTorsionOrderPos univImage_12
    univImage_16 heightIdentity_11 valueNonnegLogBound unfoldFormHeight
    injectiveHij normPowMetric univFilter_44 hlengthPushNot
    hAOfEq

theorem arithmeticRoth_84 : ComputableInitCondition :=
  hNInProof univImageHeightIdentity_2 rangeFoldrComputable

end Arithmetic.Roth.Subspace
