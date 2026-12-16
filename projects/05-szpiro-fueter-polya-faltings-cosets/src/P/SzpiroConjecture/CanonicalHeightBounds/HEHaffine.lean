module
public import P.SzpiroConjecture.CanonicalHeightBounds.XRepConditionCondition
public import P.SzpiroConjecture.CanonicalHeightBounds.PrimeConditionCondition
public import P.SzpiroConjecture.CanonicalHeightBounds.CorollariesCondition

@[expose] public section

namespace Corollaries

theorem frameInProof_87 (hH : CorollariesCondition_24) (hF : XRepCondition) (hC : IsCoprimeGcdCondition)
    (hA : LogLogMaxCondition) (hI : LinearIndependentMvPolynomial_2) (hD2Impl : CorollariesCondition_57)
    (frameInProof_9 : PrimeMatrixCondition_9) (hN : PrimeIsCoprimeCondition) (hU : CorollariesCondition_188)
    (hL : CorollariesCondition_248) (hP : XRepConditionCondition_3) : InjectiveXRepCondition_2 :=
  frameInProof_77 hH hF hC hA hI hD2Impl frameInProof_9 hN (corollariesInProof_212 hU hL hP)

theorem primeCondition_13 (h0 : ValuationWeierstrassCurveCondition) (h1 : CorollariesCondition_194)
    (h2 : CorollariesCondition_82) (hB : PrimeConditionCondition_21) :
    PrimeCondition_10 ∧ PrimePadicValIntCondition ∧ PrimeCondition_7 :=
  hB h0 (h1 h0) (h2 h0)

theorem hEInProof_3 (hH : CorollariesCondition_24) (hF : XRepCondition) (hC : IsCoprimeGcdCondition)
    (hA : LogLogMaxCondition) (hI : LinearIndependentMvPolynomial_2) (hD2Impl : CorollariesCondition_57)
    (frameInProof_9 : PrimeMatrixCondition_9) (hN : PrimeIsCoprimeCondition) (hU : CorollariesCondition_188)
    (hL : CorollariesCondition_248) (hP : XRepConditionCondition_3) (argumentInProof_21 : XRepConditionCondition_4)
    (h0 : ValuationWeierstrassCurveCondition) (h1 : CorollariesCondition_194) (h2 : CorollariesCondition_82)
    (hB : PrimeConditionCondition_21) (hS : CorollariesCondition_236) (hE : PrimeConditionCondition_16)
    (hEImpl : CorollariesCondition_111) : CorollariesCondition_98 :=
  have hLoc := primeCondition_13 h0 h1 h2 hB
  hEInProof_4 hH (argumentInProof_21 hH.1 hF hC hA)
    (frameInProof_87 hH hF hC hA hI hD2Impl frameInProof_9 hN hU hL hP) hLoc.1 hLoc.2.1 hLoc.2.2 hS
    hE hEImpl

theorem hEInProof_5 (hH : CorollariesCondition_24) (hF : XRepCondition) (hC : IsCoprimeGcdCondition)
    (hA : LogLogMaxCondition) (hI : LinearIndependentMvPolynomial_2) (hD2Impl : CorollariesCondition_57)
    (frameInProof_9 : PrimeMatrixCondition_9) (hN : PrimeIsCoprimeCondition) (hU : CorollariesCondition_188)
    (hL : CorollariesCondition_248) (hP : XRepConditionCondition_3) (argumentInProof_21 : XRepConditionCondition_4)
    (h0 : ValuationWeierstrassCurveCondition) (h1 : CorollariesCondition_194) (h2 : CorollariesCondition_82)
    (hB : PrimeConditionCondition_21) (hS : CorollariesCondition_236) (hE : PrimeConditionCondition_16)
    (hEImpl : CorollariesCondition_111) (hD : CorollariesCondition_164) : CorollariesCondition_463 :=
  corollariesInProof_256
    (hEInProof_3 hH hF hC hA hI hD2Impl frameInProof_9 hN hU hL hP argumentInProof_21 h0 h1 h2 hB hS hE hEImpl) hD

theorem primeConditionFrame (hH : CorollariesCondition_24) (hF : XRepCondition) (hC : IsCoprimeGcdCondition)
    (hA : LogLogMaxCondition) (hI : LinearIndependentMvPolynomial_2) (hD2Impl : CorollariesCondition_57)
    (frameInProof_9 : PrimeMatrixCondition_9) (hN : PrimeIsCoprimeCondition) (hU : CorollariesCondition_188)
    (hL : CorollariesCondition_248) (hP : XRepConditionCondition_3) (argumentInProof_21 : XRepConditionCondition_4)
    (h0 : ValuationWeierstrassCurveCondition) (h1 : CorollariesCondition_194) (h2 : CorollariesCondition_82)
    (hB : PrimeConditionCondition_21) (hS : CorollariesCondition_236) (hT : PrimeConditionCondition_22)
    (rpowNonneg_2 : CorollariesCondition_49) (hRed : PrimeConditionCondition_12) (univInvFun : CorollariesCondition_214) :
    CorollariesCondition_398 :=
  have hLoc := primeCondition_13 h0 h1 h2 hB
  corollariesInProof_342 hH (argumentInProof_21 hH.1 hF hC hA)
    (frameInProof_87 hH hF hC hA hI hD2Impl frameInProof_9 hN hU hL hP) hLoc.1 hLoc.2.1 hLoc.2.2 hS
    hT rpowNonneg_2 hRed univInvFun

theorem frameInProof_81 (hH : CorollariesCondition_24) (hF : XRepCondition)
    (hC : IsCoprimeGcdCondition) (hA : LogLogMaxCondition) (hI : LinearIndependentMvPolynomial_2) (hD2Impl : CorollariesCondition_57)
    (frameInProof_9 : PrimeMatrixCondition_9) (hN : PrimeIsCoprimeCondition) (hU : CorollariesCondition_188)
    (hL : CorollariesCondition_248) (hP : XRepConditionCondition_3) (argumentInProof_21 : XRepConditionCondition_4)
    (h0 : ValuationWeierstrassCurveCondition) (h1 : CorollariesCondition_194) (h2 : CorollariesCondition_82)
    (hB : PrimeConditionCondition_21) (hS : CorollariesCondition_236) (hT : PrimeConditionCondition_22)
    (rpowNonneg_2 : CorollariesCondition_49) (hRed : PrimeConditionCondition_12) (univInvFun : CorollariesCondition_214)
    (boundsInProof : XRepConditionCondition) : CorollariesCondition_439 :=
  corollariesInProof_273
    (primeConditionFrame hH hF hC hA hI hD2Impl frameInProof_9 hN hU hL hP argumentInProof_21 h0 h1 h2 hB hS
      hT rpowNonneg_2 hRed univInvFun) hF boundsInProof

theorem hEInProof_6 (hH : CorollariesCondition_24) (hF : XRepCondition)
    (hC : IsCoprimeGcdCondition) (hA : LogLogMaxCondition) (hI : LinearIndependentMvPolynomial_2) (hD2Impl : CorollariesCondition_57)
    (frameInProof_9 : PrimeMatrixCondition_9) (hN : PrimeIsCoprimeCondition) (hU : CorollariesCondition_188)
    (hL : CorollariesCondition_248) (hP : XRepConditionCondition_3) (argumentInProof_21 : XRepConditionCondition_4)
    (h0 : ValuationWeierstrassCurveCondition) (h1 : CorollariesCondition_194) (h2 : CorollariesCondition_82)
    (hB : PrimeConditionCondition_21) (hS : CorollariesCondition_236) (hE : PrimeConditionCondition_16)
    (hEImpl : CorollariesCondition_111) (hT : PrimeConditionCondition_22)
    (rpowNonneg_2 : CorollariesCondition_49) (hRed : PrimeConditionCondition_12) (univInvFun : CorollariesCondition_214)
    (boundsInProof : XRepConditionCondition) (hInt : CorollariesCondition_180) : CorollariesCondition_386 :=
  corollariesInProof_183 hH (argumentInProof_21 hH.1 hF hC hA)
    (hEInProof_3 hH hF hC hA hI hD2Impl frameInProof_9 hN hU hL hP argumentInProof_21 h0 h1 h2 hB hS hE hEImpl)
    (frameInProof_81 hH hF hC hA hI hD2Impl frameInProof_9 hN hU hL hP argumentInProof_21 h0 h1 h2 hB hS
      hT rpowNonneg_2 hRed univInvFun boundsInProof) hInt

theorem hEHaffine (hH : CorollariesCondition_24) (hF : XRepCondition)
    (hC : IsCoprimeGcdCondition) (hA : LogLogMaxCondition) (hI : LinearIndependentMvPolynomial_2) (hD2Impl : CorollariesCondition_57)
    (frameInProof_9 : PrimeMatrixCondition_9) (hN : PrimeIsCoprimeCondition) (hU : CorollariesCondition_188)
    (hL : CorollariesCondition_248) (hP : XRepConditionCondition_3) (argumentInProof_21 : XRepConditionCondition_4)
    (h0 : ValuationWeierstrassCurveCondition) (h1 : CorollariesCondition_194) (h2 : CorollariesCondition_82)
    (hB : PrimeConditionCondition_21) (hS : CorollariesCondition_236) (hE : PrimeConditionCondition_16)
    (hEImpl : CorollariesCondition_111) (hSM : CorollariesCondition_107) (hM : WeierstrassCurveIsGloballyMinimal_2)
    (hV : WeierstrassCurveVariableChange_2) (haffine : HeightLogHeightCondition)
    (hMin : CorollariesCondition_112) : CorollariesCondition_347 :=
  corollariesInProof_302
    (hEInProof_3 hH hF hC hA hI hD2Impl frameInProof_9 hN hU hL hP argumentInProof_21 h0 h1 h2 hB hS hE hEImpl)
    hSM hM hV hH haffine hMin

end Corollaries
