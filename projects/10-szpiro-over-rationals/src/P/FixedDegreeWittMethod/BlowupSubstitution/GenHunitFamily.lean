module
public import P.EffectiveVojtaInequality.ModelProximityRelations.TaylorExpansion
public import P.FixedDegreeWittMethod.BlowupSubstitution.AlgHomLiftEquiv
public import P.FixedDegreeWittMethod.BlowupSubstitution.RangeNatDegree
public import P.FixedDegreeWittMethod.BlowupSubstitution.Prime
public import P.FixedDegreeWittMethod.BlowupSubstitution.FinsuppSingle
public import P.FixedDegreeWittMethod.BlowupSubstitution.MvPolynomial
public import P.FixedDegreeWittMethod.BlowupSubstitution.MvPolynomial2
public import P.FixedDegreeWittMethod.BlowupSubstitution.SubmoduleMvPolynomial

@[expose] public section

namespace Arithmetic.V.FinitePlaceCoreTheory
open Arithmetic.WittVectorMethod.BlowupSubstitution

theorem genHunitFamily
    (primeCharP_3 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], Arithmetic.WittVectorMethod.CharPAuxiliary.CardCondition_3 p K)
    (family : WittTaylorExpansion.ModelIdealCondition_6) : SideConditionFramesCondition :=
  taylorExpansion_2 (fun p _ => primeCharP_11 p _ (primeCharP_3 p _) (primeCharP_5 p _ rangeNatDegree)
    (primeCharP_6 p _ (primeInProof_4 p) rangeNatDegree) (primeCharP_4 p _ (primeInProof_4 p) rangeNatDegree) (genHunit _)) family

end Arithmetic.V.FinitePlaceCoreTheory
