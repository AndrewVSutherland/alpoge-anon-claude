import Mathlib
import P.TranscendenceValuations.ProjectiveLineMaps.BinaryPolynomial2
import P.TranscendenceValuations.ProjectiveLineMaps.BinaryPolynomial
import P.TranscendenceValuations.ProjectiveLineMaps.NumberFieldIndepConditionCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveLineDynamics

open NumberField

theorem P.isInvertible : mvPolynomialInProof_2.colIdentityMemValuationSubring := fun _ _ _ w _ hp hwp =>
  ⟨fun _ h1 hn => P.oneIdentity_24 w hp hwp h1 hn,
    fun _ _ hdegImpl hwu => P.powBoundInProof_773 w hp hwp hdegImpl hwu⟩

theorem P.binaryPolynomial_3 : mvPolynomialInProof_2.BinaryPolynomialImpl := fun _ _ _ w _ hp hwp _ _ a b hcard => by
  obtain ⟨c, -, -, hc⟩ := BinaryPolynomialImpl w hp hwp Finset.univ (by simpa using hcard) a b
  exact ⟨c, fun i => hc i (Finset.mem_univ i)⟩

theorem P.subIff_36 : mvPolynomialInProof_2.subIff := fun _ _ _ w a b c =>
  ⟨by rw [P.maxIdentity_13, max_comm 1 (w a), max_comm 1 (w b)], P.oneBound_110 w _ _, P.unfoldDimEq w _ _,
    P.uLeMax w _ _ _ (P.valueNeZero_4 b), fun ha => P.subIff_55 w ha⟩

theorem P.mvPolynomialInProof_495 : mvPolynomialInProof_2.distIdentityEqFilter := fun _ _ _ _ _ _ _ _ D Λ a b c => by
  convert distIdentityEqFilter D Λ a b c using 0

theorem P.periodPair_18 : mvPolynomialInProof_2.NumberFieldCondition_12 := fun _ _ _ _ _ _ _ _ Λ => NumberFieldCondition_12 Λ

theorem P.periodPair_20 : mvPolynomialInProof_2.NumberFieldIndepConditionCondition_2 := fun _ _ _ _ _ _ S τ x => NumberFieldIndepConditionCondition_2 S τ x

end ProjectiveLineDynamics
