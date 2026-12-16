import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction

section

noncomputable section

namespace ExplicitBounds.NumberFieldAbc.IsLocalRingIsAdicCompleteCondition

namespace ArithmeticSubmoduleMatrixCondition_3

open MvPolynomial WittVectorDegrees

section wittVector_124

def stepTerminationBy {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then stepTerminationBy step k else 0) j
termination_by j

theorem stepIdentity_26 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (hstepImpl : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    stepTerminationBy step j = step (stepTerminationBy step) j := by
  rw [stepTerminationBy]
  exact hstepImpl _ _ _ fun k hk => by simp [hk]

end wittVector_124

section Degree

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem pderivEqZero {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hb))
  have e := tsub_add_cancel_of_le (tsub_le_self : b - Finsupp.single i 1 ≤ b)
  conv_rhs => rw [← e]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

end Degree

section Basic

theorem subsemiringDepEqCoeff {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (subsemiringDep.algebraicIndependentEqZero j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl

end Basic

end ArithmeticSubmoduleMatrixCondition_3

end ExplicitBounds.NumberFieldAbc.IsLocalRingIsAdicCompleteCondition
