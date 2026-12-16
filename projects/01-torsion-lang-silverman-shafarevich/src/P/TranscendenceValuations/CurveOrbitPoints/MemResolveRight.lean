import P.TranscendenceValuations.CurveOrbitPoints.SumEqLinearIndependent
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.CurveOrbitUltraproduct
open MvPolynomial IntermediateField FunctionFieldHeights
open ValuationHeightToolkit (totalDegreeEqAeval)
variable {κ : Type} [Field κ]

theorem memResolveRight (analyticAtInr : ∀ {κ : Type} [Field κ] {f : EncPrimrecCondition κ 2} {Y : Set (ContainsSpecialLinearCardCondition_6 → κ)}, AddSubmonoidIsHomogeneousCondition_2 f → SubmoduleCondition_10 Y → NumberFieldSubringCondition f Y → False) : PullCondition_3 := fun existsMonicNatDegree mem submoduleConditionPullCondition_2 submoduleConditionPullCondition_3 submoduleConditionPullCondition κ Ω _ _ _ _ _ _ f d2 P p φ e N Z₂ O kt Y nu smImpl cl totalDegreeIffEval tt fx => by
  have valuationIdentity_7 := fun h => analyticAtInr h totalDegreeIffEval fx
  have aevalEqZero := fun h => (submoduleConditionPullCondition κ f d2 kt Y cl h totalDegreeIffEval tt).resolve_right valuationIdentity_7
  have fj := (SubfieldWittVectorCondition.totalDegreeEqM f.isHomogeneousInProof_2 f.valueNeZero_18).1
  by_cases h : SubElimCondition f f.arithmeticEqMvPolynomial
  · exact aevalEqZero ((existsMonicNatDegree κ f d2 h).resolve_right valuationIdentity_7)
  obtain ⟨E, hE, contDiffAtInProof, oneLeMulOfOneLeOfOneLe_2⟩ : ∃ E, Prime E ∧ E ∣ f.arithmeticEqMvPolynomial ∧ ¬ SubElimCondition f E := by
    by_contra! c
    exact h ⟨fj, fun E a b => (c E a b).2 E a dvd_rfl⟩
  by_cases v : ∀ j, N j {a | aeval (p j a) E = 0}
  swap
  · obtain ⟨j, v⟩ := not_forall.1 v
    obtain ⟨b, hb⟩ := submoduleConditionPullCondition_3 κ Ω f d2 P p φ e N Z₂ E j nu hE contDiffAtInProof oneLeMulOfOneLeOfOneLe_2 v
    exact aevalEqZero ((mem κ f d2 b E hb).resolve_left oneLeMulOfOneLeOfOneLe_2)
  have k : ∀ i j, N j {a | aeval (p j a) ((f.pow i).pull E) = 0} := fun i => by
    induction i with
    | zero => rwa [EncPrimrecCondition.ackMembershipIdentity_2, EncPrimrecCondition.ackMembershipEqA]
    | succ i ih =>
      refine fun j => nu.mono j _ _ (fun a ha => ?_) ((nu.pre j _).1 (ih (j + 1)))
      obtain ⟨c, hc⟩ := nu.app j a
      rw [add_comm i 1, pullIdentity_17, f.fIdentity_7] at ha
      exact (congrArg (aeval · _) hc).trans ((mvPolynomialIdentity_14 ((f.pow i).pullIsHomogeneous (fj.actionInProof contDiffAtInProof).2) c _).trans
        (mul_eq_zero_of_right _ ((f.aevalIdentity_22 _ _).symm.trans ha)))
  have k' : ∀ u j, N j {a | aeval (p j a) (∏ i ∈ Finset.range u, (f.pow i).pull E) = 0} := fun u j => by
    induction u with
    | zero => exact nu.mono j _ _ (fun a ha => absurd ((map_one _).symm.trans ha) one_ne_zero) (v j)
    | succ u ih =>
      rw [Finset.prod_range_succ]
      exact nu.mono j _ _ (fun a ha => mul_eq_zero.1 ((map_mul _ _ _).symm.trans ha)) (nu.union j _ _ ih (k u j))
  exact (valuationIdentity_7 (submoduleConditionPullCondition_2 κ f d2 _ O E smImpl hE (fj.actionInProof contDiffAtInProof) oneLeMulOfOneLeOfOneLe_2 fun A n u ⟨w, hw⟩ j => nu.mono j _ _ (fun a ha => eq_zero_of_pow_eq_zero
    (n := n) ((map_pow _ _ _).symm.trans ((congrArg _ hw).trans ((map_mul _ _ _).trans (mul_eq_zero_of_left ha _))))) (k' u j))).elim


end ProjectiveDynamics.CurveOrbitUltraproduct
