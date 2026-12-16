import P.MilnorWoodMethod.RootMonodromy.Curves

open Set Arithmetic.MilnorWood.Order Arithmetic.MilnorWood.TranspositionSystems Arithmetic.MilnorWood.RootMonodromy

namespace Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition

variable {k d n : ℕ}

private lemma notClosedUniv (hW : ForAllDataGenCondition) (hF : IsDiagCardCondition) (Q : SchemeBranchSmoothCurveIntegralData k (d + 2)) (u : ValuationCondition k (d + 2))
    (v : Fin k) : ¬ClosedImpl (Q.ε u) .univ v := by
  intro hvImpl
  have hEdgesIdentity : IsDiagUnivCondition (Q.ε u) := (Q.edges u).1
  have hallImpl : ∀ w, ClosedImpl (Q.ε u) .univ w := by
    intro w
    obtain ⟨m, hm⟩ := hEdgesIdentity.2 v w
    obtain ⟨n, hn, hn1⟩ := hvImpl
    refine ⟨n, hn, ?_⟩
    have L := hW d (Fin k) (Q.ε u) v
    have hVIdentity : subalgebraMatrixInl (Q.ε u) v (cardLeAdd .univ ^ n) = v := by
      rw [← (L.2.2.2.2 (cardLeAdd .univ ^ n)).2.1, hn1, L.2.1]
    have e1 := ((L.2.2.2.2 (cardLeAdd .univ ^ n)).1 (cardLeAdd .univ ^ m)).2
    have e2 := ((L.2.2.2.2 (cardLeAdd .univ ^ m)).1 (cardLeAdd .univ ^ n)).2
    rw [hVIdentity, hn1, one_mul] at e1
    rw [hm, ← pow_mul_comm, e1] at e2
    exact (mul_eq_left.mp e2.symm)
  have h := (hF d (Fin k) (Q.ε u) .univ hEdgesIdentity.1).2 hallImpl
  have hc : 0 < cardQuotInProof_2 (Q.ε u) (Finset.univ : Finset (Fin (d + 2))) := by
    unfold cardQuotInProof_2
    have : Nonempty (Quot fun v w => subalgebraMatrixInl (Q.ε u) v (cardLeAdd (Finset.univ : Finset (Fin (d + 2)))) = w) :=
      ⟨Quot.mk _ ⟨0, Q.pos⟩⟩
    exact Nat.card_pos
  have hk := Q.genusImpl
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

private lemma existsOrderDualNumber (hE : OrderDualNumberCondition) (Q : AllAllEqColData k d n) (u : AtTopMeasureCondition k (d + 2) n) :
    ∃ π : Order.DualNumberInProof (d + n + 2) →* Order.DualNumberInProof (d + 2),
      (∀ S, π (cardLeAdd S) = cardLeAdd {i | Q.j u i ∈ S}) ∧
      ∀ v g, subalgebraMatrixInl (Q.ε u.aevalEqAlgebraMap) v (π g) = subalgebraMatrixInl (Q.ε' u) v g ∧
        endInProof_2 (Q.ε u.aevalEqAlgebraMap) v (π g) = π (endInProof_2 (Q.ε' u) v g) := by
  obtain ⟨π, _σ, hExtend_2, hExtend, hclImpl, hvImpl⟩ := hE d (d + n) (Fin k) (Q.j u) (Q.ε u.aevalEqAlgebraMap) (Q.ε' u) (Q.extend u)
  exact ⟨π, hclImpl, fun v g => (hvImpl v).1 g⟩

open Classical in
theorem curvesCondition_16 : CurvesCondition_3 := by
  intro fieldEqCorollaries filterTop_3 curvesCondition k d n Q
  refine ⟨?_, fun u => ?_⟩
  · have hQ := (curvesCondition k (d + 2) n (d + n + 2) Q.pos (by omega)).1
    refine continuous_induced_rng.2 ?_
    have heq : (Subtype.val ∘ Q.all) = (valuationLtOne_7 (d + n + 2)) ∘ Subtype.val := by
      funext u
      exact Q.all_eq u
    rw [heq]
    exact (continuousOn_univ.mp hQ.continuousOn).comp continuous_subtype_val
  obtain ⟨π, hclImpl, hπ⟩ := existsOrderDualNumber filterTop_3.erase Q u
  have hEdgesIdentity : IsDiagUnivCondition (Q.ε u.aevalEqAlgebraMap) := (Q.edges u.aevalEqAlgebraMap).1
  have huniv : π (cardLeAdd .univ) = cardLeAdd .univ := by
    rw [hclImpl]
    congr 1
    ext i
    simp
  have hNeInProof : ∀ v, ¬ClosedImpl (Q.ε u.aevalEqAlgebraMap) .univ v :=
    notClosedUniv fieldEqCorollaries.orderFilter.cardEqPos fieldEqCorollaries.orderFilter.arithmeticCondition_12 Q.toSchemeBranchSmoothCurveIntegralData u.aevalEqAlgebraMap
  refine ⟨fun v w => ?_, fun v => ⟨hNeInProof v, ?_⟩, fun a b h v hadm => ?_⟩
  · obtain ⟨m, hm⟩ := hEdgesIdentity.2 v w
    exact ⟨m, by rw [← (hπ v _).1, map_pow, huniv, hm]⟩
  · rintro ⟨m, hm0, hm⟩
    exact hNeInProof v ⟨m, hm0, by rw [← huniv, ← map_pow, (hπ v _).2, hm, map_one]⟩
  · have hM := (Q.edges u.aevalEqAlgebraMap).2.2 a b h v hadm
    refine hM.trans ?_
    rw [← (hπ v _).1, hclImpl]
    congr 2
    ext i
    simp [LamCountableCondition.at, Q.branch u i]

end Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
