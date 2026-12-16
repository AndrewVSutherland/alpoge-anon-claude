import P.CurvesOverFunctionFields.LieDerivativeTraces.ToFunProdGt

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical NNReal

theorem someInProof_4.split (la : DerivationValuationIdentityCondition) {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
    (X : Frame k F) (n : ℤ) (f q : F) : lieSub X n (valuationIdentity_11 X f) q + lieSub X n (valuationIdentity_11 X f) q =
      lieSub X n (valuationIdentity_11 X 1) (lieSub X n (valuationIdentity_11 X (X.x * f)) q) - lieSub X n (valuationIdentity_11 X (X.x * f)) (lieSub X n (valuationIdentity_11 X 1) q) +
        (lieSub X n (valuationIdentity_11 X f) (lieSub X n (valuationIdentity_11 X X.x) q) - lieSub X n (valuationIdentity_11 X X.x) (lieSub X n (valuationIdentity_11 X f) q)) := by
  rw [(la k F X).2.2.1, (la k F X).2.2.1]
  simp [lieSub, X.hD]
  ring

theorem matrixHz : EndConditionCondition_9 := by
  intro cl co la matrixInProof_91 cs k F _ _ _ hc X f D z N ⟨Q, hQ⟩ hp
  have := hc.charZeroInProof
  obtain ⟨z', hz', hD, hD'⟩ : ∃ z' : PlaceImpl k F → F, (∀ P : PlaceImpl k F, P.valuationIdentity (z' P) = 1) ∧ (∀ P ∈ D, z' P = z P) ∧
      ∀ P ∉ D, z' P = P.aevalIff_4 := by
    refine ⟨fun P => if P ∈ D then z P else P.aevalIff_4, fun P => ?_, fun P h => if_pos h, fun P h => if_neg h⟩
    by_cases h : P ∈ D
    · simpa [h] using (hp.1 P h).1
    · simpa [h] using P.evalIdentity_6 cl.ratFunc_3
  let α : F → PlaceImpl k F → ℤ → k := fun g P i => P.aevalEqZero_4 (z' P) i (g * X.D (z' P))
  refine ⟨(castGtDistinct (α 1) (α (X.x * f)) + castGtDistinct (α f) (α X.x)) / 12, fun n hn r q τ hq ⟨e, he, m, hm, hτ⟩ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := cs k F X n z' hz'
  choose T hT subIsSymm using hT
  have := matrixInProof_91 k F _ _ Y n ∅ ⊤ id D e r q _ _ _ _ _ _ _ _ N τ ⟨hn, fun _ _ _ _ h => h, by simp, by simp, by simp, hq.1,
    fun g => by simp [hq.2, coeffIff_2 cl, hG], fun x hx j => ⟨trivial, fun P _ i => ?_⟩, fun v => ?_⟩
    (subIsSymm f) (subIsSymm 1) (subIsSymm X.x) (subIsSymm (X.x * f)) (LinearMap.ext fun g => by simpa [hT] using someInProof_4.split la X n f g)
    (fun P i hi => ((co k F X P _ (hz' P)).2.2.2.2.1 _ _).1 ?_ i hi) ⟨m, fun i => ?_, ?_⟩
  · simp only [Finset.sum_empty, mul_zero, add_zero] at this
    linear_combination this / 12
  · by_cases h : P = x
    · simp [h, hY, hD x hx, (he x hx j).2]
    · rw [if_neg fun c => h c.1]
      exact (hG P 0 _).2 (by simpa [Finsupp.single_eq_of_ne h] using (coeffIff_2 cl).1 (he x hx j).1 P) _
        (by rw [valuationSubringInProof_2]; omega)
  · obtain ⟨g, hg⟩ := ap Q v
    exact ⟨g, fun y hy => hg y fun h => hy (by simp [h, hQ])⟩
  · by_cases h : P ∈ D
    · simpa [h, hD P h] using (hp.1 P h).2
    · simpa [h, hD' P h] using hp.2 P h
  · rw [hT]
    refine (hm i).trans (congrArg _ (Finset.sum_congr rfl fun x hx => ?_))
    simp [hY, hD x hx]
  · refine hτ.trans (congrArg _ (Finset.sum_congr rfl fun x hx => ?_))
    simp [hY, hD x hx, hT]

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
