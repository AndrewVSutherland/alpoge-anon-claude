import P.CurvesOverFunctionFields.LieDerivativeTraces.Split

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical NNReal

theorem matrixPos_9 : EndConditionRedConditionCondition := by
  intro cl co la matrixInProof_91 ssImpl sg L ι _ S f π D z N hD hp
  have := (S.aevalEqAlgebraMap S.pos.some).charZeroInProof
  let α : (∀ i, S.K i) → S.endInProof → ℤ → L := fun g β i => β.2.aevalEqZero_4 (z β) i (g β.1 * (S.X β.1).D (z β))
  let x : ∀ i, S.K i := fun i => (S.X i).x
  refine ⟨(castGtDistinct (α 1) (α (x * f)) + castGtDistinct (α f) (α x)) / 6, fun n hn e r q τ hq he hτ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := ssImpl L S n z fun β => (hp β).1
  choose T hT subIsSymm using hT
  obtain ⟨Γ, existsCastSubmatrix⟩ := sg L ι S n z Y π D e r q hn hY hG ap hD he hq
  have := matrixInProof_91 L _ _ _ Y n _ Γ π D e r q _ _ _ _ _ _ _ _ N τ existsCastSubmatrix (subIsSymm f) (subIsSymm 1) (subIsSymm x) (subIsSymm (x * f))
    (LinearMap.ext fun g => funext fun i => by
      simpa [hT, lieSubValuationIdentity] using someInProof_4.split la (S.X i) n (f i) (g i))
    (fun β i hi => ((co L _ (S.X _) β.2 _ (hp β).1).2.2.2.2.1 _ _).1 (hp β).2 i (by convert hi)) (by
      convert hτ using 1
      simp only [ProdGtCondition, MatrixRangeCondition_2, hY, hT, hkjInProof])
  simp only [hkjInProof]
  push_cast at this ⊢
  linear_combination this / 6

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
