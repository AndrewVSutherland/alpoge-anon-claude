import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.Base
import P.EffectiveAbelianVarieties.SectionEvaluation.DenseRangeDenseRangeCast
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.DotProductAddDifferentiableOn
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.DotProductAddDifferentiableOn
import P.EffectiveAbelianVarieties.ComplexTori.SymEvenTwo
import P.EffectiveAbelianVarieties.ComplexUniformization.AddSubgroupTor
set_option autoImplicit false

theorem CanonicalHeights.P.canonicalHeights_24 : CanonicalHeights.RangeAddSubmonoidCondition := by
  intro h e W c ε θ minpolyIdentity T _ x τ ρ P
  obtain ⟨a1, a2, a3, a4Impl, ackBound_2⟩ := CanonicalHeights.P.IsTopologicalAddGroupDenseRangeTheory.sMemEval e (F := ThetaCharacteristics.K.inlIdentity 4 W)
    (continuous_pi fun b => (ThetaCharacteristics.K.OpensDifferentiableAtToMulData.continuousInProof (ThetaCharacteristics.K.OpensDifferentiableAtToMulData.algebraicIndependentEqZero minpolyIdentity.sg (ThetaCharacteristics.K.subringMvPolynomial.differentiableAtGtTop minpolyIdentity.sg) (ThetaCharacteristics.K.mvPolynomialEqAeval b))).comp (continuous_const_smul _)) (ComplexTori.T.inlIdentity_11 minpolyIdentity.sg).ne (r := ChartsAndUniformization.existsEncArr)
    (CanonicalHeights.P.IsTopologicalAddGroupDenseRangeTheory.den (Fin h)) (fun a b => ⟨Prod.ext (funext fun i => Rat.cast_add _ _) (funext fun i => Rat.cast_add _ _),
      Prod.ext (funext fun i => Rat.cast_sub _ _) (funext fun i => Rat.cast_sub _ _)⟩) (fun t v => ρ t = v)
    (fun t => (QuotientAddGroup.mk_surjective (ρ t)).imp fun _ k => k.symm)
    (fun a b v v' p q => ⟨(map_add ρ a b).trans (congrArg₂ (· + ·) p q), (map_sub ρ a b).trans (congrArg₂ (· - ·) p q)⟩) P.val
    (fun a b v v' s p q k => P.inj (by
      obtain ⟨l, rfl⟩ := ComplexTori.T.RingAutSumUpdateOfMemTheory.inj minpolyIdentity.sg k
      exact (p.trans (QuotientAddGroup.mk_add_of_mem _ (AddSubgroup.subset_closure ⟨l, rfl⟩))).trans q.symm)) P.tor
    (ξ := ChartsAndUniformization.subIffIdeal 4 ε θ) (c := c) fun a => funext (ThetaConstants.lab_2.inlIdentityEqMul minpolyIdentity a)
  have k : ∀ (L : CanonicalHeights.matrixInProof_18 (ThetaCharacteristics.K.toLexInProof (Fin h) 4)) y y', CanonicalHeights.castGtNeSec L y y' = fun q => ∑ w, L q w * ((∏ i, y (w.1 i)) * ∏ i, y' (w.2 i)) := fun L y y' => funext fun q => by
    simp only [CanonicalHeights.castGtNeSec, Matrix.mulVec, dotProduct, CanonicalHeights.evalEqSum, CanonicalHeights.optionEquivLeftEqZero]
  refine ⟨a1, a2, fun b n p t => a3 b n p fun a => t _ ⟨a, rfl⟩, fun L t => ⟨a4Impl, fun a b => ?_⟩⟩
  rw [k]
  exact ackBound_2 L (fun a b => congrFun ((k L _ _).symm.trans (t a b))) a b
