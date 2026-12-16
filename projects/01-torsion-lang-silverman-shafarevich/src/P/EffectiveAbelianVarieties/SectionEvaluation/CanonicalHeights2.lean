import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.ToOverIsMonHom
import P.EffectiveAbelianVarieties.SectionEvaluation.DenseRangeDenseRangeCast
import P.EffectiveAbelianVarieties.SectionEvaluation.EvalEqSum
import P.EffectiveAbelianVarieties.ComputableUniformBounds.IsHomogeneousNeZero
import P.EffectiveAbelianVarieties.ComputableUniformBounds.SubmatrixNeZero
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.DotProductAddDifferentiableOn
import P.EffectiveAbelianVarieties.ComplexTori.SymEvenTwo
set_option autoImplicit false

open MvPolynomial ThetaCharacteristics.K ExplicitAbelianVarieties ExplicitAbelianVarieties.ModelTranscendentalCondition CanonicalHeights.P.FunConstSmulLcoeffApplyTheory in
theorem CanonicalHeights.P.canonicalHeights_31 : CanonicalHeights.CutOutInWeightEvenCondition := by
  intro g e W c ε θ minpolyIdentity T _ x τ ρ P y y0Impl H
  have sg := minpolyIdentity.sg
  have ev : Even 4 := ⟨2, rfl⟩
  obtain ⟨Λ, -, idealInProof_2⟩ := ComplexTori.T.addSubgroupIff_3 sg
  obtain ⟨π, hπ⟩ := sg.algebraMapEqAeval
  have idealSpan : ∀ v, valuationIdentity_4 4 W (((4 : ℕ) : ℝ) • v) = inlIdentity 4 W v := fun v => _root_.funext (valuationIdentityEqIntermediate sg _)
  have valuationLeOne : ∀ v, inlIdentity 4 W v ≠ 0 := fun v => idealSpan v ▸ valuationIdentityNeZero sg ev four_ne_zero _
  have tendstoGtAtTop : ∀ v, ∃ s : ℂ, s ≠ 0 ∧ inlIdentity 4 W v = s • periodPair 4 W (π v) := fun v =>
    ⟨_, left_ne_zero_of_smul ((sg.inlIdentityEqPow 4 v).symm.trans_ne (valuationLeOne v)), (sg.inlIdentityEqPow 4 v).trans (by rw [hπ])⟩
  have r1 : ∀ z, ∃ (a : _) (s : ℂ), s ≠ 0 ∧ valuationIdentity_4 4 W a = s • periodPair 4 W z := fun z => by
    obtain ⟨v, rfl⟩ := π.surjective z
    obtain ⟨s, a, b⟩ := tendstoGtAtTop v
    exact ⟨_, s, a, (idealSpan v).trans b⟩
  have r2 : ∀ a, ∃ (z : _) (s : ℂ), s ≠ 0 ∧ valuationIdentity_4 4 W a = s • periodPair 4 W z := fun a => by
    obtain ⟨s, p, q⟩ := tendstoGtAtTop (((4 : ℕ) : ℝ)⁻¹ • a)
    rw [← idealSpan, smul_inv_smul₀ (Nat.cast_ne_zero.2 four_ne_zero)] at q
    exact ⟨_, s, p, q⟩
  have cp : MvPolynomialIsHomogeneousCondition_12 (valuationIdentity_4 4 W) := ofFiniteSecGt sg ev id
  obtain ⟨F, k1Impl, k2Impl⟩ := vEqZero idealInProof_2.diff idealInProof_2.ne idealInProof_2.imm r1 r2
  obtain ⟨f, free⟩ := qEqZero F cp k1Impl fun a => submatrixNeZero (k2Impl a)
  have dep : ∀ L : (toLexInProof (Fin g) 4 → ℂ) →ₗ[ℂ] Option (Option (Fin g)) → ℂ, ∃ Q : MvPolynomial (Option (Option (Fin g))) ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (denseInProof g 4) ∧ ∀ a, eval (L (valuationIdentity_4 4 W a)) Q = 0 := fun L => by
    obtain ⟨R, h1, h2⟩ := existsMvPolynomialIsHomogeneous (κ := Option (Fin g)) (((g + 1) * 4 ^ 2) ^ g)
    rw [Fintype.card_option, Fintype.card_fin] at h1
    have s : ∀ k, WittVectorMvPolynomialCondition 4 W 1 fun a => L (valuationIdentity_4 4 W a) k := fun k => by
      obtain ⟨S, a, b⟩ := natDegreeNeEval L k
      simp only [b]
      exact WittVectorMvPolynomialCondition.eval (w := 1) (valuationIdentityGt sg ev) a
    exact qNeIsHomogeneous (fun a => L (valuationIdentity_4 4 W a)) h1 h2 fun i =>
      logLeFinrank g (WittVectorMvPolynomialCondition.finrankLeNcard sg ev four_ne_zero (by positivity) (fun u => WittVectorMvPolynomialCondition.eval (w := 1) s (h1 u)) i)
  have n0 : e ∘ y ≠ 0 := fun z => y0Impl (_root_.funext fun i => (map_eq_zero e).1 (congrFun z i))
  obtain ⟨z, a, ha⟩ := idealInProof_2.nontrivialTensorProduct n0 fun R d hR valuationBound_4 => by_contra fun n => by
    obtain ⟨Q, q1Impl, q2Impl, q3Impl⟩ := isHomogeneousNeZero (p := valuationIdentity_4 4 W) 0 (isPrimeIffEval fun H => cp Bool H) free dep (y := e ∘ y) hR (fun a => by
      obtain ⟨z, s, -, q⟩ := r2 a
      have u : eval (periodPair 4 W z) R = 0 := valuationBound_4 z
      rw [q, evalEqCoeff hR, u, mul_zero]) n
    obtain ⟨r, hr⟩ := finsuppMemSupport _ Q q1Impl
    refine q3Impl ?_
    rw [hr, CanonicalHeights.P.FunConstSmulLcoeffApplyTheory.evalEqSum]
    refine valuationBound_5 e r (fun t => CanonicalHeights.optionEquivLeftEqZero _ (x t)) (CanonicalHeights.optionEquivLeftEqZero _ y) H fun t => ?_
    obtain ⟨v, hvImpl⟩ := QuotientAddGroup.mk_surjective (ρ t)
    obtain ⟨s, hs⟩ := P.val t v hvImpl.symm
    have u := q2Impl (((4 : ℕ) : ℝ) • v)
    rw [idealSpan, hs, evalEqCoeff q1Impl] at u
    have w := (mul_eq_zero.1 u).resolve_left (pow_ne_zero _ (left_ne_zero_of_smul (hs.symm.trans_ne (valuationLeOne v))))
    rw [hr, CanonicalHeights.P.FunConstSmulLcoeffApplyTheory.evalEqSum] at w
    exact w
  obtain ⟨v, rfl⟩ := π.surjective z
  obtain ⟨s, s0, hs⟩ := tendstoGtAtTop v
  have a0 : a ≠ 0 := left_ne_zero_of_smul (ha.symm.trans_ne n0)
  have q : inlIdentity 4 W v = (s / a) • (e ∘ y) := by rw [ha, smul_smul, div_mul_cancel₀ _ a0, hs]
  obtain ⟨t, ht⟩ := P.all v _ y q
  obtain ⟨b, hb⟩ := P.val t v ht
  exact ⟨t, CanonicalHeights.P.IsTopologicalAddGroupDenseRangeTheory.algebraMapIdentity_4 e (div_ne_zero s0 a0) (left_ne_zero_of_smul (hb.symm.trans_ne (valuationLeOne v))) (congrFun (q.symm.trans hb))⟩
