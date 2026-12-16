import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.ToOverIsMonHom
import P.EffectiveAbelianVarieties.ComplexTori.TEqZero
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.DifferentialEqAevalAeval
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry CanonicalHeights CanonicalHeights.P.IsGaloisMemRangeAlgebraMapIffFixedTheory
theorem CanonicalHeights.P.IsGaloisMemRangeAlgebraMapIffFixedTheory.rangeIdentity_2 {K : Ground} (A : Arithmetic.AbelianHeights.AbelianVariety K) {k : intermediateFieldAlgebraicNumbers_2} (l : K ≤ k) (γ : Q ≃ₐ[k] Q) (P : CanonicalHeights.RationalPointInProof A) : overSpec l γ • up A P = up A P := by
  have e : Spec.map (CommRingCat.ofHom ((overSpec l γ).1 : Q →+* Q)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K Q)) = Spec.map (CommRingCat.ofHom (algebraMap K Q)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AllData.algebraicNumbersEqAlgebraMap]
  exact AllData.Pt.ext ((reassoc_of% e) (AllData.Pt.xIdentity_2 (A := avImpl A) (i := RingHom.id K) P))
theorem CanonicalHeights.P.totalDegreeEqAeval (isTranscendenceBasisEqTrdeg : CanonicalHeights.ElimInrInjectiveCondition) (canonicalHeights_21 : CanonicalHeights.CanonicalHeightsCondition_3) (canonicalHeights_24 : CanonicalHeights.RangeAddSubmonoidCondition) (distIdentity_6 : CanonicalHeights.IsAlgClosedCharZeroCondition_4) (ind : CanonicalHeights.BallAlgebraicIndependentCondition) (mon : CanonicalHeights.SubmoduleCondition_7) (can : CanonicalHeights.HeightCanonCondition) : CanonicalHeights.MvPolynomialAnalyticOnNhdCondition := by
  intro K _ A m c s T _ x τ ρ p ψ h f C i l P
  refine ⟨?_, (mon K A m c s T x τ ρ p ψ h f C i l _).trans_eq (by rw [(can K A m c s).2])⟩
  obtain ⟨F, q⟩ := ind K A m c s T x τ ρ p
  obtain ⟨q1Impl, q2Impl, q3Impl, -⟩ := q ψ h
  obtain ⟨N, n, -⟩ := l
  obtain rfl : F ψ = f := AddMonoidHom.ext fun P => p.inj (by
    obtain ⟨z, u⟩ := s.emb.base.gEqInl P
    obtain ⟨b, v⟩ := surjectiveMulVec s.minpolyIdentity.sg.2 (N.mulVec z)
    exact (q1Impl N n z P b u v).trans (i N n z P b u v).symm)
  obtain ⟨y1Impl, y2, hRLeY, -⟩ := (isTranscendenceBasisEqTrdeg K A m c).2.2 s.y s.emb.isTranscendenceBasisEqTrdeg
  have x0 : ∀ t, x t ≠ 0 := fun t z => by
    obtain ⟨v, u⟩ := QuotientAddGroup.mk_surjective (ρ t)
    obtain ⟨a, e⟩ := p.val t v u.symm
    exact s.minpolyIdentity.sg.valueNeZero_10 (by decide) (by decide) v (e.trans (funext fun j => by simp [z]))
  have d := (canonicalHeights_24 _ _ _ _ _ _ s.minpolyIdentity T x τ ρ p).2.1
  refine aevalEqU (x0 _) fun γ => ?_
  have := (canonicalHeights_21 _ _ _ s.y (x ∘ F ψ) γ.toRingEquiv (DistribMulAction.toAddEquiv _ (overSpec s.le γ)) (fun a => ⟨y1Impl a, x0 _⟩) y2 q2Impl (hRLeY (overSpec s.le γ))).2 (fun a o => by
    obtain ⟨a', e⟩ := s.un.factorialBoundIdentity.gEqInl _ (AddMonoidHom.isOfFinAddOrder (DistribMulAction.toAddEquiv _ (overSpec s.le γ)).toAddMonoidHom o)
    obtain ⟨a, rfl⟩ := s.un.factorialBoundIdentity.gEqInl a o
    have e' : overSpec s.le γ • s.π a = s.π a' := e.symm
    show IdealIndRenameBindData (x (F ψ (overSpec s.le γ • s.π a))) (γ.toRingEquiv ∘ x (F ψ (s.π a)))
    rw [e', q3Impl, q3Impl]
    exact differentialEqAevalAeval γ.toRingEquiv (d _) (distIdentity_6 K A m c s ψ h γ a a' e') (d _)) (up A P)
  change IdealIndRenameBindData (x (F ψ (overSpec s.le γ • up A P))) _ at this
  rw [rangeIdentity_2] at this
  exact this
