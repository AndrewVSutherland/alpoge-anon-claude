import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.ToOverIsMonHom
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.BasisFunHP
set_option autoImplicit false

open AlgebraicNumberSetting ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix CanonicalHeights CanonicalHeights.P.AlgebraicIndependentIntermediate in
theorem CanonicalHeights.P.adjoinEqTop (valFderiv : CanonicalHeights.AddSubgroupMatrixCondition_3) (alg : CanonicalHeights.CharZeroFamCondition) (canonicalHeights_4 : CanonicalHeights.TypCondition) (mvPolynomialInProof_127 : CanonicalHeights.ToOverIsMonHomCondition) : CanonicalHeights.BallAlgebraicIndependentCondition := by
  intro K _ A m c s T _ x τ ρ pts
  have B := s.emb.base
  have sg := s.emb.tr.sg
  have leAddSelf := s.minpolyIdentity.sg
  have hπ : ∀ a, (mapsToIdentity s.X.Ω (existsEncArr a), s.π a) ∈ s.u := fun a => (s.emb.grImpl.2 _ _).2 (s.analyticAtGtPolynomial a).symm
  have hΛ : ∀ a, mapsToIdentity s.X.Ω a ∈ s.Λ → a ∈ addSubgroupInProof A.dim := fun a h => s.emb.tr.ker.1 ((s.emb.grImpl.1 a).1 h)
  obtain ⟨H, ϑ, t0, -, t1, t2, t3Impl, univPiFinset⟩ := s.emb.polynomialMvPolynomial
  obtain ⟨P', hP'⟩ := natDegreeNeEval_2 leAddSelf
  have surjectiveMulVec : ∀ z, ∃ b, mapsToIdentity s.W b = z := fun z => ⟨P'.symm z, (hP' _).trans (P'.apply_symm_apply z)⟩
  have ex : ∀ ψ : matrixInProof_25 A.dim (8 * A.dim), ∃ F : MatrixMvPolynomialMatrixZeroLocus A →+ T, ψ ∈ s.Hom → CanonicalHeights.AlgebraicIndependentIntermediate s ρ ψ F ∧ CoeffEvalCondition s.y (x ∘ F) := fun ψ => by
    by_cases h : ψ ∈ s.Hom
    · obtain ⟨N, hN⟩ := h.1
      obtain ⟨F, a, b⟩ := sMemEval valFderiv alg canonicalHeights_4 B sg leAddSelf pts hπ hΛ t0 t1 t2 t3Impl univPiFinset hN h.2
      exact ⟨F, fun _ => ⟨fun N' hN' z p v w e => a z p v w (e.trans (submoduleEqM sg (fun r => (hN' r).symm.trans (hN r)) z)), b⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose F hF using ex
  refine ⟨F, fun ψ h => ?_⟩
  obtain ⟨N, hN⟩ := h.1
  have u := (hF ψ h).1 N hN
  refine ⟨(hF ψ h).1, (hF ψ h).2, fun a => pts.inj ((u _ _ _ (hπ a) (hN a)).trans (pts.tor _).symm), fun k => inj B sg leAddSelf hπ hΛ hN k u,
    fun ψ' h' => AddMonoidHom.ext fun p => pts.inj ?_, fun f a memSupportIffCoeffSum ha hf p => pts.inj ?_⟩
  · obtain ⟨N', hN'⟩ := h'.1
    have e : ∀ a, mapsToIdentity s.W (existsEncArr ((ψ - ψ') a)) = (N - N') *ᵥ mapsToIdentity s.X.Ω (existsEncArr a) := fun a => by
      rw [sub_mulVec, ← hN, ← hN', hP', hP', hP', ← map_sub]
      exact congrArg P' ((pderivGt _).map_sub _ _)
    obtain ⟨z, w⟩ := B.gEqInl p
    obtain ⟨b, hb⟩ := surjectiveMulVec (N *ᵥ z)
    obtain ⟨b', hb'⟩ := surjectiveMulVec (N' *ᵥ z)
    rw [AddMonoidHom.sub_apply, map_sub, u z p b w hb, (hF ψ' h').1 N' hN' z p b' w hb',
      (hF _ ⟨⟨_, e⟩, fun a k => sub_mem (h.2 a k) (h'.2 a k)⟩).1 _ e z p (b - b') w (by rw [sub_mulVec, ← hb, ← hb', hP', hP', hP', map_sub]),
      QuotientAddGroup.mk_sub]
  · obtain ⟨M, hM⟩ := (mvPolynomialInProof_127 K A m c s f memSupportIffCoeffSum).2.2.2
    have e := starIdentity B sg hπ hΛ (M := M) (a := a) fun b => by rw [← hf]; exact hM _ _ (hπ b)
    obtain ⟨z, w⟩ := B.gEqInl p
    obtain ⟨b, hb⟩ := surjectiveMulVec (N *ᵥ (M *ᵥ z))
    rw [u _ _ b (hM z p w) hb]
    exact (hF _ ha).1 (N * M) (fun r => by rw [← mulVec_mulVec, ← e]; exact hN _) z p b w (by rw [← mulVec_mulVec, hb])
