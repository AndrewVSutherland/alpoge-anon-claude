import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.ToOverIsMonHom
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.IntegrableGtNorm
set_option autoImplicit false

open CategoryTheory CanonicalHeights.P.GeneralPositionImpl

theorem CanonicalHeights.P.gen (isTranscendenceBasisEqTrdeg : CanonicalHeights.ElimInrInjectiveCondition) (hul : CanonicalHeights.AddSubgroupSubmoduleCondition_2) (constantCoeffEqAdd : CanonicalHeights.GeneralTypeIsAlgebraicCondition) (mvPolynomialInProof_127 : CanonicalHeights.ToOverIsMonHomCondition) : CanonicalHeights.SubfieldSubringCondition := by
  intro K _ A m c s S ⟨n₀, n0, den⟩ p n pp existsIsUnitFactorial_2 P hP
  obtain ⟨H, ϑ, t1, -, t2, t3Impl, univPiFinset, -⟩ := s.emb.polynomialMvPolynomial
  have b := s.emb.base
  choose ad eqv eqvSubalgebraEnd N hN using fun f : {f : subalgebraEnd_2 A // IsMonHom f} => mvPolynomialInProof_127 K A m c s f.1 f.2
  let φ : {f : subalgebraEnd_2 A // IsMonHom f} → MatrixMvPolynomialMatrixZeroLocus A →+ MatrixMvPolynomialMatrixZeroLocus A := fun f => .mk' (push f.1) (ad f)
  have hN' : ∀ f z P, (z, P) ∈ s.u → ((N f).mulVecLin z, φ f P) ∈ s.u := hN
  obtain ⟨U, n₁, n1, u1, primrecGtUnpair⟩ := hul _ _ s.e s.Λ s.u b _ H s.y (AddSubgroup.closure (up A '' S)) ⟨ϑ, t1, t2, t3Impl⟩
  have s1 := intermediateFieldGt (fun f => (N f).mulVecLin) φ U b.ker.1 hN'
  have s2 := aevalEqSpan (fun f => (N f).mulVecLin) U u1
  have top := constantCoeffEqAdd _ _ s.e s.Λ s.u b _ H ϑ s.y _ (n₁ * n₀) t1 t2 t3Impl univPiFinset (mul_ne_zero n1 n0) (fun z hz => Submodule.span_mono s1 (s2 z hz)) fun a e q hq =>
    ((isTranscendenceBasisEqTrdeg K A m c).2.2 s.y s.emb.isTranscendenceBasisEqTrdeg).2.2.2.2 {Q | n₀ • Q ∈ CanonicalHeights.module S} den a e q (by
      rintro _ ⟨Q, hQ, rfl⟩
      refine hq _ (isOpenMemTarget (fun f => (N f).mulVecLin) φ U b.ker.1 hN' b.gEqInl (up A '' S) n₁ (fun z a ha h => (primrecGtUnpair z a h).2 (AddSubgroup.subset_closure ha)) n₀ _ ?_)
      rw [← map_nsmul]
      refine AddSubgroup.mem_comap.1 ((AddSubgroup.closure_le ((AddSubgroup.closure {b | ∃ f, ∃ c ∈ up A '' S, b = φ f c}).comap (up A))).2 ?_ hQ)
      rintro _ ⟨R, hR, f, hf, rfl⟩
      exact AddSubgroup.mem_comap.2 (AddSubgroup.subset_closure ⟨⟨f, hf⟩, _, ⟨R, hR, rfl⟩, eqvSubalgebraEnd ⟨f, hf⟩ R⟩))
  obtain ⟨z, hz⟩ := b.gEqInl P
  have hl : n • z ∈ s.Λ := (b.ker.1 _).1 (by
    have h := nsmul_mem hz n
    rwa [Prod.smul_mk, hP] at h)
  obtain ⟨k, mvPolynomialInProof, hk⟩ := inrBound s.Λ b.weierstrassPIdentity.1 b.weierstrassPIdentity.2 _ (fun w hw => (s1 hw).2) _ hl (s2 _ (top.ge Submodule.mem_top))
  refine algebraMapMemEval (fun f => (N f).mulVecLin) φ U b.ker.1 hN' b.ker.2 b.tor _ pp existsIsUnitFactorial_2 (fun f z a n' h1 h2 h3 h4 => ?_) hz hP mvPolynomialInProof hk
  apply AddSubgroup.subset_closure
  exact ⟨f.1, a, n', f.2, (primrecGtUnpair z a h2).1 h1, h3, h4, rfl⟩
