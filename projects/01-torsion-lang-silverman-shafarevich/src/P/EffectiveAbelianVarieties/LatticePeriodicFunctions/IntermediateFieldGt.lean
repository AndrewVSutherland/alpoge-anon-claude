import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.Base
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.Subring
import P.EffectiveAbelianVarieties.ComplexUniformization.AnalyticOnNhdGtSum
import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.Gen
set_option autoImplicit false

open ComplexTori.T ThetaCharacteristics.K MvPolynomial CanonicalHeights.P.Sub in
theorem CanonicalHeights.P.intermediateFieldGt : CanonicalHeights.GeneralTypeIsAlgebraicCondition := by
  intro g G _ e Λ u bs I _ H ϑ y U n aevalMemSubmodule_2 ne val inj n0 sp hclImpl
  obtain ⟨k, Λ', f, le, idealInProof_2⟩ := bs.continuousLinearMapProj
  refine eq_top_iff.2 fun z _ => (Submodule.span_le (p := U.restrictScalars ℝ)).2 (matrixAckMembership bs.weierstrassPIdentity.1 fun x m => ?_) (bs.weierstrassPIdentity.2.ge trivial)
  by_contra! no
  have n2Impl : 2 * n ≠ 0 := by omega
  obtain ⟨z₀, rfl⟩ : ∃ z₀, (2 * n) • z₀ = x := ⟨((2 * n : ℕ) : ℂ)⁻¹ • x, by rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n2Impl)]⟩
  obtain ⟨b, hb⟩ := bs.tor z₀ _ n2Impl m
  obtain ⟨T, _, t, t1, t2⟩ := idealInclusion (U := U) bs.weierstrassPIdentity.1 n0
  obtain ⟨B, cc, hB⟩ := existsValuationSubringAlgebraMap sp
  have mapsToIdentity : ∀ z w, z - w ∈ Λ → ∃ c : ℂ, ϑ z = c • ϑ w := fun z w h => (aevalMemSubmodule_2.mapsToIdentity _ h).elim fun χ p => ⟨_, (congrArg ϑ (add_sub_cancel w z).symm).trans (p.2 w)⟩
  have polynomialMvPolynomial_3 : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, c ≠ 0 ∧ e ∘ y a ≠ 0 ∧ ϑ z = c • e ∘ y a := fun z a h => (val z a h).imp fun c q =>
    ⟨(smul_ne_zero_iff.1 (q ▸ ne z)).1, (smul_ne_zero_iff.1 (q ▸ ne z)).2, q⟩
  have cn : IsOpenIsOpenConnConnData (J := Unit) (ι := fun _ => Fin k) Set.univ fun _ (w : U) => f w :=
    ⟨isOpen_univ, isPreconnected_univ, fun _ => analyticOnNhdInProof isOpen_univ (idealInProof_2.diff.comp U.subtypeL.differentiable).differentiableOn, fun w _ _ => idealInProof_2.ne _,
      ⟨B, cc, Set.subset_univ _, fun w _ => (hB w).imp fun x h => ⟨h.1, fun _ => (idealInProof_2.inj _ _).2 (le h.2)⟩⟩, fun w _ s h => (h ()).elim fun c q =>
        Subtype.ext (idealInProof_2.imm w s c ((congrArg (· s) ((idealInProof_2.diff (U.subtypeL w)).hasFDerivAt.comp w U.subtypeL.hasFDerivAt).fderiv).symm.trans q))⟩
  obtain ⟨c₀, -, b0Impl, evalIdentity⟩ := polynomialMvPolynomial_3 _ _ hb
  have key : ∀ i, ∃ q : MvPolynomial I ℂ, eval (e ∘ y b) q ≠ 0 ∧ ∀ (w : U) (P : I → ℂ) (c s : ℂ), P ≠ 0 → P = c • ϑ (t i + w) → eval (s • P) q = 0 := fun i => by
    obtain ⟨S, hS⟩ := cn.ringHomIff_2 (J := Unit) (ι := fun _ => I) (f := fun _ (w : U) => ϑ (t i + w))
      (fun _ => analyticOnNhdInProof isOpen_univ (aevalMemSubmodule_2.diff.comp (U.subtypeL.differentiable.const_add (t i))).differentiableOn) (fun w _ _ => ne _)
      ⟨B, cc, Set.subset_univ _, fun w _ => (hB w).imp fun x h => ⟨h.1, fun _ => mapsToIdentity _ _ (by rw [add_sub_add_left_eq_sub]; exact h.2), fun _ => (idealInProof_2.inj _ _).2 (le h.2)⟩⟩
    obtain ⟨c, r, hr, tendstoGtAtTop⟩ : ∃ c : Unit → ℂ, ∃ r ∈ S, eval₂ (RingHom.id ℂ) (fun x => c x.1 * (e ∘ y b) x.2) r ≠ 0 := by
      by_contra! h
      obtain ⟨w, -, h⟩ := (hS (fun _ => e ∘ y b) fun _ => b0Impl).1 h
      obtain ⟨c, h⟩ := h ()
      refine no _ (add_mem (nsmul_mem (inj z₀ (t i + w) (c₀ * c) (evalIdentity.trans ((congrArg _ h).trans (smul_smul _ _ _)))) n) (t1 i)) ?_
      rw [show (2 * n) • z₀ - 2 • (n • (z₀ - (t i + w)) + n • t i) = (2 * n) • (w : Fin g → ℂ) by module]
      exact nsmul_mem w.2 _
    obtain ⟨q, hq⟩ := linearIndependentGtSubmodule (fun x : Σ _ : Unit, I => x.2) (c ()) r
    refine ⟨q, (hq _).trans_ne tendstoGtAtTop, fun w P c' s P0 h => (hq _).trans ?_⟩
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using (hS (fun _ => P) fun _ => P0).2 ⟨w, trivial, fun _ => ⟨c', h⟩⟩ (fun _ => c () * s) r hr
  choose q q1Impl q2Impl using key
  obtain ⟨S, s1, s2⟩ := evalEqZero_61 e (∏ i, q i)
  refine Finset.prod_ne_zero_iff.2 (fun i _ => q1Impl i) ((map_prod _ _ _).symm.trans (s1 _ fun p hp => ?_))
  rw [← eval₂_comp, map_eq_zero]
  by_contra p0
  obtain ⟨d, φ, f1, f2⟩ := natDegreeIdentity p p0
  refine f1 (hclImpl b d φ ?_)
  rintro a ⟨z, l, m, hu, hU⟩
  obtain ⟨i, w, h⟩ := t2 z l m hU
  obtain ⟨c, hc⟩ := mapsToIdentity _ _ h
  obtain ⟨c', c0, a0, singleIdentity⟩ := polynomialMvPolynomial_3 _ _ hu
  refine f2 _ fun s => s2 (s • y a) ?_ p hp
  rw [map_prod, show (fun j => e ((s • y a) j)) = e s • e ∘ y a from _root_.funext fun j => map_mul e _ _]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (q2Impl i w _ (c'⁻¹ * c) _ a0 (by rw [mul_smul, ← hc, singleIdentity, inv_smul_smul₀ c0]))
