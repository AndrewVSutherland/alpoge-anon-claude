import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.ToOverIsMonHom
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.StarIsHermitian
import P.EffectiveAbelianVarieties.ComplexTori.TEqZero
import P.EffectiveAbelianVarieties.ComplexTori.AIdentity
set_option autoImplicit false

open AlgebraicNumberSetting ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero Matrix
namespace CanonicalHeights.P.ProjectiveVarietiesCondition
variable {g : ℕ}

theorem isHomogeneousMemAlgebraMap {a : V (Fin g)} (h : a ∈ addSubgroupInProof g) : ∃ l, weierstrassPIdentity l = a := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h => exact h
  | zero => exact ⟨0, by ext <;> simp [weierstrassPIdentity]⟩
  | add _ _ _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨l', rfl⟩ := b
    exact ⟨l + l', by ext <;> simp [weierstrassPIdentity]⟩
  | neg _ _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [weierstrassPIdentity]⟩

theorem int {a b : V (Fin g)} (h : a ∈ addSubgroupInProof g) (k : b ∈ addSubgroupInProof g) : ∃ n : ℤ, sym a b = n := by
  obtain ⟨l, rfl⟩ := isHomogeneousMemAlgebraMap h
  obtain ⟨l', rfl⟩ := isHomogeneousMemAlgebraMap k
  exact ⟨l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1, by simp [sym, weierstrassPIdentity, dotProduct]⟩

theorem totalDegreeEqAeval {b : V (Fin g)} {n : ℕ} (z : n ≠ 0) (h : n • b ∈ addSubgroupInProof g) : ∃ a, ChartsAndUniformization.existsEncArr a = b := by
  obtain ⟨l, e⟩ := isHomogeneousMemAlgebraMap h
  have z' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine ⟨(fun i => l.1 i / n, fun i => l.2 i / n), Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · have : (l.1 i : ℝ) = n • b.1 i := congrFun (congrArg Prod.fst e) i
    simp [ChartsAndUniformization.existsEncArr, this, z']
  · have : (l.2 i : ℝ) = n • b.2 i := congrFun (congrArg Prod.snd e) i
    simp [ChartsAndUniformization.existsEncArr, this, z']

theorem mulEqZero {a : V (Fin g)} (h : ∀ b, sym a b = 0) : a = 0 :=
  Prod.ext (dotProduct_self_eq_zero.1 (by simpa [sym] using h (0, a.1))) (dotProduct_self_eq_zero.1 (by simpa [sym] using h (a.2, 0)))

end CanonicalHeights.P.ProjectiveVarietiesCondition

open CanonicalHeights CanonicalHeights.P.ProjectiveVarietiesCondition in
theorem CanonicalHeights.P.optionEquivLeftEqZero (canonicalHeights_5 : CanonicalHeights.AddSubgroupMatrixCondition_4) (factorialBoundIdentity : CanonicalHeights.NumberFieldSubringCondition_4) (valFderiv : CanonicalHeights.AddSubgroupMatrixCondition_3) (alg : CanonicalHeights.CharZeroFamCondition) (addGt_7 : CanonicalHeights.SubringMonomialTypConditionCondition) (pts : CanonicalHeights.FamIsAlgClosedCondition) : CanonicalHeights.SubmoduleCondition_7 := by
  intro K _ A m c s T _ x τ ρ p ψ _ f C ind ⟨N, hN, smImpl⟩ P
  obtain ⟨H, ϑ, aevalMemSubmodule_2, hs, ne, val, inj, -⟩ := s.emb.polynomialMvPolynomial
  have boundedDegreePolynomial := s.emb.base
  have injectiveIdentity : ∀ {h : ℕ} {Ω : Matrix (Fin h) (Fin h) ℂ}, subringMvPolynomial Ω → Function.Surjective (mapsToIdentity Ω) := fun q => q.algebraMapEqAeval.elim fun E e => e ▸ E.surjective
  have valuationLeOne : ∀ {h : ℕ} {Ω : Matrix (Fin h) (Fin h) ℂ} {N : Matrix (Fin h) (Fin A.dim) ℂ} {ϑ : (Fin A.dim → ℂ) → toLexInProof (Fin h) 4 → ℂ}, subringMvPolynomial Ω →
      (∀ z b, mapsToIdentity Ω b = N *ᵥ z → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ z = κ • inlIdentity 4 Ω b) → ∀ z, ϑ z ≠ 0 := fun q v z => by
    obtain ⟨b, r⟩ := injectiveIdentity q _
    obtain ⟨κ, k, t⟩ := v z b r
    rw [t]
    exact smul_ne_zero k (q.valueNeZero_10 ⟨2, rfl⟩ (by norm_num) b)
  obtain ⟨E, hE⟩ := s.emb.tr.sg.algebraMapEqAeval
  have valuationLtOne_3 : ∀ z, mapsToIdentity s.X.Ω (E.symm z) = z := fun z => (congrFun hE _).symm.trans (E.apply_symm_apply z)
  have hb : ∀ l ∈ s.Λ, ∃ b ∈ addSubgroupInProof _, mapsToIdentity s.W b = N *ᵥ l := fun l m => (injectiveIdentity s.minpolyIdentity.sg (N *ᵥ l)).imp fun b q =>
    ⟨(QuotientAddGroup.eq_zero_iff b).1 ((ind N hN l 0 b ((boundedDegreePolynomial.ker.1 l).2 m) q).symm.trans (by rw [map_zero, map_zero])), q⟩
  obtain ⟨H', sumSubtypeAddSumSubtype, hHsValFderiv, hs', v'⟩ := valFderiv _ _ s.Λ s.W N s.minpolyIdentity.sg hb
  have hz : ∀ z w, (star w ⬝ᵥ H *ᵥ z).im = sym (E.symm z) (E.symm w) := fun z w => by rw [← hs, valuationLtOne_3, valuationLtOne_3, relIndexIdentity]
  obtain ⟨Ω, N', n, sg, dt, n0, k1Impl, k2Impl, h2⟩ := canonicalHeights_5 _ s.Λ ((16 * C + 1) • H - H') boundedDegreePolynomial.weierstrassPIdentity (pderivEqTotalDegree (16 * C) (aevalMemSubmodule_2.aIdentity boundedDegreePolynomial.weierstrassPIdentity fun e => ne 0 (congrFun e 0)).1 (fun z q =>
      E.symm.map_eq_zero_iff.1 (mulEqZero fun b => by rw [← E.symm_apply_apply b, ← hz, q, dotProduct_zero, Complex.zero_im])) hHsValFderiv.wIdentity_2 fun z => by
      obtain ⟨b, r⟩ := injectiveIdentity s.minpolyIdentity.sg (N *ᵥ z)
      obtain ⟨b', r'⟩ := injectiveIdentity s.minpolyIdentity.sg (N *ᵥ (Complex.I • z))
      have t := smImpl (E.symm z) (E.symm (Complex.I • z)) b b' (by rw [valuationLtOne_3, valuationLtOne_3]) (by rw [valuationLtOne_3, r]) (by rw [valuationLtOne_3, r'])
      refine (hs' _ _ _ _ r' r).trans_le ?_
      rw [hz]
      push_cast
      linarith) fun l q l' q' => by
    obtain ⟨b, o, r⟩ := hb l q
    obtain ⟨b', o', r'⟩ := hb l' q'
    obtain ⟨i, e⟩ := int o o'
    obtain ⟨i', e'⟩ := int (s.emb.tr.ker.1 ((s.emb.grImpl.1 (E.symm l)).1 ((valuationLtOne_3 l).symm ▸ q))) (s.emb.tr.ker.1 ((s.emb.grImpl.1 (E.symm l')).1 ((valuationLtOne_3 l').symm ▸ q')))
    have t := hs' _ _ _ _ r r'
    rw [relIndexIdentity] at t
    refine ⟨(16 * C + 1) * i' - 16 * i, ?_⟩
    rw [relIndexIdentity, (natDegreeNeEval _ _ _ _ _).2, t, hz, e, e']
    push_cast
    ring
  obtain ⟨E', hEImpl⟩ := sg.algebraMapEqAeval
  obtain ⟨j, hj⟩ : ∃ j : V (Fin A.dim) →+ EncArrTopEncData (avImpl A) s.e, ∀ a, j a = s.j (E.symm (N' *ᵥ mapsToIdentity Ω a)) :=
    ⟨AddMonoidHom.mk' (fun a => s.j (E.symm (N' *ᵥ mapsToIdentity Ω a))) fun a b => by rw [← hEImpl, map_add, mulVec_add, map_add, map_add], fun _ => rfl⟩
  have j0Impl : ∀ a, j a = 0 ↔ N' *ᵥ mapsToIdentity Ω a ∈ s.Λ := fun a => by rw [hj, ← s.emb.grImpl.1, valuationLtOne_3]
  obtain ⟨U, t, w, N₀, ex, d₀, h₀⟩ := s.emb.tr.exp
  obtain ⟨M, _, X, π, e, -⟩ := factorialBoundIdentity K (avImpl A) s.e s.ε _ Ω j s.minpolyIdentity.ex ⟨s.emb.tr.dim, sg, ⟨fun a h => k1Impl a ((j0Impl a).1 h), n, n0, fun l h => (j0Impl _).2 (k2Impl l h)⟩,
    U, t, w, N₀ * N', ex, (det_mul N₀ N').trans_ne (mul_ne_zero d₀ dt), fun a => by rw [hj, h₀, valuationLtOne_3, mulVec_mulVec]⟩
  obtain ⟨-, T', _, x', τ', ρ', p'⟩ := pts _ s.e Ω X.c s.ε X.θ (e ▸ X.minpolyIdentity)
  have lieLeNorm : ∀ z, N' *ᵥ (N'⁻¹ *ᵥ z) = z := fun z => by rw [mulVec_mulVec, mul_nonsing_inv _ dt.isUnit, one_mulVec]
  obtain ⟨H₂, hValFderivInjectiveIdentity, hValFderivInjectiveIdentity_2, hs₂, v₂⟩ := valFderiv _ _ s.Λ Ω N'⁻¹ sg fun l m => (injectiveIdentity sg _).imp fun b q => ⟨k1Impl b (by rwa [q, lieLeNorm]), q⟩
  have al := alg _ _ s.e s.Λ s.u boundedDegreePolynomial _ _ H H₂ ϑ hValFderivInjectiveIdentity s.y aevalMemSubmodule_2 hValFderivInjectiveIdentity_2 (fun z => ⟨ne z, valuationLeOne sg v₂ z⟩) val inj fun z i i0 q => by
    obtain ⟨b, r⟩ := injectiveIdentity sg (N'⁻¹ *ᵥ z)
    obtain ⟨κ, -, k⟩ := v₂ z b r
    obtain ⟨a, rfl⟩ := totalDegreeEqAeval (b := b) i0 (k1Impl _ (by rwa [← hEImpl, map_nsmul, hEImpl, r, mulVec_smul, lieLeNorm]))
    obtain ⟨c', k'⟩ := p'.val _ _ (p'.tor a)
    exact ⟨κ * c', x' (τ' a), by rw [k, k', smul_smul]⟩
  choose z hz' using boundedDegreePolynomial.gEqInl
  choose c' y hy using fun a => al _ a (hz' a)
  have q := addGt_7 _ _ s.e s.Λ s.u boundedDegreePolynomial _ _ _ H' H₂ H (x ∘ f) y s.y 16 (16 * (16 * C + 1)) ⟨sumSubtypeAddSumSubtype, hHsValFderiv, valuationLeOne s.minpolyIdentity.sg v', fun z a o => by
      obtain ⟨b, r⟩ := injectiveIdentity s.minpolyIdentity.sg (N *ᵥ z)
      obtain ⟨κ, -, k⟩ := v' z b r
      obtain ⟨c', k'⟩ := p.val _ _ (ind N hN z a b o r)
      exact ⟨κ * c', by rw [k, k', smul_smul]; rfl⟩⟩ ⟨hValFderivInjectiveIdentity, hValFderivInjectiveIdentity_2, valuationLeOne sg v₂, fun w a o => by
      obtain ⟨χ, -, k⟩ := hValFderivInjectiveIdentity_2.mapsToIdentity (w - z a) ((boundedDegreePolynomial.ker.1 _).1 (by simpa using s.u.sub_mem o (hz' a)))
      have := k (z a)
      rw [add_sub_cancel, hy, smul_smul] at this
      exact ⟨_, this⟩⟩ ⟨ϑ, aevalMemSubmodule_2, ne, val⟩ (by
      have : H₂ = 16 • ((16 * C + 1) • H - H') := CanonicalHeights.P.ProjectiveVarietiesCondition.ext fun z w => by
        obtain ⟨b, r⟩ := injectiveIdentity sg (N'⁻¹ *ᵥ z)
        obtain ⟨b', r'⟩ := injectiveIdentity sg (N'⁻¹ *ᵥ w)
        refine (hs₂ _ _ _ _ r r').trans ?_
        rw [(natDegreeNeEval _ _ 0 _ _).1, h2, r, r', lieLeNorm, lieLeNorm, relIndexIdentity, Nat.cast_ofNat]
      rw [this, smul_sub, mul_smul, add_sub_cancel]) P
  have r : subringMonomial (ht ∘ x ∘ f) P = subringMonomial (ht ∘ x) (f P) := by simp only [subringMonomial, Function.comp_apply, map_nsmul]
  rw [r] at q
  push_cast at q
  linarith
