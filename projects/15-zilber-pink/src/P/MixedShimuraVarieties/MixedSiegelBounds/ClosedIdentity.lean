import P.MixedShimuraVarieties.MixedSiegelBounds.PairIdentitySubmoduleMatrix
import P.MixedShimuraVarieties.MixedSiegelBounds.ClosedIsLeastCondition

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.JacobiForms
open Matrix Complex SiegelModularVarieties MvPolynomial MixedSiegelBounds.BaseSubalgebraCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem closedIdentity_3 (pairIdentity : CoefficientNormConjData) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition) (sizeInProof : LieIntegralBoundCondition) (modelInProof_3 : SubDerivationCondition) (pu : MatrixPullCondition) (tr : BijOnClosedCondition)
    (b1Impl : B1Impl) (hb : MBImpl) (finsuppAntidiagIffDegree : OptimalSubvarieties.CharZeroCardCondition) (fderivGt : SubringMonomialIsOfFinAdCondition) (subringInProof_18 : ValuationConditionDifferentiableOn) {g r M N : ℕ} {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))}
    (G : ValuationCondition g M c 𝒯) (inlInr_2 : 0 < N) (natDegreeBound : N ∣ M) (D : distLeAdd g r M ⊥)
    (sp : F.Spec (detEqUniv g r) D.θ D.subMembershipSubalgebra D.aevalIdentity_2 D.EncArrTopEncData (ex (1 / (2 * M ^ 2)))) {Γ : Subgroup (submoduleAddSubmonoid (g + r))}
    (h1 : ∀ γ ∈ Γ, baseVarInProof γ) (hN : ∀ γ : submoduleAddSubmonoid (g + r), baseVarInProof γ → (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) :
    F.ClosedImpl (detEqUniv g r) D.isHomogeneousIdentity = F.ClosedImpl (detEqUniv g r) (F.isHomogeneousIdentity (co M)) ∧ ClosedIsLeastCondition (detEqUniv g r) (detEqUniv g r) (co M) (aevalEqPolynomial_2 (N : ℚ)⁻¹)
      D.subMembershipSubalgebra (zilberPinkConjectureEqForms Γ) (SubmoduleSpanSubgroupCondition Γ) (ArithmeticActionSubgroupCondition Γ) {Y | ∃ 𝔥 T, IntegralIdentityLogCondition 𝔥 T ∧ Y = submoduleSubmodule 𝔥 T} := by
  have H : LstSubgroupCondition := ⟨pairIdentity.coeffX, pairIdentity.submoduleMatrix_17, m1, prodEqMul, maxLeMaxRightMap, modelInProof⟩
  have hΓ : BaseVarCondition Γ := ⟨h1, N, inlInr_2, hN⟩
  have hM : 0 < M := G.maxIdentity.1
  have s0 := D.symm
  have submoduleInProof_8 := hb g r M c 𝒯 G
  obtain ⟨⟨finiteSet, md'⟩, -⟩ := finsuppAntidiagIffDegree g r M c 𝒯 G
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 inlInr_2.ne'
  have i1Impl := tIdentity_3 (g := g) (r := r) (inv_mul_cancel₀ n)
  have i2Impl := tIdentity_3 (g := g) (r := r) (mul_inv_cancel₀ n)
  have smImpl := fun t T (h : T ∈ detEqUniv g r) => (H.pullIdentity_8 t h).1
  have u0 : ∀ 𝔥 : Lie (g + r), detNeAlgebraMap g ⊥ ≤ 𝔥 := fun 𝔥 => LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 h]; simp)
  have polynomialEqMvPolynomial : F.ClosedImpl (detEqUniv g r) D.isHomogeneousIdentity = F.ClosedImpl (detEqUniv g r) (F.isHomogeneousIdentity (co M)) := (funext fun W => propext (by
    have := ((fderivGt g r M c 𝒯 G ⊥ D).2.1 ⊤).2.1 W
    rw [Subfield.coe_top] at this
    refine this.trans (and_iff_left_of_imp fun cl T t => ?_)
    rw [(((sizeInProof g r).2.2 T (computableGtSub cl t)).2.2.2.2.2 ⊥ s0).2.2.2]
    rintro _ ⟨S, h, rfl⟩
    obtain rfl : S = 0 := by simpa [submoduleMatrix_6] using h
    simpa [distBound_6] using t))
  obtain ⟨-, e2, -⟩ := dimInProof_14 polynomialEqMvPolynomial D.subMembershipSubalgebra
  have natDegreeEqQ : ∀ δ ∈ subgroupInProof_5 g r M, ∃ γ ∈ Γ, ∀ T ∈ detEqUniv g r, aevalEqPolynomial_2 (N : ℚ)⁻¹ (arithmeticActionImpl γ.1 T) = arithmeticActionImpl δ.1 (aevalEqPolynomial_2 (N : ℚ)⁻¹ T) := by
    have k : ∀ δ : submoduleAddSubmonoid (g + r), baseVarInProof δ → CoreCondition (2 * M) (coeffMembership δ.1) 1 →
        ∃ γ ∈ Γ, ∀ T ∈ detEqUniv g r, aevalEqPolynomial_2 (N : ℚ)⁻¹ (arithmeticActionImpl γ.1 T) = arithmeticActionImpl δ.1 (aevalEqPolynomial_2 (N : ℚ)⁻¹ T) := fun δ p h => by
      obtain ⟨γ₀, b, κ, d⟩ := H.mulEqSubring p
      obtain ⟨γ, e, k⟩ := H.lift N d
      exact ⟨γ, hN γ e.baseVarInProof_4 (k (colIdentityMemValuationSubring.coreCondition (natDegreeBound.mul_left 2) (H.coeffMembershipEqToBlocks d ▸ h))), fun T t => H.integralIdentityIdentity_2 inlInr_2 d e t⟩
    intro δ hδ
    rcases (submoduleInProof_8.idealIdentity_2 δ hδ).1 with h | ⟨rfl, h⟩
    · exact k δ ((submoduleInProof_8.mem δ).1 hδ).1 h
    · let m : submoduleAddSubmonoid (g + 0) := ⟨-1, SymplecticGroup.neg_mem (Submonoid.one_mem _)⟩
      obtain ⟨γ, x, y⟩ := k (m * δ) (fun j => j.elim0) fun i j => by
        have e : (coeffMembership (m * δ).1 - 1) i j = -(coeffMembership δ.1 - -1) i j := by
          simp [m, coeffMembership]; ring
        rw [e]; exact (h i j).neg_right
      refine ⟨γ, x, fun T t => ?_⟩
      rw [y T t, H.addMemIsUnitNonsingInvIff (fun j => j.elim0) (fun j => j.elim0) (smImpl _ T t), arithmeticActionIdentity_9 m.1,
        show derivationInProof m.1 = -1 by rw [← colIdentityMemValuationSubring.oneIdentity_5, ← colIdentityMemValuationSubring.derivationIdentity_20]]
      exact ((H.l2Impl _).2.2.1 _).2
  have singleMembership : ∃ S : Set (submoduleAddSubmonoid (g + r)), S.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ S, γ' ∈ Γ ∧
      γ'⁻¹ * γ ∈ aevalEqU H fun T => co M (aevalEqPolynomial_2 (N : ℚ)⁻¹ T) := by
    obtain ⟨S, dualInProof_2, residueEqZero⟩ := submoduleZModEqAlg (g := g) (r := r) (N * N) (Nat.mul_pos inlInr_2 inlInr_2) baseVarInProof
    obtain ⟨S', rp'⟩ := submoduleInProof_8.fin
    have : ∀ δ : submoduleAddSubmonoid (g + r), ∃ γ : submoduleAddSubmonoid (g + r), baseVarInProof δ → baseVarInProof γ ∧
        ∀ T ∈ detEqUniv g r, aevalEqPolynomial_2 (N : ℚ)⁻¹ (arithmeticActionImpl γ.1 T) = arithmeticActionImpl δ.1 (aevalEqPolynomial_2 (N : ℚ)⁻¹ T) := fun δ => by
      by_cases p : baseVarInProof δ
      · obtain ⟨γ₀, b, κ, d⟩ := H.mulEqSubring p
        obtain ⟨γ, e, -⟩ := H.lift N d
        exact ⟨γ, fun _ => ⟨e.baseVarInProof_4, fun T t => H.integralIdentityIdentity_2 inlInr_2 d e t⟩⟩
      · exact ⟨1, fun q => absurd q p⟩
    choose u hu using this
    refine mulMembership_10 (dualInProof_2.image2 (fun a b => a * u b) S'.finite_toSet) fun γ m => ?_
    obtain ⟨γ', a, b, d, -⟩ := residueEqZero γ (hΓ.1 γ m)
    have valuationLtOne_3 := baseVarInProof.mul (baseVarInProof.fderivIdentity b) (hΓ.1 γ m)
    obtain ⟨δ, p, k⟩ := H.drop inlInr_2 valuationLtOne_3 d
    obtain ⟨δ', x, y, w⟩ := (rp' δ p).2
    refine ⟨_, Set.mem_image2_of_mem a x, ?_⟩
    rw [_root_.mul_inv_rev, mul_assoc]
    refine ⟨baseVarInProof.mul (baseVarInProof.fderivIdentity (hu δ' y).1) valuationLtOne_3, fun T t => ?_⟩
    have t1 := H.aevalMemO (baseVarInProof.fderivIdentity (hu δ' y).1) (H.aevalMemO valuationLtOne_3 t)
    have := (hu δ' y).2 _ t1
    rw [(H.isAlgebraicValuation (hu δ' y).1 (H.aevalMemO valuationLtOne_3 t)).1, k T t] at this
    have q := ((submoduleInProof_8.mem _).1 w).2 _ (smImpl (N : ℚ)⁻¹ T t)
    rwa [H.addMemIsUnitNonsingInvIff p (baseVarInProof.fderivIdentity y) (smImpl _ T t), this, (H.isAlgebraicValuation y (smImpl _ _ t1)).2, ← H.addMemIsUnitNonsingInvIff valuationLtOne_3 (baseVarInProof.fderivIdentity (hu δ' y).1) t] at q
  obtain ⟨e, e0, mvPolynomialAddBound⟩ := wt H pairIdentity.conjInProof_15 G.maxIdentity (θ := fun T => co M (aevalEqPolynomial_2 (N : ℚ)⁻¹ T)) fun T t x => by
    rw [spanBoundIdentity b1Impl (smImpl _ T t), (H.pullIdentity_8 _ t).2.1]
  have s1 : ∀ S', D.subMembershipSubalgebra S' ↔ ∃ Y ∈ {Y | ∃ 𝔥 T, IntegralIdentityLogCondition 𝔥 T ∧ Y = submoduleSubmodule 𝔥 T}, S' = up (detEqUniv g r) (co M) (aevalEqPolynomial_2 (N : ℚ)⁻¹) Y := by
    intro S'
    constructor
    · rintro ⟨𝔥, T, a, -, rfl⟩
      obtain ⟨lieInProof_140, x, y⟩ := submoduleSubmoduleIdentity_8 H sizeInProof pu N a
      refine ⟨_, ⟨lieInProof_140, _, x, rfl⟩, ?_⟩
      rw [subgroupIdentity_3 H submoduleInProof_8 fun T t => smImpl _ T t.1, ← y, Set.image_image]
      simp only [i1Impl, Set.image_id']
    · rintro ⟨_, ⟨𝔥, T, a, rfl⟩, rfl⟩
      obtain ⟨lieInProof_140, x, y⟩ := submoduleSubmoduleIdentity_8 H sizeInProof pu (N : ℚ)⁻¹ a
      exact ⟨lieInProof_140, _, x, u0 _, by rw [subgroupIdentity_3 H submoduleInProof_8 fun T t => smImpl _ T t.1, y]⟩
  obtain ⟨τ, hτ⟩ := (pairIdentity.coefficientNormInProof_4 g).2.2.2
  obtain ⟨𝔭, -, hp⟩ := (sizeInProof g r).2.1
  obtain ⟨p1, p2, p3Impl⟩ := hp _ (H.zModIff hτ 0 isSymm_zero)
  refine ⟨polynomialEqMvPolynomial, topIdentity_21 pairIdentity.submoduleMatrix_13 pairIdentity.subgroupInProof_21 tr (a := fun γ : submoduleAddSubmonoid (g + r) => arithmeticActionImpl γ.1) (Γ := Γ) (σ := aevalEqPolynomial_2 (N : ℚ)⁻¹) (R := ArithmeticActionSubgroupCondition Γ)
    (pairIdentity.coeffX_2 _ _ _ _ _ md').1 (e2 (pairIdentity.subIff_5 _ _ _ _ _ _ _ _ _ D.model sp).1) md'.ne
    (smImpl _) ((s1 _).2 ⟨_, ⟨𝔭, _, p1, p2.symm⟩, rfl⟩)
    (fun T t => ⟨colIdentityMemValuationSubring.arithmeticActionEqEval H.l2Impl T, fun γ a => ⟨H.aevalMemO (hΓ.1 γ a) t, fun δ b => H.addMemIsUnitNonsingInvIff (hΓ.1 γ a) (hΓ.1 δ b) t⟩⟩)
    (fun _ _ _ => Iff.rfl) (fun γ a W h => closedGtArithmeticAction H b1Impl submoduleInProof_8 hM natDegreeBound (hΓ.1 γ a) h)
    (singleMembership.imp fun S h => ⟨h.1, fun γ a => (h.2 γ a).imp fun _ b => ⟨b.1, b.2.1, b.2.2.2⟩⟩) (fun p a q b h => ?_) ?_ ?_
    {Y | ∃ 𝔥 T, IntegralIdentityLogCondition 𝔥 T ∧ Y = submoduleSubmodule 𝔥 T} ?_ (fun S => ⟨?_, ?_⟩) fun S' _ => s1 S'⟩
  · obtain ⟨δ, x, y⟩ := submoduleInProof_8.sep _ (smImpl _ p a) _ (smImpl _ q b) h
    obtain ⟨γ, u, w⟩ := natDegreeEqQ δ x
    exact ⟨γ, u, by rw [← i2Impl q, y, ← w p a, i2Impl]⟩
  · rintro _ ⟨k, s, f, hf, rfl⟩
    have lieLeNorm : IsAlgebraicInlIdentityCondition Γ k (∑ μ ∈ s, f μ) := fun γ a T t => by
      simp only [Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ m => (hf μ m).inv γ a T t
    refine ⟨?_, fun γ a T t h => by rw [lieLeNorm γ a T t, h, mul_zero]⟩
    have w := powMemSubmodule_4 univGt_2 (d := 0) (submoduleMembership_56 (Q := Set.univ) (LinearMap.funLeft ℂ ℂ (aevalEqPolynomial_2 N))
      (fun μ _ f h => (h.aevalEqPolynomial_2 H N).submoduleSubmodule trivial)
      (Submodule.sum_mem _ fun μ m => (valuationSubringInProof_44 H G hΓ (hf μ m)).submoduleSubmodule trivial)) e
    generalize ∑ μ ∈ s, f μ = F at lieLeNorm w
    have := transitionMapImpl (σ := aevalEqPolynomial_2 (N : ℚ)⁻¹) (smImpl _) (closedIdentity_2 b1Impl subringInProof_18 G submoduleInProof_8 w fun T t T' t' s hs => by
      obtain ⟨δ, x, rfl⟩ := submoduleInProof_8.sep T t T' t' ⟨s, fun z => md'.ne T' t' (by rw [hs, z, zero_smul]), hs⟩
      obtain ⟨γ, u, y⟩ := natDegreeEqQ δ x
      have y1Impl := y _ (smImpl N T t)
      rw [i1Impl] at y1Impl
      have := mvPolynomialAddBound γ (hΓ.1 γ u) (fun T t => by rw [y T t]; exact ((submoduleInProof_8.mem δ).1 x).2 _ (smImpl _ T t)) _ (smImpl N T t) s
        (by rw [y1Impl, i1Impl, hs])
      change F _ ^ e = _ * F _ ^ e
      rw [← y1Impl, i2Impl, lieLeNorm γ u _ (smImpl N T t), mul_pow, ← pow_mul, mul_comm k, pow_mul, ← this, ← pow_mul]
      congr 2; ring)
    convert this using 1
    refine Set.ext fun T => and_congr_right fun t => ?_
    simp [smImpl _ T t, i2Impl, e0.ne']
  · rintro _ ⟨k, P, hP, -, rfl⟩
    have w := powMemSubmodule_4 subalgebraGt_4 (d := 0) (evalMemSubmodule subalgebraGt_4 (d := 0) (x := fun T => co M (aevalEqPolynomial_2 (N : ℚ)⁻¹ T))
      (fun x => ((valuationSubringGt H b1Impl G submoduleInProof_8 x).aevalEqPolynomial_2 H _).submoduleSubmodule (matrixIsSymm_6 _ _)) hP) (2 * e)
    rw [mul_one, mul_assoc] at w
    obtain ⟨j, F, a, b, d⟩ := expIdentity_10 H G.maxIdentity hΓ.1 singleMembership subalgebraGt_4 (d := 0) w fun γ m T t => by
      obtain ⟨s, -, hs⟩ : IdealIndRenameBindData (co M (aevalEqPolynomial_2 (N : ℚ)⁻¹ T)) (co M (aevalEqPolynomial_2 (N : ℚ)⁻¹ (arithmeticActionImpl γ.1 T))) := m.2 T t
      have := colIdentityMemValuationSubring.aevalIdentity_33 hP (RingHom.id ℂ) s (co M (aevalEqPolynomial_2 (N : ℚ)⁻¹ T))
      change eval _ P ^ _ = _ * eval _ P ^ _
      rw [pow_mul _ e, ← mvPolynomialAddBound γ m.1 m.2 T t s hs, hs, ← pow_mul, mul_comm _ k, pow_mul s, ← mul_pow]
      exact congrArg (· ^ _) this
    obtain ⟨s, u, x, rfl⟩ := split H hΓ.1 a (fun μ h => h.1) b
    exact ⟨_, ⟨_, s, u, fun μ m => (x μ m).2.1.natDegreeIdentity H pairIdentity.conjInProof_27 G.maxIdentity (x μ m).1 (x μ m).2.2, rfl⟩,
      fun T t => (d T t).trans (by simp [e0.ne'])⟩
  · rintro _ ⟨𝔥, T, a, rfl⟩
    exact ⟨fun _ h => h.1, fun γ m => let ⟨lieInProof_140, x, y⟩ := mulVecLinIff H pairIdentity.coeffX_6 modelInProof_3 (hΓ.1 γ m) a; ⟨lieInProof_140, _, x, y⟩⟩
  · rintro ⟨𝔥, ⟨T, t⟩, rfl⟩
    obtain ⟨-, -, x, -, y, -⟩ := (sizeInProof g r).2.2 T t.1
    obtain ⟨lieInProof_140, a, b⟩ := y 𝔥 t
    exact ⟨_, ⟨lieInProof_140, T, a, rfl⟩, by rw [(x lieInProof_140 a).2, b]⟩
  · rintro ⟨_, ⟨𝔥, T, a, rfl⟩, rfl⟩
    have := (((sizeInProof g r).2.2 T a.1).2.2.1 𝔥 a).2
    exact ⟨𝔥, ⟨T, this ▸ ⟨a.1, by rw [sub_self]; exact zero_mem _⟩⟩, by rw [this]⟩

end OptimalSubvarieties.JacobiForms
