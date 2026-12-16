import P.MixedShimuraVarieties.JacobiForms.FinSumFinEquivTransposeSmul

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.JacobiForms
open Matrix Complex SiegelModularVarieties MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))}

theorem dimInProof_14 {A : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} (h : F.ClosedImpl X 𝓕 = F.ClosedImpl X 𝓕') (subMembershipSubalgebra : Set A → Prop) :
    F.dim X 𝓕 = F.dim X 𝓕' ∧ (F.ClosedConditionIsLeastCondition X 𝓕 subMembershipSubalgebra → F.ClosedConditionIsLeastCondition X 𝓕' subMembershipSubalgebra) ∧ (F.ClosedConditionCondition_2 X 𝓕 subMembershipSubalgebra → F.ClosedConditionCondition_2 X 𝓕' subMembershipSubalgebra) := by
  have a : F.Subvariety X 𝓕 = F.Subvariety X 𝓕' := by unfold F.Subvariety; rw [h]
  have b : F.dim X 𝓕 = F.dim X 𝓕' := by unfold F.dim F.chains; rw [a]
  refine ⟨b, ?_, ?_⟩
  · unfold F.ClosedConditionIsLeastCondition; rw [a]; exact id
  · unfold F.ClosedConditionCondition_2 F.Optimal F.defect; rw [a, b]; exact id

theorem closedMemArithmeticAction_2 (H : LstSubgroupCondition) (submoduleInProof_8 : OffMonoBaseVarTData g r M 𝒯) {γ : submoduleAddSubmonoid (g + r)} (p : baseVarInProof γ) {W} (h : F.ClosedImpl (detEqUniv g r) (F.isHomogeneousIdentity (co M)) W) :
    F.ClosedImpl (detEqUniv g r) (F.isHomogeneousIdentity (co M)) {T ∈ detEqUniv g r | arithmeticActionImpl γ.1 T ∈ W} := by
  obtain ⟨e, e0, finsuppAntidiagIffDegree⟩ := submoduleInProof_8.mono
  obtain ⟨π, ζ, -, -, k⟩ := finsuppAntidiagIffDegree γ p
  refine closedMembership (fun T t => H.aevalMemO p t) (fun x => ζ (x.1, (π x.1).symm x.2)) (fun x => (x.1, (π x.1).symm x.2))
    (fun T t => ?_) h
  obtain ⟨s, s1, s2⟩ := k T t
  refine ⟨s, fun z => pow_ne_zero e (H.matrixNeZero_3 p t) (by rw [← s1, z, zero_pow (by omega)]), funext fun x => ?_⟩
  simpa [mul_assoc] using s2 (x.1, (π x.1).symm x.2)

theorem closedGtArithmeticAction (H : LstSubgroupCondition) (b1Impl : B1Impl) (submoduleInProof_8 : OffMonoBaseVarTData g r M 𝒯) (hM : 0 < M) {N : ℕ} (natDegreeBound : N ∣ M) {γ : submoduleAddSubmonoid (g + r)} (p : baseVarInProof γ)
    {W} (h : F.ClosedImpl (detEqUniv g r) (F.isHomogeneousIdentity (co M)) W) :
    F.ClosedImpl (detEqUniv g r) (F.isHomogeneousIdentity fun T => co M (aevalEqPolynomial_2 (N : ℚ)⁻¹ T)) {T ∈ detEqUniv g r | aevalEqPolynomial_2 (N : ℚ)⁻¹ (arithmeticActionImpl γ.1 T) ∈ W} := by
  obtain ⟨γ₀, b, κ, d⟩ := H.mulEqSubring p
  obtain ⟨δ, e⟩ := H.intermediateFieldEqTrdeg γ₀ (0 : subringInProof_9 g r ℤ) (c := 0) isSymm_zero fun i j => ⟨0, by simp [matrixInProof_81]⟩
  obtain ⟨L, rfl⟩ := natDegreeBound
  have n0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_right hM).ne'
  have analyticAtInProof : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_left hM).ne'
  have lieLeNorm : ∀ (o : Ox r) j, ∃ n : ℤ, inlIdentity o j = n := fun o j => by
    rcases o with _ | o
    · exact ⟨0, rfl⟩
    · simp only [inlIdentity, Option.elim]; split_ifs
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩]
  choose m hm using lieLeNorm
  have vAddRingChar : ∀ o, (matrixInProof_4 ((N : ℚ)⁻¹ • matrixInProof_81 b) *ᵥ fun j => (inlIdentity o j : ℝ)) =
      fun i => ((L * (b *ᵥ m o) i : ℤ) : ℝ) / (N * L : ℕ) := fun o => by
    funext i
    simp only [Matrix.mulVec, dotProduct, hm, matrixInProof_4, matrixInProof_81, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  choose π ζ hπ using fun x : elimAddCases g r (N * L) => subringIdentityEqMul hM (fun i => L * (b *ᵥ m x.1) i) x.2
  have subIsSymm := fun v => matrixIsSymm_3 (H.isSymmInProof_5 1 ((N : ℚ)⁻¹ • matrixInProof_81 b) (d.subIsSymm.smul ((N : ℚ)⁻¹ * (N : ℚ)⁻¹)) v)
  have t1 : toR (1 : matrixSymplecticGroup g ℚ) = 1 := by simp [toR]
  have c1 := closedMembership (a := fun T => mvPolynomialEqAeval (rankLeMinpoly T) (morGt T + matrixInProof_4 ((N : ℚ)⁻¹ • matrixInProof_81 b))
    (ssImpl T + matrixInProof_12 (mvPolynomialPolynomial_2 1 ((N : ℚ)⁻¹ • matrixInProof_81 b) (((N : ℚ)⁻¹ * (N : ℚ)⁻¹) • κ) (morGt T))))
    (fun T t => H.zModIff t.2 _ (((H.maxLeMaxRightMap g r).1 T t).2.1.add (subIsSymm _)))
    (fun x => ζ x * charPIsLocalRing (evalGtIdentity x.1) (matrixInProof_12 (matrixInProof_4 (((N : ℚ)⁻¹ * (N : ℚ)⁻¹) • κ)))) (fun x => (x.1, π x)) (fun T t => by
      obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep t
      rw [H.subIsSymmEq hτ v hs, H.morGtEqV hτ v hs, H.sIdentity_12 hτ v hs]
      have u := hs.add (subIsSymm v)
      refine ⟨1, one_ne_zero, funext fun x => ?_⟩
      rw [one_smul, addIdentity_11 b1Impl (H.zModIff hτ _ u), addIdentity_11 b1Impl t, H.subIsSymmEq hτ v hs, H.morGtEqV hτ v hs, H.sIdentity_12 hτ v hs,
        H.subIsSymmEq hτ _ u, H.morGtEqV hτ _ u, H.sIdentity_12 hτ _ u, mvPolynomialPolynomial_2, t1, Matrix.one_mul, matrixInProof_12, Matrix.map_add _ ofReal_add,
        addEqMul_19, addEqMul_19, ← matrixInProof_12, ← matrixInProof_12, matrixEqSubringIdentity_3, Matrix.add_mulVec, vAddRingChar]
      linear_combination (charPIsLocalRing (evalGtIdentity x.1) s * charPIsLocalRing (evalGtIdentity x.1) (matrixInProof_12 (matrixInProof_4 (((N : ℚ)⁻¹ * (N : ℚ)⁻¹) • κ)))) * hπ x τ _) h
  convert transitionMapImpl (σ := aevalEqPolynomial_2 (N : ℚ)⁻¹) (fun T t => (H.pullIdentity_8 _ t).1) (closedMemArithmeticAction_2 H submoduleInProof_8 e.baseVarInProof_4 c1) using 1
  refine Set.ext fun T => and_congr_right fun t => ?_
  have a1 := (H.pullIdentity_8 (N : ℚ)⁻¹ t).1
  simp only [Set.mem_ofPred_eq, a1, H.aevalMemO e.baseVarInProof_4 a1, true_and]
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep t
  have z : ∀ v : subringInProof_9 g r ℝ, matrixInProof_12 (mvPolynomialPolynomial_2 (derivationInProof γ₀.1) (matrixInProof_81 0) 0 v) = 0 ∧ matrixInProof_4 (matrixInProof_81 (0 : subringInProof_9 g r ℤ)) = 0 := fun v => by
    simp [mvPolynomialPolynomial_2, bkImpl, matrixInProof_4, matrixInProof_81, matrixInProof_12]
  have a2 := colIdentityMemValuationSubring.arithmeticActionMembership H.l2Impl γ₀ hτ
  rw [H.arithmeticActionIdentity_132 _ d hτ v hs, mulIdentity_574, H.mulMembershipEqToR hτ _ (hs.smul _) e, (z _).1, (z v).2, add_zero, add_zero,
    H.subIsSymmEq a2 _ (hs.smul _), H.morGtEqV a2 _ (hs.smul _), H.sIdentity_12 a2 _ (hs.smul _), mvPolynomialPolynomial_2, mvPolynomialPolynomial_2, t1, Matrix.one_mul]

theorem subgroupIdentity_3 (H : LstSubgroupCondition) (submoduleInProof_8 : OffMonoBaseVarTData g r M 𝒯) {σ : Pt (g + r) → Pt (g + r)} {D} (m : ∀ T ∈ D, σ T ∈ detEqUniv g r) :
    up (detEqUniv g r) (co M) σ D = fixedFieldMemIcc (subgroupInProof_5 g r M) (σ '' D) := by
  ext T; constructor
  · rintro ⟨t, p, hp, e⟩
    obtain ⟨γ, a, b⟩ := submoduleInProof_8.sep _ (m p hp) T t e
    exact ⟨γ, a, _, ⟨p, hp, rfl⟩, b⟩
  · rintro ⟨γ, a, _, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨H.aevalMemO ((submoduleInProof_8.mem γ).1 a).1 (m p hp), p, hp, ((submoduleInProof_8.mem γ).1 a).2 _ (m p hp)⟩
theorem submoduleSubmoduleIdentity_8 (H : LstSubgroupCondition) (sizeInProof : LieIntegralBoundCondition) (pu : MatrixPullCondition) (t : ℚ) {𝔥 : Lie (g + r)} {T} (a : IntegralIdentityLogCondition 𝔥 T) :
    ∃ lieInProof_140, IntegralIdentityLogCondition lieInProof_140 (aevalEqPolynomial_2 t T) ∧ aevalEqPolynomial_2 t '' submoduleSubmodule 𝔥 T = submoduleSubmodule lieInProof_140 (aevalEqPolynomial_2 t T) := by
  obtain ⟨x, y, -, -, z⟩ := (pu g r r (t • 1)).1 T a.1
  obtain ⟨-, le, ad, -⟩ := (sizeInProof g r).2.2 T a.1
  obtain ⟨n, e, -⟩ := z 𝔥 (ad 𝔥 a).1
  rw [(H.pullIdentity_8 t a.1).2.2.2.1, Set.image_congr fun T' (h : T' ∈ submoduleSubmodule 𝔥 T) => (H.pullIdentity_8 t h.1).2.2.2.1]
  refine ⟨_, ⟨x, n.2.1, Submodule.span_mono (Set.image_mono ?_) ((sizeInProof g r).2.2 _ x).1.2.2⟩, e⟩
  rw [y]
  exact LieSubalgebra.lieSpan_mono fun A ⟨c, a', v, S, h, k⟩ => ⟨c, a', v, S, le 𝔥 a.2.2 h, k⟩
theorem mulVecLinIff (H : LstSubgroupCondition) (mulVecLinArithmeticAction : SymplecticGroupSubDepCondition) (modelInProof_3 : SubDerivationCondition) {γ : submoduleAddSubmonoid (g + r)} (p : baseVarInProof γ) {𝔥 : Lie (g + r)} {T} (a : IntegralIdentityLogCondition 𝔥 T) :
    ∃ lieInProof_140, IntegralIdentityLogCondition lieInProof_140 (arithmeticActionImpl γ.1 T) ∧ arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔥 T = submoduleSubmodule lieInProof_140 (arithmeticActionImpl γ.1 T) := by
  obtain ⟨lieInProof_140, j⟩ := (mulVecLinArithmeticAction _ _ (H.derivationMemSymplecticGroup γ)).1 𝔥
  obtain ⟨-, x, y, -⟩ := ((modelInProof_3 g r _ ((H.prodEqMul g r).2.2.1 γ p).1).2.2.2 𝔥 lieInProof_140 j).2.2 T a.1
  rw [show arithmeticActionImpl γ.1 = castToBlocks (derivationInProof γ.1) from funext (arithmeticActionIdentity_9 _)]
  exact ⟨lieInProof_140, x a, y⟩

theorem pairIdentitySubmoduleMatrix_2 (pairIdentity : CoefficientNormConjData) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition) (sizeInProof : LieIntegralBoundCondition) (modelInProof_3 : SubDerivationCondition) (pu : MatrixPullCondition) (tr : BijOnClosedCondition)
    (b1Impl : B1Impl) (go : SubMembershipValuationCondition) (hb : MBImpl) (finsuppAntidiagIffDegree : OptimalSubvarieties.CharZeroCardCondition) (mu' : SubIsSymmCondition_2) (fderivGt : SubringMonomialIsOfFinAdCondition) (al : SubringSpecCondition) (subringInProof_18 : ValuationConditionDifferentiableOn) : ForAllDataSubgroupConditionCondition := by
  intro z g r Γ hΓ
  have H : LstSubgroupCondition := ⟨pairIdentity.coeffX, pairIdentity.submoduleMatrix_17, m1, prodEqMul, maxLeMaxRightMap, modelInProof⟩
  obtain ⟨N, inlInr_2, hN⟩ := hΓ.2
  obtain ⟨M₀, p₀, h⟩ := (((go g).depGt (mu' g)).depGt (al g)).depGt (z g)
  have hM := Nat.mul_pos p₀ inlInr_2
  have natDegreeBound : N ∣ M₀ * N := Dvd.intro_left M₀ rfl
  obtain ⟨⟨⟨⟨c, 𝒯, G⟩, mu'⟩, al⟩, z⟩ := h _ hM (Dvd.intro N rfl)
  generalize M₀ * N = M at *
  have s0 : ∀ S ∈ (⊥ : Sub r), S.IsSymm := fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero
  obtain ⟨D⟩ := mu' r ⊥ s0
  have submoduleInProof_8 := hb g r M c 𝒯 G
  obtain ⟨⟨finiteSet, md'⟩, -⟩ := finsuppAntidiagIffDegree g r M c 𝒯 G
  obtain ⟨sp, zilberPinkConjectureEqToL⟩ := al r ⊥ D
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 inlInr_2.ne'
  have i1Impl := tIdentity_3 (g := g) (r := r) (inv_mul_cancel₀ n)
  have i2Impl := tIdentity_3 (g := g) (r := r) (mul_inv_cancel₀ n)
  have smImpl := fun t T (h : T ∈ detEqUniv g r) => (H.pullIdentity_8 t h).1
  have u0 : ∀ 𝔥 : Lie (g + r), detNeAlgebraMap g ⊥ ≤ 𝔥 := fun 𝔥 => LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 h]; simp)
  obtain ⟨e1, e2, e3'⟩ := dimInProof_14 (X := detEqUniv g r) (𝓕 := D.isHomogeneousIdentity) (𝓕' := F.isHomogeneousIdentity (co M)) (funext fun W => propext (by
    have := ((fderivGt g r M c 𝒯 G ⊥ D).2.1 ⊤).2.1 W
    rw [Subfield.coe_top] at this
    refine this.trans (and_iff_left_of_imp fun cl T t => ?_)
    rw [(((sizeInProof g r).2.2 T (computableGtSub cl t)).2.2.2.2.2 ⊥ s0).2.2.2]
    rintro _ ⟨S, h, rfl⟩
    obtain rfl : S = 0 := by simpa [submoduleMatrix_6] using h
    simpa [distBound_6] using t)) D.subMembershipSubalgebra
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
  refine fin pairIdentity.submoduleMatrix_13 pairIdentity.submoduleMatrix_71 pairIdentity.subgroupInProof_21 pairIdentity.conjInProof_32 tr (a := fun γ : submoduleAddSubmonoid (g + r) => arithmeticActionImpl γ.1) (Γ := Γ) (σ := aevalEqPolynomial_2 (N : ℚ)⁻¹)
    (pairIdentity.coeffX_2 _ _ _ _ _ md').1 (e2 (pairIdentity.subIff_5 _ _ _ _ _ _ _ _ _ D.model sp).1) (e3' fun V h => z r ⊥ D V h trivial) md'.ne
    (smImpl _) ((s1 _).2 ⟨_, ⟨𝔭, _, p1, p2.symm⟩, rfl⟩) ?_
    (fun T t => ⟨colIdentityMemValuationSubring.arithmeticActionEqEval H.l2Impl T, fun γ a => ⟨H.aevalMemO (hΓ.1 γ a) t, fun δ b => H.addMemIsUnitNonsingInvIff (hΓ.1 γ a) (hΓ.1 δ b) t⟩⟩)
    (fun _ _ _ => Iff.rfl) (fun γ a W h => closedGtArithmeticAction H b1Impl submoduleInProof_8 hM natDegreeBound (hΓ.1 γ a) h)
    (singleMembership.imp fun S h => ⟨h.1, fun γ a => (h.2 γ a).imp fun _ b => ⟨b.1, b.2.1, b.2.2.2⟩⟩) (fun p a q b h => ?_) ?_ ?_
    {Y | ∃ 𝔥 T, IntegralIdentityLogCondition 𝔥 T ∧ Y = submoduleSubmodule 𝔥 T} ?_ (fun S => ⟨?_, ?_⟩) fun S' _ => s1 S'
  · have := zilberPinkConjectureEqToL 𝔭 _ p1 (u0 _)
    rw [finrank_bot, add_zero, p2, p3Impl, e1] at this
    rw [subgroupIdentity_3 H submoduleInProof_8 (smImpl _), ← this]
    congr 2
    exact Set.Subset.antisymm (by rintro _ ⟨T, t, rfl⟩; exact smImpl _ T t) fun T t => ⟨_, smImpl N T t, i1Impl T⟩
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
