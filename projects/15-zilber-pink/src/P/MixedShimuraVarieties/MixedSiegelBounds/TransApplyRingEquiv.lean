import P.MixedShimuraVarieties.MixedSiegelBounds.MvPolynomialGt
import P.MixedShimuraVarieties.MixedSiegelBounds.TransitionMap
import P.SiegelModularVarieties.LieNormalizers.BinaryPolynomial

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex SiegelModularVarieties NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma submoduleInProof_3.mono {k : snocLast} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {t t' : ℝ} (h : submoduleInProof_3 k P t) (i : ∀ O, Q O → P O)
    (le : t ≤ t') : submoduleInProof_3 k Q t' := fun S hS =>
  (h S fun v hvImpl => (hS v hvImpl).imp fun O x => ⟨i O x.1, x.2⟩).trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))
lemma logIdentity_2 (h0 : submoduleField) {κ : Type} [Fintype κ] {k k' : snocLast} [NumberField k] [NumberField k'] {y : κ → k} {y' : κ → k'}
    (e : ∀ i, (y' i : ℂ) = y i) : ht y' = ht y := by
  have one : ∀ (k : snocLast) [NumberField k] (x : k), sInfAlg ![(x : ℂ), 1] = Height.logHeight₁ x / Module.finrank ℚ k := fun k _ x =>
    ((h0.1 _ _).1 _ ⟨k, inferInstance, ![x, 1], 1, one_ne_zero, fun c => by simpa using congrFun c 1,
      fun i => by fin_cases i <;> simp, by
        rw [div_mul_cancel₀ _ (Nat.cast_pos.2 Module.finrank_pos).ne', Height.logHeight₁_eq_logHeight]⟩).1
  simp only [ht, Finset.sum_div, ← one, e]
lemma valueNonneg_2 {κ : Type} [Fintype κ] {k : snocLast} [NumberField k] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
lemma isAlgebraicMvPolynomial {M : ℕ} (h : 0 < M) : IsAlgebraic ℚ (ThetaGaloisOrbits.mvPolynomialInProof_7 M) := by
  have := (SiegelModularVarieties.hPowIdentity_8.isPrimitiveRoot (n := 8 * M ^ 2) (by positivity)).isIntegral (by positivity)
  push_cast at this
  exact this.tower_top.isAlgebraic

lemma submoduleGtLog (A : SiegelModularVarieties.hPowIdentity_8.IsUnitCondition) (wt : kroneckerMapTraceEnd) {κ κ' : Type} [Fintype κ] [Fintype κ'] (K k k' : snocLast) [NumberField k] [NumberField k']
    {ξ : κ → ℂ} {η : κ' → ℂ} (hk : k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ)) {n N : ℕ} (inlInr_2 : 0 < N)
    (aIdentity_10 : ∀ (O : ValuationSubring ℂ) σ, O.valuation (N : ℂ) = 1 → IsAlgebraicValuationCondition O σ → ∀ a ∈ K, σ a = a)
    (isAlgebraicInProof_151 : ∀ a, IsAlgebraic ℚ (η a)) (natAddEqOne : (numberFieldHeight k η).ncard ≤ n) {σ₀ : ℂ ≃+* ℂ} (s0 : ∀ a ∈ K, σ₀ a = a) (kkImpl : k ≤ k')
    (transApply : ∀ a, σ₀ (ξ a) ∈ k') {t : ℝ} (t0 : 0 ≤ t)
    (H : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (∀ a, σ (ξ a) = σ₀ (ξ a)) → ∀ (k₃ : snocLast) [NumberField k₃], k ≤ k₃ →
      (∀ a, η a ∈ k₃) → (∀ a, σ (η a) ∈ k₃) → submoduleInProof_3 k₃ (NotInPrimeSubalgebraCondition η fun a => σ (η a)) t) :
    submoduleInProof_3 k' (NotInPrimeSubalgebraCondition ξ fun a => σ₀ (ξ a)) (Real.log N + n ^ 3 * t) := by
  classical
  have subalgebraInProof_15 : K ≤ k := hk ▸ le_sup_left
  have mk : ∀ a, ξ a ∈ k := fun a => hk ▸ adjoinIffMvPolynomial K ξ a
  have fx : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (∀ a, σ (ξ a) = ξ a) → ∀ a ∈ k, σ a = a := fun σ a b => hk ▸ aIdentity_83 a b
  have := numberFieldIntermediateField k isAlgebraicInProof_151
  have hTransApply_2 := (ncardLeFinrank k _ (adjoinIffMvPolynomial k η)).1
  refine ((wt k').1 _ (Finset.insertNone hTransApply_2.toFinset) (fun o O => o.elim (O.valuation (N : ℂ) < 1) fun specCommRingCat_9 =>
    NotInPrimeSubalgebraCondition η (fun a => σ₀ (specCommRingCat_9 a)) O) (fun o => o.elim (Real.log N) fun _ => (n * n : ℕ) * t) _ ?_ ?_).mono (fun _ x => x) ?_
  · rintro (_ | specCommRingCat_9) h₀
    · exact (wt k').2.1 N inlInr_2
    obtain ⟨ρ, hρ, rfl⟩ := (Set.Finite.mem_toFinset _).1 (Finset.some_mem_insertNone.1 h₀)
    have s1 : ∀ a ∈ K, (ρ.trans σ₀) a = a := fun a ha => by rw [RingEquiv.trans_apply, hρ a (subalgebraInProof_15 ha), s0 a ha]
    have hIsAlgebraicIdentity_24 : ∀ a, IsAlgebraic ℚ (σ₀ (ρ (η a))) := fun a => SiegelModularVarieties.hPowIdentity_8.isAlgebraicAdjoin_6 (ρ.trans σ₀ : ℂ →+* ℂ) (isAlgebraicInProof_151 a)
    have := numberFieldIntermediateField k' isAlgebraicInProof_151
    have sub : numberFieldHeight k' η ⊆ numberFieldHeight k η := fun _ ⟨τ, x, e⟩ => ⟨τ, fun a ha => x a (kkImpl ha), e⟩
    have d2 := valuationIffTotalDegree A k' isAlgebraicInProof_151 ((Set.ncard_le_ncard sub hTransApply_2).trans natAddEqOne)
    have prodEqMul := adjoinIffMvPolynomial k' η
    have l2Impl : k' ≤ k' ⊔ IntermediateField.adjoin ℚ (Set.range η) := le_sup_left
    generalize k' ⊔ IntermediateField.adjoin ℚ (Set.range η) = k₂ at this d2 prodEqMul l2Impl
    have := numberFieldIntermediateField k₂ hIsAlgebraicIdentity_24
    have d3 := valuationIffTotalDegree A k₂ hIsAlgebraicIdentity_24 (c := n) (by
      refine (Set.ncard_le_ncard (t := (fun x a => σ₀ (x a)) '' numberFieldHeight k η) ?_ (hTransApply_2.image _)).trans
        ((Set.ncard_image_le hTransApply_2).trans natAddEqOne)
      rintro _ ⟨τ, x, rfl⟩
      refine ⟨_, ⟨((ρ.trans σ₀).trans τ).trans σ₀.symm, fx _ (fun a ha => ?_) fun a => ?_, rfl⟩, by ext a; simp⟩
      · rw [RingEquiv.trans_apply, RingEquiv.trans_apply, s1 a ha, x a (l2Impl (kkImpl (subalgebraInProof_15 ha))), RingEquiv.symm_apply_eq, s0 a ha]
      · simp only [RingEquiv.trans_apply]
        rw [hρ _ (mk a), x _ (l2Impl (transApply a)), RingEquiv.symm_apply_apply])
    exact ((wt k').2.2.2 _ _ _ (n * n) (l2Impl.trans le_sup_left)).2 (d3.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ d2))
      (H (ρ.trans σ₀) s1 (fun a => by rw [RingEquiv.trans_apply, hρ _ (mk a)]) _ (kkImpl.trans (l2Impl.trans le_sup_left))
        (fun a => le_sup_left (a := k₂) (prodEqMul a)) (adjoinIffMvPolynomial k₂ fun a => σ₀ (ρ (η a))))
  · rintro O - ⟨σ, s1, s2⟩
    rcases ((O.valuation_le_one_iff _).2 (natCast_mem O N)).lt_or_eq with x | x
    · exact ⟨none, Finset.none_mem_insertNone, x⟩
    refine ⟨some _, Finset.some_mem_insertNone.2 ((Set.Finite.mem_toFinset _).2 ⟨σ.trans σ₀.symm,
      fx _ (fun a ha => ?_) fun a => ?_, rfl⟩), σ, s1, funext fun a => by simp⟩
    · rw [RingEquiv.trans_apply, aIdentity_10 O σ x s1 a ha, RingEquiv.symm_apply_eq, s0 a ha]
    · rw [RingEquiv.trans_apply, ← congrFun s2 a, RingEquiv.symm_apply_apply]
  · rw [Finset.sum_insertNone]
    simp only [Option.elim, Finset.sum_const, nsmul_eq_mul]
    rw [← Set.ncard_eq_toFinset_card _ hTransApply_2]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 natAddEqOne) (by positivity)).trans_eq ?_)
    push_cast; ring
lemma ackBound {h L s σ δ n B C EqvSymCondition continuousGtFderiv lamIdentity W : ℝ} {c : ℕ} (h0 : 0 ≤ h) (hLNonneg : 0 ≤ L) (n0 : 0 ≤ n) (constantZeroImpl : 0 < B) (naturalInProof_38 : 1 ≤ δ) (hLamIdentityNonneg_3 : 0 ≤ lamIdentity)
    (submoduleInProof_24 : 0 ≤ W) (hSBound_13 : s ≤ δ) (hσ : σ ≤ (1 + 4 * |C|) / B) (hB : 2 * |EqvSymCondition| * (n ^ 3 * (1 + 4 * |C|) + n) ≤ B)
    (e1 : L ≤ continuousGtFderiv * δ ^ 2 + (s * lamIdentity + n ^ 3 * (h * σ + s * (W * δ ^ (2 * c)))))
    (e3Impl : h ≤ EqvSymCondition * (L + n * (h / B + W * δ ^ (2 * c)) + δ)) :
    n * δ + h + 2 ≤ (n + 2 * |EqvSymCondition| * (|continuousGtFderiv| + lamIdentity + (n ^ 3 + n) * W + 1) + 2) * δ ^ (2 * c + 2) := by
  have δ0 : 0 ≤ δ := by linarith
  have DerivationMvPowerSeriesCondition : δ ^ 2 ≤ δ ^ (2 * c + 2) := pow_le_pow_right₀ naturalInProof_38 (by omega)
  have ZY : δ * (W * δ ^ (2 * c)) ≤ W * δ ^ (2 * c + 2) := by
    rw [mul_left_comm, ← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ naturalInProof_38 (by omega)) submoduleInProof_24
  have ContainsSpecialLinearPtsCondition : 0 ≤ W * δ ^ (2 * c) := by positivity
  generalize W * δ ^ (2 * c) = Y at *
  generalize δ ^ (2 * c + 2) = Z at *
  have SubmoduleMatrixCondition_2 : δ ≤ Z := by nlinarith
  have e4 : L + n * (h / B + Y) + δ ≤ (n ^ 3 * (1 + 4 * |C|) + n) * (h / B) + (|continuousGtFderiv| + lamIdentity + (n ^ 3 + n) * W + 1) * Z := by
    have a1 : continuousGtFderiv * δ ^ 2 ≤ |continuousGtFderiv| * Z := mul_le_mul (le_abs_self _) DerivationMvPowerSeriesCondition (by positivity) (abs_nonneg _)
    have a2 : s * lamIdentity ≤ Z * lamIdentity := mul_le_mul_of_nonneg_right (hSBound_13.trans SubmoduleMatrixCondition_2) hLamIdentityNonneg_3
    have a3 := mul_le_mul_of_nonneg_left hσ (show (0 : ℝ) ≤ n ^ 3 * h by positivity)
    have a4Impl := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hSBound_13 ContainsSpecialLinearPtsCondition).trans ZY) (show (0 : ℝ) ≤ n ^ 3 by positivity)
    have ackBound_2 := mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left ContainsSpecialLinearPtsCondition naturalInProof_38).trans ZY) n0
    have ackBound_3 : n ^ 3 * h * ((1 + 4 * |C|) / B) = n ^ 3 * (1 + 4 * |C|) * (h / B) := by ring
    linarith
  have a1 := e3Impl.trans (mul_le_mul (le_abs_self EqvSymCondition) e4 (by positivity) (abs_nonneg _))
  have a2 := mul_le_mul_of_nonneg_right hB (div_nonneg h0 constantZeroImpl.le)
  rw [mul_div_cancel₀ _ constantZeroImpl.ne'] at a2
  have a3 := mul_le_mul_of_nonneg_left SubmoduleMatrixCondition_2 n0
  linarith

lemma subInProof_68 : IsSymmSubCondition (⊥ : Sub r) := fun S x => by rw [(Submodule.mem_bot ℚ).1 x]; exact isSymm_zero
lemma mulVecIdentity (l : submoduleFrame) {M N : ℕ} {𝔲 : Sub r} (D : distLeAdd g r M 𝔲) {p T : Pt (g + r)} (pm : p ∈ detEqUniv g r)
    (subgroupInProof : T ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) p) (s : TotalDegreeCondition (detNeAlgebraMap g 𝔲 ⊔ closedBallMembership ⊥ T) N) : D.EncArrTopEncData (D.aevalIdentity_2 p) N := by
  obtain ⟨a1, a2⟩ := lieBound l subInProof_68 subgroupInProof.1
  have le : detNeAlgebraMap g ⊥ ≤ detNeAlgebraMap g 𝔲 := by
    unfold detNeAlgebraMap
    refine LieSubalgebra.lieSpan_mono ?_
    rintro _ ⟨S, x, e⟩
    exact ⟨S, bot_le (a := 𝔲) x, e⟩
  obtain ⟨u1, primrecGtUnpair, -⟩ := finrankLtMinpolyIdentity l D.symm (a1.inlEqMvPolynomial l) ((submoduleSubmoduleInclusion_7 l subInProof_68 subgroupInProof.1).trans (submoduleSubmoduleInclusion (sup_le_sup_left le _) T))
  refine ⟨_, T, a1.up le_sup_right u1.2.1, s, ?_⟩
  rw [distLeAdd.aevalIdentity_2, ← submoduleSubmoduleIdentity_7 l D.symm pm subgroupInProof]
  exact congrArg _ (Set.Subset.antisymm (submoduleSubmoduleInclusion (sup_le ((le_sup_left.trans a2).trans le_sup_right) le_sup_left) T) primrecGtUnpair)
lemma logLeFinrank {M c : ℕ} {𝔲 : Sub r} (D : distLeAdd g r M 𝔲) {V : Set (Pt (g + r))} {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) {X C : ℝ}
    (logLeSubmodule : 2 ≤ X) (cutHsPolynomialIdentity : ∀ s ∈ detEqUniv g r, ∀ (k N : ℕ) (S : Finset (Pt (g + r))), 1 ≤ N →
      (∀ p ∈ S, p ∈ V ∧ F.dim (detEqUniv g r) D.isHomogeneousIdentity (D.aevalIdentity_2 p) = k ∧ ∃ 𝔥, OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership s p) ∧ TotalDegreeCondition 𝔥 N ∧
        ∀ T ∈ detEqUniv g r, OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership s T) → T ∈ D.aevalIdentity_2 p) → (∀ p ∈ S, ∀ q ∈ S, IdealIndRenameBindData (D.θ p) (D.θ q) → p = q) →
      C * (N : ℝ) ^ ((2 * (c + 1) : ℕ) : ℝ)⁻¹ < S.card → ∃ p ∈ S, D.ClosedConditionDimCondition V p) (S : Finset (Fin D.n × Fin D.n → ℂ))
    (hS : ∀ a ∈ S, ∃ T', T' ∈ V ∧ D.zilberPinkConjectureEqToL (D.aevalIdentity_2 T') = D.zilberPinkConjectureEqToL (D.aevalIdentity_2 T) ∧ ¬ D.ClosedConditionDimCondition V T' ∧ rtImpl (D.θ T') = a ∧ LieTCondition 𝔲 ((X ^ 2) ^ c) T T') :
    (S.card : ℝ) ≤ |C| * X := by
  classical
  choose! f pairIdentity f1 f4 f2 f3Impl using hS
  have inj : Set.InjOn f S := fun a ha a' ha' e => by rw [← f2 a ha, e, f2 a' ha']
  have one : (1 : ℝ) ≤ X ^ 2 := by nlinarith
  have := _root_.mt (cutHsPolynomialIdentity T hT (D.zilberPinkConjectureEqToL (D.aevalIdentity_2 T)) ⌊(X ^ 2) ^ c⌋₊ (S.image f) (Nat.le_floor (by exact_mod_cast one_le_pow₀ one))
    ?_ ?_) ?_
  · rw [Finset.card_image_of_injOn inj, not_lt] at this
    refine this.trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.floor_le (by positivity)).trans
      (pow_le_pow_right₀ one (Nat.le_succ c))) (by positivity)).trans_eq ?_
    rw [← pow_mul, Real.pow_rpow_inv_natCast (by linarith) (by omega)]
  · refine Finset.forall_mem_image.2 fun a ha => ?_
    obtain ⟨𝔮, N', q1Impl, q2Impl, q3Impl, q4Impl⟩ := f3Impl a ha
    exact ⟨pairIdentity a ha, f1 a ha, 𝔮, q2Impl, prodLeDegree q3Impl (Nat.le_floor q1Impl), fun T'' h1 h2 => xMembership _ (q4Impl T (yMemSubmoduleSubmodule _ hT) T'' h1 h2)⟩
  · refine Finset.forall_mem_image.2 fun a ha => Finset.forall_mem_image.2 fun a' ha' e => ?_
    rw [show a = a' by rw [← f2 a ha, ← f2 a' ha', mulDivMulLeftEq e]]
  · rintro ⟨_, h, jp⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    exact f4 a ha jp
lemma finrankPos (A : SiegelModularVarieties.hPowIdentity_8.IsUnitCondition) (E : Subfield ℂ) [FiniteDimensional ℚ E] (K : snocLast) [NumberField K] (mulIdentity_290 : ∀ ⦃a⦄, a ∈ E → a ∈ K)
    {κ : Type} [Fintype κ] {x : κ → ℂ} {d : ℕ} (dl : F.IntermediateFieldFiniteDimensional E d x) {ξ : κ × κ → ℂ} (hξ : ξ = rtImpl x) : 1 ≤ d ∧
      ∃ (k : snocLast) (_ : NumberField k), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) ∧
        Module.finrank ℚ k ≤ d * Module.finrank ℚ K := by
  obtain ⟨L, fL, matrixIdentityToLieHom, hL⟩ := dl
  have hTransApply : ∀ i, ξ i ∈ L := fun i => hξ ▸ hL _ _
  have hIsAlgebraicIdentity_2 : ∀ i, IsAlgebraic ℚ (ξ i) := fun i =>
    ((Algebra.IsAlgebraic.isAlgebraic (⟨_, hTransApply i⟩ : L)).algHom L.val).restrictScalars ℚ
  refine ⟨(Module.finrank_pos (R := E) (M := L)).trans_le matrixIdentityToLieHom, _, numberFieldIntermediateField K hIsAlgebraicIdentity_2, rfl, valuationIffTotalDegree A K hIsAlgebraicIdentity_2 ?_⟩
  have s : numberFieldHeight K ξ ⊆ (fun (φ : L →ₐ[E] ℂ) i => φ ⟨ξ i, hTransApply i⟩) '' Set.univ := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨⟨(σ : ℂ →+* ℂ).comp (algebraMap L ℂ), fun a => hσ _ (mulIdentity_290 a.2)⟩, trivial, rfl⟩
  refine (Set.ncard_le_ncard s).trans ((Set.ncard_image_le).trans ?_)
  rwa [Set.ncard_univ, Nat.card_eq_fintype_card, AlgHom.card]

theorem instConjActToConjAct (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (b : MvPolynomialSubringCondition_2) (transApply_3 : SubringClosedCondition) (transApply_2 : SubringClosedCondition_2) (wt : kroneckerMapTraceEnd) (h0 : submoduleField) (hb : SubringNumberFieldCondition_8) (idealMembership : NumberFieldLieCondition) (lc : SubringNumberFieldCondition_2) :
    OptimalSubvarieties.NumberFieldMvPolynomialCondition_34 ForAllDataInProof := by
  classical
  intro g
  refine PrimesPminLogPminData.mono (PrimesPminLogPminData.depGt (b.extInProof_13 g) (PrimesPminLogPminData.depGt (b.conjInProof_13 g) (PrimesPminLogPminData.depGt (transApply_2 g) (PrimesPminLogPminData.depGt (transApply_3 g)
    (PrimesPminLogPminData.depGt (hb g) (PrimesPminLogPminData.depGt (idealMembership g) (lc g))))))) ?_
  rintro M M0 ⟨⟨c₀, 𝒯, hg⟩, al, recInProof_15, cutHsPolynomialIdentity, hb, idealMembership, lc⟩ r 𝔲 D E V submoduleZMod hEMembership_4 hV -
  have A := SiegelModularVarieties.hPowIdentity_8.invMemNonunitsIff G.f.coeffX_5
  have hu : IsSymmSubCondition 𝔲 := D.symm
  have subIff := (G.f.subIff_5 _ _ _ D.θ D.𝒯 _ _ _ _ D.model (al r 𝔲 D).1).2.2
  let E₀ : snocLast := E.toIntermediateField fun q => SubfieldClass.ratCast_mem E q
  have oneLeMulOfOneLeOfOneLe_2 : NumberField E := ⟨⟩
  have : NumberField E₀ := oneLeMulOfOneLeOfOneLe_2
  have := numberFieldIntermediateField E₀ (η := fun _ : Unit => ThetaGaloisOrbits.mvPolynomialInProof_7 M) fun _ => isAlgebraicMvPolynomial M0
  obtain ⟨K, _, mulIdentity_290, hKMembership_4⟩ : ∃ (K : snocLast) (_ : NumberField K), E₀ ≤ K ∧ ThetaGaloisOrbits.mvPolynomialInProof_7 M ∈ K := ⟨_, this, le_sup_left, adjoinIffMvPolynomial E₀ _ ()⟩
  have hV' : F.ClosedImpl (detEqUniv g r) D.isHomogeneousIdentity V := closedInProof (Set.subset_univ _) hV
  obtain ⟨n, hn⟩ := isAlgebraicLeN G l b hg D
  obtain ⟨c, idealMembership⟩ := idealMembership r
  obtain ⟨algebraMapInProof, lc⟩ := lc r
  obtain ⟨C, cutHsPolynomialIdentity⟩ := cutHsPolynomialIdentity r 𝔲 D g r V ((2 * (c + 1) : ℕ) : ℝ)⁻¹ hV' (by positivity)
  obtain ⟨EqvSymCondition, hb⟩ := hb r 𝔲 D K V (closedInProof mulIdentity_290 hV)
  obtain ⟨continuousGtFderiv, valuationBound_5⟩ := ValuationAlgebraMapNatTraceDualData.metricStrictBound G.f.coeffX_5 K
  obtain ⟨N, inlInr_2, aIdentity_10⟩ := ValuationAlgebraMapNatTraceDualData.aIdentity_10 K
  obtain ⟨isUnitComap, starIdentityLie⟩ := existsLie (g := g) l 𝔲
  obtain ⟨B, B2Impl, hB⟩ : ∃ B : ℝ, 2 ≤ B ∧ 2 * |EqvSymCondition| * (n ^ 3 * (1 + 4 * |C|) + n) ≤ B :=
    ⟨2 + 2 * |EqvSymCondition| * (n ^ 3 * (1 + 4 * |C|) + n), le_add_of_nonneg_right (by positivity), by linarith⟩
  have A2 : ∀ i : ℕ, 2 ≤ B * 2 ^ i ∧ 2 ≤ (B * 2 ^ i) ^ 2 := fun i => by
    have : B ≤ B * 2 ^ i := le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two)
    exact ⟨by linarith, by nlinarith⟩
  obtain ⟨valuationSubringTotalDegree, hIdealMembershipIdentity⟩ := idealMembership _ (A2 0).2
  obtain ⟨H, hLogInProof_24, hH⟩ : ∃ H : ℝ, 0 ≤ H ∧ H = 2 * |EqvSymCondition| * (|continuousGtFderiv| + Real.log N + (n ^ 3 + n) * ((2 * B) ^ 2) ^ c + 1) :=
    ⟨_, by have := Real.log_natCast_nonneg N; positivity, rfl⟩
  refine ⟨⌈((n + H + 2) * Module.finrank ℚ K ^ (2 * c + 2)) ^ algebraMapInProof⌉₊ + (valuationSubringTotalDegree + isUnitComap), (2 * c + 2) * algebraMapInProof, fun d p hp dl matrixCons => ?_⟩
  refine or_iff_not_imp_right.2 fun hGt_20 => ?_
  have pm : p ∈ detEqUniv g r := by obtain ⟨_, -, rfl⟩ := hV; exact hp.1
  obtain ⟨T, subgroupInProof, nm, hn⟩ := hn p pm
  have hT := subgroupInProof.1
  have idealMvPolynomial_4 : IdealIndRenameBindData (D.θ p) (D.θ T) := (D.sep p pm T hT).2 (xMembership _ subgroupInProof)
  obtain ⟨-, gam_2⟩ := (subIff (RingEquiv.refl ℂ) rfl).2 p T ⟨pm, hT, idealMvPolynomial_4⟩
  obtain ⟨IsCMConditionUniformBoundsCondition, ballInProof⟩ := (gam_2 E fun _ _ => rfl).2 V hV
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = rtImpl (D.θ T) := ⟨_, rfl⟩
  obtain ⟨d1, k, _, hk, derivationMvPolynomial⟩ := finrankPos A E K mulIdentity_290 dl (hξ.trans (mulDivMulLeftEq idealMvPolynomial_4))
  have mk : ∀ i, ξ i ∈ k := fun i => hk ▸ adjoinIffMvPolynomial K ξ i
  subst hξ
  have subalgebraInProof_15 : K ≤ k := hk ▸ le_sup_left
  obtain ⟨isAlgebraicInProof_151, natAddEqOne⟩ := hn k (subalgebraInProof_15 hKMembership_4) mk
  let ξ := rtImpl (D.θ T)
  let η := rtImpl (OptimalSubvarieties.co M T)
  obtain ⟨k₁, _, hSnocLastNumberField_2, hHMembership, hSnocLastNumberField⟩ : ∃ (k₁ : snocLast) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, η i ∈ k₁) ∧
      Module.finrank ℚ k₁ ≤ n * Module.finrank ℚ k := ⟨_, numberFieldIntermediateField k isAlgebraicInProof_151, le_sup_left, adjoinIffMvPolynomial k η, valuationIffTotalDegree A k isAlgebraicInProof_151 natAddEqOne⟩
  obtain ⟨y, pts⟩ : ∃ y, MvPolynomialAevalCondition M T k₁ y := ⟨fun i => ⟨η i, hHMembership i⟩, hT, hSnocLastNumberField_2 (subalgebraInProof_15 hKMembership_4), fun _ => rfl⟩
  have hPowIdentity_145 : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → σ (ex (1 / (2 * M ^ 2))) = ex (1 / (2 * M ^ 2)) := fun σ h => h _ (mulIdentity_290 hEMembership_4)
  have hRec : ∀ (σ : ℂ ≃+* ℂ) T', (∀ a ∈ K, σ a = a) → F.ClosedConditionDimCondition_2 (detEqUniv g r) (OptimalSubvarieties.co M) σ T T' → ¬ SubValuationSubringCondition 𝔲 valuationSubringTotalDegree T' := by
    rintro σ T' hσ cjImpl ⟨𝔫, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩
    obtain ⟨s1, s2, s3Impl⟩ := finrankLtMinpolyIdentity l hu n1 n2Impl
    refine hGt_20 ⟨σ, T', _, fun a ha => hσ a (mulIdentity_290 ha), ⟨pm, cjImpl.2.1, simpAllOneNeZero (fun z => D.evalIffFilter pm (funext fun i => by
      simpa using congrFun z i)) ?_⟩, s1, le_sup_left, s2, s3Impl toNNRealSubmodule, prodLeDegree (starIdentityLie 𝔫 valuationSubringTotalDegree n1.2.1 powBoundInProof_3) (Nat.le_add_left _ _)⟩
    rw [subNeIffGt (neIffDegree D cjImpl), mulDivMulLeftEq idealMvPolynomial_4]; ext i; simp [rtImpl]
  obtain ⟨integerInProof_28, hInl⟩ := ncardLeFinrank K k mk
  let δ := Module.finrank ℚ k
  have naturalInProof_38 : 1 ≤ δ := Module.finrank_pos
  let 𝒮 := (integerInProof_28.diff (t := {ξ})).toFinset
  have cS : 𝒮.card ≤ δ := by
    rw [← Set.ncard_eq_toFinset_card _ (integerInProof_28.diff (t := {ξ}))]; exact (Set.ncard_le_ncard Set.diff_subset integerInProof_28).trans hInl
  let I := Nat.log 2 δ + 1
  have SubDegCondition : (δ : ℝ) ≤ 2 ^ I := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two δ).le
  have countInProof : (2 : ℝ) ^ I ≤ 2 * δ := by
    rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  obtain ⟨j, hj, sj⟩ := oneLeLam_3 𝒮 (fun i finiteIndexInProof => ∃ T', (∃ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) ∧ F.ClosedConditionDimCondition_2 (detEqUniv g r) (OptimalSubvarieties.co M) σ T T') ∧
      rtImpl (D.θ T') = finiteIndexInProof ∧ LieTCondition 𝔲 (((B * 2 ^ i) ^ 2) ^ c) T T') |C| B I (by linarith) (abs_nonneg C) (fun i S _ hS => logLeFinrank D hT (A2 i).1 cutHsPolynomialIdentity S fun a ha => by
    obtain ⟨T', ⟨σ, hσ, cjImpl⟩, e, nb⟩ := hS a ha
    obtain ⟨e', gam_2⟩ := (subIff σ (hPowIdentity_145 σ hσ)).2 T _ (neIffDegree D cjImpl)
    obtain ⟨v, j⟩ := (gam_2 E fun a ha => hσ a (mulIdentity_290 ha)).2 V hV
    exact ⟨T', v.1 (IsCMConditionUniformBoundsCondition.1 hp), e', fun x => matrixCons (ballInProof (j x)), e, nb⟩)
    ((Nat.cast_le.2 cS).trans (SubDegCondition.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  have h0Impl := valueNonneg_2 y
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ((2 * B) ^ 2) ^ c * (δ : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have ContainsSpecialLinearPtsCondition : 0 ≤ Y := by rw [hY]; positivity
  have hPowIdentity_8 : ∀ i ≤ I, ((B * 2 ^ i) ^ 2) ^ c ≤ Y := fun i hi => by
    rw [hY, pow_mul (δ : ℝ), ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by linarith [(A2 i).1]) ?_ 2) c
    nlinarith [pow_le_pow_right₀ (one_le_two (α := ℝ)) hi]
  have e1 := valuationBound_5 _ ξ k 𝒮 (fun t => Real.log N + n ^ 3 * (ht y * (1 / (B * 2 ^ j t) ^ 2) + Y)) hk (Set.Finite.coe_toFinset _)
    fun finiteIndexInProof h' k' _ kkImpl transApply => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := (Set.Finite.mem_toFinset _).1 h'
      obtain ⟨j1Impl, j2Impl⟩ := hj fun a => σ₀ (ξ a)
      refine submoduleGtLog A wt K k k' hk inlInr_2 aIdentity_10 isAlgebraicInProof_151 natAddEqOne s0 kkImpl transApply (by positivity) fun σ s1 s2 k₃ _ expLeNorm prodEqMul maxLeMaxRightMap => ?_
      generalize j _ = i at j1Impl j2Impl ⊢
      obtain ⟨T', -, -, cjImpl⟩ := b.conjInProof g r M M0 hg.overSpec _ (hPowIdentity_145 _ s1) T hT
      have e' : rtImpl (D.θ T') = fun a => σ₀ (ξ a) := (subNeIffGt (neIffDegree D cjImpl)).trans (funext s2)
      have e'' : rtImpl (OptimalSubvarieties.co M T') = fun a => σ (η a) := subNeIffGt cjImpl
      have p1 : MvPolynomialAevalCondition M T k₃ fun a => ⟨η a, prodEqMul a⟩ := ⟨hT, expLeNorm (subalgebraInProof_15 hKMembership_4), fun _ => rfl⟩
      have p2 : MvPolynomialAevalCondition M T' k₃ fun a => ⟨_, maxLeMaxRightMap a⟩ := ⟨cjImpl.2.1, expLeNorm (subalgebraInProof_15 hKMembership_4), fun a => (congrFun e'' a).symm⟩
      have le : ht (k := k₃) (fun a => ⟨η a, prodEqMul a⟩) / (B * 2 ^ i) ^ 2 + ((B * 2 ^ i) ^ 2) ^ c ≤
          ht y * (1 / (B * 2 ^ i) ^ 2) + Y := by
        rw [mul_one_div, (logIdentity_2 h0 fun i => (pts.2.2 i).symm : ht (k := k₃) (fun a => ⟨η a, prodEqMul a⟩) = ht y)]; exact add_le_add le_rfl (hPowIdentity_8 i j1Impl)
      rw [← e'']
      rcases j2Impl with rfl | instValuationSubringMax
      · exact ((hIdealMembershipIdentity 𝔲 T T' k₃ _ _ hu p1 p2).2.resolve_right (hRec _ _ s1 cjImpl)).mono (fun O x => ⟨x, trivial,
          .inl fun o => ne (e'.symm.trans (mulDivMulLeftEq ((D.sep T hT T' cjImpl.2.1).2 o)))⟩) le
      · obtain ⟨_, relIndexNeZero⟩ := idealMembership _ (A2 i).2
        exact ((relIndexNeZero 𝔲 T T' k₃ _ _ hu p1 p2).1.resolve_right fun x => instValuationSubringMax ⟨T', ⟨_, s1, cjImpl⟩, e', x⟩).mono
          (fun O x => ⟨x, trivial⟩) le
  have constantZeroImpl : 0 < B := by linarith
  have e2 : submoduleInProof_3 k (DimFinrankCondition M 𝔲 T) (n * (ht y / B + Y)) := ((wt k).2.2.2 k₁ _ _ n hSnocLastNumberField_2).2 hSnocLastNumberField
    (((hIdealMembershipIdentity 𝔲 T T k₁ y y hu pts pts).2.resolve_right (hRec (RingEquiv.refl ℂ) T (fun _ _ => rfl) ⟨hT, hT, 1, one_ne_zero,
      (one_smul _ _).symm⟩)).mono (fun O x => ⟨⟨RingEquiv.refl ℂ, fun a _ _ => by simp, rfl⟩, trivial, .inr x⟩)
      (add_le_add (div_le_div_of_nonneg_left h0Impl constantZeroImpl (by rw [pow_zero, mul_one]; nlinarith)) (hPowIdentity_8 0 (Nat.zero_le _))))
  have e3Impl := hb T (IsCMConditionUniformBoundsCondition.1 hp) k k₁ y _ subalgebraInProof_15 (subalgebraInProof_15 hKMembership_4) mk pts nm (fun Φ a1 a2 a3 a4Impl => by
    by_contra! x
    have := recInProof_15 r 𝔲 D V Φ hV' a1 a3 a4Impl (by rwa [a2])
    exact matrixCons (ballInProof (by rwa [a2] at this))) e2
  have mulMemToSubmodule : 0 ≤ logDiscr_2 k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero k))) (Nat.cast_nonneg _)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at e1
  rw [hY] at e1 e3Impl
  have e5 := ackBound h0Impl mulMemToSubmodule (Nat.cast_nonneg n) constantZeroImpl (Nat.one_le_cast.2 naturalInProof_38) (Real.log_natCast_nonneg N) (by positivity)
    (Nat.cast_le.2 cS) sj hB e1 e3Impl
  rw [← hH] at e5
  obtain ⟨N', s1, s2⟩ := lc T k₁ y pts
  refine mulVecIdentity l D pm subgroupInProof (prodLeDegree (starIdentityLie _ _ (lieBound l subInProof_68 hT).1.2.1 s1) ?_)
  · have x : (N' : ℝ) ≤ ((n + H + 2) * Module.finrank ℚ K ^ (2 * c + 2)) ^ algebraMapInProof * d ^ ((2 * c + 2) * algebraMapInProof) := by
      rw [pow_mul (d : ℝ), ← mul_pow, mul_assoc, ← mul_pow]
      have z1Impl : (Module.finrank ℚ k₁ : ℝ) ≤ n * δ := by exact_mod_cast hSnocLastNumberField
      have z2Impl : (δ : ℝ) ≤ Module.finrank ℚ K * d := by exact_mod_cast mul_comm d _ ▸ derivationMvPolynomial
      exact s2.trans (pow_le_pow_left₀ (by positivity) ((le_trans (by linarith) e5).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) z2Impl _) (by positivity))) _)
    have x' : N' ≤ ⌈((n + H + 2) * Module.finrank ℚ K ^ (2 * c + 2)) ^ algebraMapInProof⌉₊ * d ^ ((2 * c + 2) * algebraMapInProof) := by
      exact_mod_cast x.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    rw [add_mul]
    exact add_le_add x' ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (pow_pos d1 _)))
end OptimalSubvarieties.ThetaGaloisOrbits
