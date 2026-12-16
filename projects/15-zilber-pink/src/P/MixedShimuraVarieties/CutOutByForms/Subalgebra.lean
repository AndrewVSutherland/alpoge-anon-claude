import P.MixedShimuraVarieties.JacobiForms.HULieSubalgebra

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArithmeticActionDenCondition
open Matrix Complex PureShimura PureShimura.L MixedShimura MixedShimura.S MixedShimura.ProjectiveVarietiesImpl
open SiegelModularVarieties (Pt matrixSymplecticGroup Lie submoduleAddSubmonoid ofRealIdentity pNeEval CoreCondition IdealIndRenameBindData derivationInProof spanBound)
open OptimalSubvarieties (detEqUniv co subgroupInProof_5 baseVarInProof boundedDegreeMembership OffMonoBaseVarTData)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r g' m M : ℕ} {D : Datum n} {μ₀ μ μ' : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} {Γ : Subgroup (memPts n)}

theorem evenMulSuccSelfLinearCombination (f : SiegelModularVarieties.CoefficientNormConjData) {γ : submoduleAddSubmonoid g} {σ : Pt g} (h : CoreCondition 4 γ.1 1) (m : σ ∈ pNeEval g) (k : SiegelModularVarieties.arithmeticActionImpl γ.1 σ = σ) : γ = 1 := by
  have z : ∀ A ∈ (⊥ : Lie g), A = 0 := fun A => (LieSubalgebra.mem_bot _).1
  have b : SiegelModularVarieties.submoduleInProof_2 (⊥ : Lie g) ≤ ⊥ := Submodule.span_le.2 (by rintro _ ⟨A, p, rfl⟩; simp [z A p])
  have w : SiegelModularVarieties.submoduleSubmodule ⊥ σ = {σ} := Set.eq_singleton_iff_unique_mem.2
    ⟨⟨m, by simp⟩, fun x p => (f.coefficientNormInProof_4 g).2.1 p.1 m (sub_eq_zero.1 (b p.2))⟩
  have c := fun A => (f.conjInProof_47 g ⊥ σ γ ⟨⟨m, fun A p => by simp [z A p, SiegelModularVarieties.SubringIsHomogeneousOneData], fun A p => by simp [z A p, SiegelModularVarieties.toR]⟩, fun _ _ => bot_le⟩
    (by rw [w, Set.image_singleton, k])).2 (.inl h) A fun A p => by simp [z A p]
  obtain ⟨t, ht⟩ := mem_range_scalar_iff_commute_single'.2 fun i j => (c (single i j 1)).symm
  have s : derivationInProof γ.1 * J _ ℚ * (derivationInProof γ.1)ᵀ = J _ ℚ := ((f.coeffX g).2.1 γ).1
  rw [c (J _ ℚ), show (derivationInProof γ.1)ᵀ = derivationInProof γ.1 by rw [← ht]; exact diagonal_transpose _] at s
  have s2 : derivationInProof (γ * γ).1 = derivationInProof (1 : submoduleAddSubmonoid g).1 := by
    have := congrArg (J _ ℚ * ·) s
    simp only [← mul_assoc, J_squared] at this
    rw [logBoundIdentity, oneIdentity_18]; simpa using this
  have s3Impl : γ.1 ^ 2 = 1 := (sq _).trans (Matrix.map_injective Int.cast_injective s2)
  exact Subtype.ext (mulVec_injective (funext fun v =>
    (f.conjInProof_56 _ γ.1 v 2 h two_pos (by rw [s3Impl, one_mulVec])).trans (one_mulVec v).symm))
theorem coeffEqZero (a : SubmoduleFrameSubalgebraEmbGraphData) : OptimalSubvarieties.JacobiForms.LstSubgroupCondition := ⟨a.G.f.coeffX, a.G.f.submoduleMatrix_17, a.l.extInProof_7, a.l.extInProof_10, a.l.extInProof_8, a.l.extInProof_9⟩
theorem evalBoundInProof_3 (a : SubmoduleFrameSubalgebraEmbGraphData) {β : submoduleAddSubmonoid (g + r)} {T} (p : baseVarInProof β) (h : CoreCondition 4 (OptimalSubvarieties.coeffMembership β.1) 1) (m : T ∈ detEqUniv g r) (k : SiegelModularVarieties.arithmeticActionImpl β.1 T = T) :
    β = 1 := by
  have H := coeffEqZero a
  obtain ⟨γ, b, c, d⟩ := H.mulEqSubring p
  obtain rfl : γ = 1 := evenMulSuccSelfLinearCombination (σ := OptimalSubvarieties.rankLeMinpoly T) a.G.f (H.coeffMembershipEqToBlocks d ▸ h) m.2 ((H.actIdentity_3 d m).symm.trans (congrArg _ k))
  obtain ⟨σ, hσ, v, s, hs, rfl⟩ := H.rep m
  have hs' := hs.add (OptimalSubvarieties.JacobiForms.matrixIsSymm_3 (H.isSymmInProof_5 (derivationInProof (1 : submoduleAddSubmonoid g).1) (OptimalSubvarieties.JacobiForms.matrixInProof_81 b) d.subIsSymm v))
  rw [H.mulMembershipEqToR hσ v hs d, OptimalSubvarieties.arithmeticActionEqEval] at k
  have k1Impl := congrArg OptimalSubvarieties.morGt k
  have k2Impl := congrArg OptimalSubvarieties.ssImpl k
  rw [H.morGtEqV hσ _ hs', H.morGtEqV hσ _ hs, oneIdentity_18, show SiegelModularVarieties.toR 1 = 1 from mvPolynomialEqOne, Matrix.one_mul, add_eq_left] at k1Impl
  rw [H.sIdentity_12 hσ _ hs', H.sIdentity_12 hσ _ hs, add_eq_left, OptimalSubvarieties.JacobiForms.mvPolynomialPolynomial_2, k1Impl, (valueEqZero_104 _).1, smul_zero, add_zero] at k2Impl
  refine Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) (d.eq.trans ?_))
  rw [show OptimalSubvarieties.JacobiForms.matrixInProof_81 b = 0 from Matrix.ext fun i j => by simpa [OptimalSubvarieties.matrixInProof_4] using congrFun (congrFun k1Impl i) j,
    show c = 0 from Matrix.ext fun i j => by simpa [OptimalSubvarieties.matrixInProof_4, OptimalSubvarieties.matrixInProof_12] using congrFun (congrFun k2Impl i) j, oneIdentity_18]
  exact ((a.l.extInProof_10 g r).1 ℚ).2.1.trans oneIdentity_18.symm
theorem subgroupBound_5 (fromBlocksIdentity : OptimalSubvarieties.matrixInProof_45.CharZeroGeneralTypeCondition) {N : ℕ} (h : 0 < M) (d : N ∣ M) : subgroupInProof_5 g r M ≤ subgroupInProof_5 g r N :=
  let ⟨_, k⟩ := (fromBlocksIdentity g r 0 N).2 M h d
  Subgroup.closure_mono fun _ p => ⟨p.1, fun T t => (p.2 T t).imp fun s o => ⟨o.1, funext fun i =>
    (k _ i).trans ((congrFun o.2 _).trans (congrArg (s * ·) (k _ i).symm))⟩⟩
theorem mulIff_45 {κ κ₁ κ₂ : Type} {x x' : κ₁ → ℂ} {y y' : κ₂ → ℂ} {p : κ → κ₁} {q : κ → κ₂} (s : ∀ i j, ∃ k, p k = i ∧ q k = j)
    {i j} (h : x' i ≠ 0) (h' : y' j ≠ 0) :
    IdealIndRenameBindData (fun k => x (p k) * y (q k)) (fun k => x' (p k) * y' (q k)) ↔ IdealIndRenameBindData x x' ∧ IdealIndRenameBindData y y' := by
  constructor
  · rintro ⟨t, t0, e⟩
    have k : ∀ i j, x' i * y' j = t * (x i * y j) := fun i j => by obtain ⟨k, rfl, rfl⟩ := s i j; exact congrFun e k
    have o := right_ne_zero_of_mul ((k i j).symm.trans_ne (mul_ne_zero h h'))
    refine ⟨⟨_, div_ne_zero (mul_ne_zero t0 (right_ne_zero_of_mul o)) h', funext fun i => ?_⟩,
      _, div_ne_zero (mul_ne_zero t0 (left_ne_zero_of_mul o)) h, funext fun j => ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h', k]; ring
    · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h, mul_comm, k]; ring
  · rintro ⟨⟨t, a, rfl⟩, u, b, rfl⟩
    exact ⟨t * u, mul_ne_zero a b, funext fun k => mul_mul_mul_comm ..⟩
theorem isPullbackSpec (a : SubmoduleFrameSubalgebraEmbGraphData) {𝒯 finiteSet} (b : OffMonoBaseVarTData g r M 𝒯) (l : SiegelModularVarieties.MatrixZModCondition g' M finiteSet) {s s'} {σ σ' : Pt g'} (p : s ∈ detEqUniv g r) (p' : s' ∈ detEqUniv g r)
    (q : σ ∈ pNeEval g') (q' : σ' ∈ pNeEval g') : IdealIndRenameBindData (co M (boundedDegreeMembership (g := g') (r := 0) s σ)) (co M (boundedDegreeMembership (g := g') (r := 0) s' σ')) ↔
      IdealIndRenameBindData (co M s) (co M s') ∧ IdealIndRenameBindData (spanBound M σ) (spanBound M σ') := by
  obtain ⟨b1Impl, b2Impl⟩ := a.b.hB1 g' 0
  obtain ⟨π₁, π₂, u, v⟩ := b2Impl g r M
  have k : ∀ s ∈ detEqUniv g r, ∀ σ ∈ pNeEval g', co M (boundedDegreeMembership (g := g') (r := 0) s σ) = fun k => co M s (π₁ k) * spanBound M σ (π₂ k).2 :=
    fun s p σ q => funext fun k => by
      rw [u s p σ (mulIdentity_453.2 q)]
      generalize π₂ k = z
      obtain ⟨_ | o, i⟩ := z
      · exact congrArg _ ((b1Impl σ (mulIdentity_453.2 q)).2.2.2 M (none, i)).2
      · exact o.1.1.elim0
  obtain ⟨i, hi⟩ := (b.off s' p').2 none
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ((a.G.f.submoduleMatrix_17 g' M _ l).2.2.2.1 σ' q')
  rw [k s p σ q, k s' p' σ' q']
  exact mulIff_45 (fun i j => (v i (none, j) (.inr rfl)).imp fun k h => ⟨h.1, congrArg Prod.snd h.2⟩) hi hj
theorem eqvIffCast_2 : Eqv D.numberFieldEqOne Γ μ μ' ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ :=
  exists_congr fun γ => and_congr_right fun _ => ⟨fun ⟨s, o, h⟩ => by
    rwa [show s = 0 from xEqZero_5 (fEqFinrank.iffSubmodule_2.1 o), valueEqZero, add_zero, mul_one] at h,
    fun h => ⟨0, zero_mem _, by rwa [valueEqZero, add_zero, mul_one]⟩⟩

variable (e : RankMatrixCondition D μ₀ r B 𝔲)
def subalgebraInProof_8 (M : ℕ) (Λ : Subgroup (memPts B.D.n)) : Subgroup (memPts n) where
  carrier := {γ | ∃ β ∈ subgroupInProof_5 g r M, ∃ δ ∈ Λ, ValuationSubmonoidCondition e (derivationInProof β.1) (algebraMapIffMul δ) (algebraMapIffMul γ)}
  mul_mem' := fun ⟨β, p, δ, q, h⟩ ⟨β', p', δ', q', h'⟩ => ⟨_, mul_mem p p', _, mul_mem q q', by
    rw [logBoundIdentity, show algebraMapIffMul _ = _ from idealIdentityIdentity_2 _ _, show algebraMapIffMul _ = _ from idealIdentityIdentity_2 _ _]; exact h.mul h'⟩
  one_mem' := ⟨_, one_mem _, _, one_mem _, by rw [oneIdentity_18, show algebraMapIffMul _ = _ from idealIdentityEqOne, show algebraMapIffMul _ = _ from idealIdentityEqOne]; exact pMembership e⟩
  inv_mem' := fun ⟨β, p, δ, q, h⟩ => ⟨_, inv_mem p, _, inv_mem q, h.fderivIdentity (logBoundEqOne β).2 (invEqRightInvMemPtsEq δ).2 (invEqRightInvMemPtsEq _).1⟩
variable (a : SubmoduleFrameSubalgebraEmbGraphData)
include a
theorem comapDistinct (lv : F.CanonicalHeightsImpl) {𝒯 Λ s t} (b : OffMonoBaseVarTData g r M 𝒯) (p : e.SubgroupSubMembershipCondition M Γ) (i : Index D μ₀ Γ s) (j : PureShimuraBounds.Index B.D.L B.D.y₀ Λ t) :
    Index D μ₀ (subalgebraInProof_8 e M Λ) (s * t) := by
  classical
  have : ∀ t : memPts B.D.n, ∃ u : memPts n, ∀ γ, ∀ β ∈ subgroupInProof_5 g r M, ∀ δ, t⁻¹ * δ ∈ Λ → ValuationSubmonoidCondition e (derivationInProof β.1) (algebraMapIffMul δ) (algebraMapIffMul γ) → u⁻¹ * γ ∈ subalgebraInProof_8 e M Λ :=
    fun t => by
      by_contra! h
      obtain ⟨u, β, p, δ, d, R, -⟩ := h 1
      obtain ⟨γ, β', p', δ', d', R', k⟩ := h u
      refine k ⟨_, mul_mem (inv_mem p) p', δ⁻¹ * δ', by simpa [mul_assoc] using mul_mem (inv_mem d) d', ?_⟩
      rw [logBoundIdentity, show algebraMapIffMul _ = _ from idealIdentityIdentity_2 _ _, show algebraMapIffMul _ = _ from idealIdentityIdentity_2 _ _]
      exact (R.fderivIdentity (logBoundEqOne _).2 (invEqRightInvMemPtsEq _).2 (invEqRightInvMemPtsEq _).1).mul R'
  choose u hu using this
  obtain ⟨-, T, c, h⟩ := i
  obtain ⟨j, T', c', h'⟩ := j
  refine ⟨fun γ ⟨β, s, δ, t, R⟩ => R.subgroupEquiv_2 a ((b.mem _).1 s).1 (j _ t) ((b.mem _).1 (inv_mem s)).1 (j _ (inv_mem t)),
    Finset.image₂ (fun s t => s * u t) T T', (Finset.card_image₂_le ..).trans (Nat.mul_le_mul c c'), fun γ o => ?_⟩
  obtain ⟨x, x1, x2Impl⟩ := h γ o
  obtain ⟨β, s, δ, d, R⟩ := p.2.1 _ x2Impl
  obtain ⟨y, y1Impl, y2⟩ := h' δ (((lv _ M).1 δ).1 d).1
  exact ⟨_, Finset.mem_image₂_of_mem x1 y1Impl, by rw [_root_.mul_inv_rev, mul_assoc]; exact hu y _ β s δ y2 R⟩
include e in
theorem coreConditionCoeffMembership_2 {𝒯 β} (b : OffMonoBaseVarTData g r M 𝒯) (d : 2 ∣ M) (s : β ∈ subgroupInProof_5 g r M) : CoreCondition 4 (OptimalSubvarieties.coeffMembership β.1) 1 := fun i j =>
  (b.idealIdentity_2 β s).1.elim (fun h => (Int.natCast_dvd_natCast.2 (Nat.mul_dvd_mul_left 2 d)).trans (h i j)) fun h => by
    obtain ⟨F, hF, -⟩ := projectiveVarieties e a
    obtain rfl := h.1
    simpa using congrFun (congrFun hF i) i
theorem aevalEquivEqMinpoly {c : SymplecticEmbeddingZilberPink.UniformlyEncardCondition B.D.L B.D.y₀ g' m} {τ 𝒯} (natDegreeEqQ : PureShimuraBounds.B.KInProof c τ) (pt : SymplecticEmbeddingZilberPink.FamIsAlgClosedCondition) (b : OffMonoBaseVarTData (g + g') (r + 0) M 𝒯) (h₀ : μ₀ ∈ pts D)
    (i : ∀ γ ∈ Γ, ∀ μ ∈ hermitianDomain D μ₀, γ.1.map Int.cast *ᵥ μ ∈ hermitianDomain D μ₀) (sep : ∀ μ ∈ hermitianDomain D μ₀, ∀ μ' ∈ hermitianDomain D μ₀,
      IdealIndRenameBindData (co M (mvPolynomialPolynomial_3 e τ μ)) (co M (mvPolynomialPolynomial_3 e τ μ')) ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ) :
    submoduleInProof_31 D μ₀ Γ (detEqUniv (g + g') (r + 0)) (co M) (OptimalSubvarieties.matrixInProof_45.FinModelModelPData M) (mvPolynomialPolynomial_3 e τ) := by
  have toSubmoduleInProof_2 : Set.MapsTo (mvPolynomialPolynomial_3 e τ) (hermitianDomain D μ₀) (detEqUniv _ _) := fun μ h => (addEqComapIdentity e a natDegreeEqQ h).1
  have s1 : ∀ W ⊆ hermitianDomain D μ₀, inrBound (detEqUniv _ _) (co M) (mvPolynomialPolynomial_3 e τ) W = SiegelModularVarieties.fixedFieldMemIcc (subgroupInProof_5 _ _ M) (mvPolynomialPolynomial_3 e τ '' W) := fun W w => Set.ext fun T =>
    ⟨fun ⟨p, μ, q, k⟩ => let ⟨β, o, k⟩ := b.sep _ (toSubmoduleInProof_2 (w q)) _ p k; ⟨β, o, _, ⟨μ, q, rfl⟩, k⟩, by
      rintro ⟨β, o, _, ⟨μ, q, rfl⟩, rfl⟩
      obtain ⟨oneMemPow, powBoundInProof⟩ := (b.mem β).1 o
      exact ⟨(coeffEqZero a).aevalMemO oneMemPow (toSubmoduleInProof_2 (w q)), μ, q, powBoundInProof _ (toSubmoduleInProof_2 (w q))⟩⟩
  have s2 : ∀ W ⊆ hermitianDomain D μ₀, inrBound (detEqUniv _ _) (co M) (mvPolynomialPolynomial_3 e τ) (OptimalSubvarieties.isGaloisLeFinrank (Eqv D.numberFieldEqOne Γ) W) = SiegelModularVarieties.fixedFieldMemIcc (subgroupInProof_5 _ _ M) (mvPolynomialPolynomial_3 e τ '' W) := fun W w =>
    (Set.ext fun T => and_congr_right fun _ => ⟨fun ⟨μ', ⟨μ, q, k⟩, t, t0, t1⟩ => by
      obtain ⟨γ, o, rfl⟩ := eqvIffCast_2.1 k
      obtain ⟨s, s0, s1⟩ := (sep μ (w q) _ (i γ o μ (w q))).2 ⟨γ, o, rfl⟩
      exact ⟨μ, q, t * s, mul_ne_zero t0 s0, by rw [t1, s1, smul_smul]⟩,
      fun ⟨μ, q, t⟩ => ⟨μ, ⟨μ, q, eqvIffCast_2.2 ⟨1, one_mem _, by simp⟩⟩, t⟩⟩).trans (s1 W w)
  refine ⟨toSubmoduleInProof_2, sep, ?_, ?_⟩
  · rintro _ ⟨U, u, -, ⟨μ, q⟩, rfl⟩
    obtain ⟨k, k'⟩ := evalDistinct e (U := U) u a natDegreeEqQ pt q
    exact ⟨_, _, k, botBound_2 _, (s2 _ fun _ h => h.1).trans (congrArg _ k'.symm)⟩
  · rintro _ z ⟨𝔩, T, p, u, rfl⟩
    obtain ⟨t1, t2⟩ := top e a natDegreeEqQ pt (mem_connectedComponentIn h₀)
    rw [s1 _ le_rfl, ← t2] at z
    obtain ⟨lieInProof_138, T', x, -, y, w⟩ := OptimalSubvarieties.JacobiForms.U.filterInProof_5.finrankBound_4 ⟨coeffEqZero a, a.G.f.coefficientNormInProof_4, a.G.f.conjInProof_18, a.G.f.coeffX_8, a.G.f.coeffX_6, a.l.extInProof_3, a.l.extInProof_20, a.l.extInProof_23,
      a.l.conjInProof_9, a.l.extInProof_28, a.b.hB1⟩ b p u t1 (botBound_2 _) z
    obtain ⟨U, u, ne, k⟩ := pNeNatDegree_2 e a natDegreeEqQ pt x (y.trans t2.le)
    exact ⟨_, ⟨U, u, bot_le, ne, rfl⟩, w.trans ((congrArg _ k).trans (s2 _ fun _ h => h.1).symm)⟩
end MixedShimuraBounds.ArithmeticActionDenCondition
