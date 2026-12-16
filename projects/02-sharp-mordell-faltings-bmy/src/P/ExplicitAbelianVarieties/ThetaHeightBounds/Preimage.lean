import P.ExplicitAbelianVarieties.Polarizations.GrpProperLift
import P.ExplicitAbelianVarieties.ThetaHeightBounds.ActionF
import P.ExplicitAbelianVarieties.ThetaHeightBounds.Restrict

section

open ExplicitBounds ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Module

variable {K M : intermediateFieldAlgebraicClosure_2} [NumberField K] [NumberField M] {e : algebraicClosureInProof →+* ℂ} {ε : ℚ →
    algebraicClosureInProof} {g : ℕ}

theorem valueEqZero_282 {A : IrredInlCondition K} {X : AddMonoidEndSubmoduleAltData M e ε (Fin g)}
    {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A} {n : Type}
    [Fintype n] [DecidableEq n] (h : IsAlgClosedValuationPrimesCondition.KerSubmoduleIsOfFinAddOrderData A X π) (q : n ≃ IsAlgClosedValuationPrimesCondition.ExplicitBoundsAbelianVarietyCarrier
      (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → ExplicitBoundsCarrier n →ₗ[ℚ] _) (l : ℕ) (ψ : ExplicitBoundsCarrier (Fin g) →ₗ[ℚ] _),
      IsAlgClosedValuationPrimesCondition.MatrixIsoLowQuotientAddGroupData X π W φ l ∧
      (∀ γ, IsAlgClosedValuationPrimesCondition.ExplicitBoundsAbelianVariety A ε γ → IsAlgClosedValuationPrimesCondition.SubmoduleCondition_41 ε π φ γ) ∧
        (∀ i a, φ i (ψ a) = a ∨ φ i (ψ a) = 0) ∧ ∀ a, ψ a ∈ submoduleInProof_55 _ → π a = 0 := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, sl⟩ := IsAlgClosedValuationPrimesCondition.existsSubmoduleFinSumFinEquiv h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, IsSymmPosDefCondition W ∧ MatrixCondition_23 W (blockDiagonal' fun _ : Fin 8 =>
    X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := existsAddMonoidHomMk_2 z.sp
    obtain ⟨-, s, w₂⟩ :=
      matrixDistinct_4 (blockDiagonalInProof_3 fun _ : Fin 8 =>
      X.minpolyIdentity.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (explicitBounds_6 a) :)⟩
  have rr : ∀ a, toFunMapAdd_3 q.symm (toFunMapAdd_3 q a) = a := aIdentity_29 q.symm
  let φ (i : Fin 8) := (linearMapFunLeft i ∘ₗ T.toLinearMap) ∘ₗ toFunMapAdd_3 q.symm
  have pi : ∀ i a, φ i (toFunMapAdd_3 q (T.symm a)) = linearMapFunLeft i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ submoduleInProof_55 _ := fun a o => by
    simpa only [aIdentity_29] using submoduleMembership_34 q
      (z.low (toFunMapAdd_3 q.symm a) o)
  have up : ∀ a ∈ submoduleInProof_55 _, ∀ i, π (l • φ i a) = 0 :=
    fun a k i => z.up _ (submoduleMembership_34 q.symm k) i
  have l1 : MatrixCondition_23 (W.submatrix q q) W (toFunMapAdd_3 q.symm) := by
    simpa using IsAlgClosedValuationPrimesCondition.submatrixInProof_3 q.symm (W.submatrix q q)
  have iso : MatrixLinMatrixConditionConstrData (W.submatrix q q) X.Ω φ l :=
    ⟨fun i => linearMapCompApply_2 l1 (linearMapCompApply_2 lin (blockDiagonalInProof_4 i)),
    fun a b => ((sumIdentity_74 _ _).symm.trans (z.sp _ _)).trans
      (compEquivDotProductCompEquivEq q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  refine ⟨W.submatrix q q, φ, l, toFunMapAdd_3 q ∘ₗ T.symm.toLinearMap ∘ₗ toFunSingle
    (m := fun _ : Fin 8 => Fin g) i₀,
    ⟨h, submatrixInProof_4 q w, iso, fun x => ⟨_, fun i => pi i (explicitBounds_34 x)⟩, low, up⟩,
      fun γ f => ⟨f, ?_⟩,
    fun i a => ?_, fun a o => sl a ?_⟩
  · obtain ⟨c, c0, k⟩ := z.submoduleIdentity_92 h f
    refine ⟨c, c0, fun N U d u =>
      ⟨toFunMapAdd_3 q ∘ₗ T.symm.toLinearMap ∘ₗ linearMapProdMap (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ toFunMapAdd_3 q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, explicitBoundsEq_2]
      rfl
    · have := submoduleMembership_34 q (k N U d u (toFunMapAdd_3 q.symm a) (by
        rw [← map_nsmul]; exact submoduleMembership_34 q.symm o))
      rwa [map_sub, aIdentity_29] at this
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, singleIdentity_44, Pi.single_apply]
    exact ite_eq_or_eq _ _ _
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, rr] using submoduleMembership_34 q.symm o

theorem latticeEqSubmodule (Y : AddMonoidEndSubmoduleAltData K e ε (Fin g)) :
    ∃ X : SubgroupRingAutMatrixActionData g 1 (subgroupRingAut_2 (e '' K)),
    X.lattice = submoduleInProof_55 _ ∧ ∀ a : ExplicitBoundsCarrier (Fin g), (∀ γ, Y.Φ γ a = a) →
      (a : ExplicitBoundsCarrier (Fin g) ⧸ X.lattice) ∈ X.isLocalRingIdentity := by
  choose s hs using fun σ : subgroupRingAut_2 (e '' K) =>
    existsAlgebraicClosure e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  let res : subgroupRingAut_2 (e '' K) →* algebraicClosureInProof_2 K :=
    .mk' s fun σ τ => Subtype.ext (RingEquiv.ext fun z =>
    e.injective ((hs _ z).symm.trans ((congrArg σ.1 (hs τ z)).trans (hs σ _))))
  have law (σ) {N : ℕ} (N₀ : N ≠ 0) : ∃ U, SubmoduleCondition_35 ε Y.θ (s σ).1 (N * (2 * N)) U ∧ ∀ a a',
    N • a ∈ submoduleInProof_55 _ →
      MatrixAlgCondition (Y.Φ (s σ)) (2 * N) a a' → N • U a ∈ submoduleInProof_55 _ ∧ ∃ l ∈ submoduleInProof_55 _,
        a' = U a + (2 * N) • l := by
    obtain ⟨U, h₁, h₂⟩ := Y.avImpl.law (s σ) (N * (2 * N)) (by positivity)
    have div (a : ExplicitBoundsCarrier (Fin g)) : (2 * N) • ((2 * N : ℕ) : ℚ)⁻¹ • a = a := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity)]
    exact ⟨U, h₁, fun a a' ha h => ⟨map_nsmul U N a ▸ h₁.1 _ ha, _,
      QuotientAddGroup.eq_iff_sub_mem.1
      (h.symm.trans (h₂ _ (by rwa [mul_smul, div]))), by
        rw [smul_sub, ← map_nsmul, div, div, add_sub_cancel]⟩⟩
  have c₀ : Y.c ≠ 0 := (algebraicClosureNeZero Y.minpolyIdentity 0).elim fun _ => left_ne_zero_of_mul
  let F (a : FinInProof (Fin g)) := Y.c⁻¹ * expInProof_6 Y.Ω ((2 : ℝ) • a)
  have value (a) : F (explicitBounds_6 a) = e (Y.θ (2 • a)) := by
    rw [← inv_mul_cancel_left₀ c₀ (e _), ← Y.minpolyIdentity.polynomialMvPolynomial, explicitBoundsIdentity_13]
    rfl
  have form : ActionCondition Y.Ω (submoduleInProof_55 _) (2 ^ 2) F := by
    obtain ⟨f, hf, h⟩ := Y.minpolyIdentity.sg.isOpenUnivDifferentiableOnConst
    refine ⟨⟨fun z => Y.c⁻¹ * f ((2 : ℂ) • z), by fun_prop, fun a => ?_⟩,
      fun l hl => funext fun a => ?_⟩
    · simp only [F, h, Prod.smul_fst, explicitBoundsIdentity_4, smulFstSmulSndEq_2, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      rw [mul_left_comm]
      congr 2
      push_cast
      ring
    obtain ⟨m, hm⟩ := submoduleIff_10.1 hl
    have := congrFun (castOfNatSmulFstEq Y.minpolyIdentity.sg m) ((2 : ℝ) • a)
    simp only [F, expDifferentiable, hm, smul_add, explicitBoundsIdentity,
      explicitBoundsIdentity_2] at this ⊢
    rw [← this, mul_left_comm]
    congr 3
    push_cast
    ring
  refine ⟨⟨Y.Ω, submoduleInProof_55 _, Y.Φ.comp res, Y.minpolyIdentity.sg, one_ne_zero, le_rfl, fun l hl =>
    nsmul_mem hl 1, fun σ a b => ?_,
    fun σ => ⟨2, two_ne_zero, F, fun z => ?_, F, form, form, fun a => ?_⟩⟩, rfl, fun a h σ => h _⟩
  · obtain ⟨m, m₀, hm⟩ := mNeSubmodule a
    obtain ⟨n, n₀, hn⟩ := mNeSubmodule b
    replace hm := submoduleMembership_33 (dvd_mul_right m n) hm
    replace hn := submoduleMembership_33 (dvd_mul_left n m) hn
    obtain ⟨U, act, h⟩ := law σ (mul_ne_zero m₀ n₀)
    refine ⟨2 * (m * n), by positivity, fun a' b' ha hb => ?_⟩
    obtain ⟨arithmeticActionDistBound, l, hl, rfl⟩ := h _ _ hm ha
    obtain ⟨ub, l', hl', rfl⟩ := h _ _ hn hb
    obtain ⟨x, hx⟩ := zIdentity_21 hl ub
    obtain ⟨y, hy⟩ := zIdentity_21 arithmeticActionDistBound hl'
    obtain ⟨z, hz⟩ := zIdentity_21 hl hl'
    rw [← Y.minpolyIdentity.ex, hs, (act.2 a (submoduleMembership_33 (dvd_mul_right _ _) hm)).2 b
      (submoduleMembership_33 (dvd_mul_right _ _) hn), Y.minpolyIdentity.ex]
    generalize m * n = N at hx hy
    refine (expIdentity_9 (x + y + 2 * N ^ 2 * z) ?_).symm
    simp only [explicitBounds_7, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul] at hx hy hz ⊢
    norm_cast
    simp only [nsmul_eq_mul] at hx hy ⊢
    push_cast
    linear_combination 2 * hx + 2 * hy + 4 * N ^ 2 * hz
  · obtain ⟨b, hb⟩ := algebraicClosureNeZero Y.minpolyIdentity 0
    obtain ⟨a, ha⟩ := aIdentity_25 two_ne_zero (explicitBounds_9 b)
    exact hb (by rw [ha]; simp [algebraicClosureInProof_9,
      (map_eq_zero e).1 ((value a).symm.trans (congrFun z _)), -nsmul_eq_mul])
  obtain ⟨N, N₀, hN⟩ := mNeSubmodule a
  obtain ⟨U, act, h⟩ := law σ N₀
  refine ⟨2 * N, by positivity, fun a' ha => ?_⟩
  obtain ⟨arithmeticActionDistBound, l, hl, rfl⟩ := h _ _ hN ha
  obtain ⟨x, hx⟩ := zIdentity_21 hl arithmeticActionDistBound
  rw [value, hs,
    (act.2 _ (submoduleMembership_33 (dvd_mul_right _ _)
    (smul_comm 2 N a ▸ nsmul_mem hN 2))).1, map_nsmul, ← value,
    ← congrFun (form.2 _ (nsmul_mem hl (2 * N))) (explicitBounds_6 (U a)), expDifferentiable,
      explicitBoundsIdentity_7, expIdentity_9 (t := 0) (4 * x), expEqOne,
    one_mul]
  replace hx := (dotProductEq_3 _ _).trans (congrArg _ hx)
  rw [explicitBoundsIdentity_13, explicitBoundsIdentity_2] at hx
  rw [explicitBoundsIdentity_13, explicitBoundsIdentity]
  norm_cast
  push_cast at hx ⊢
  linear_combination 8 * hx

theorem submoduleMatrixDistinct :
    (subgroupRingAut_2 (e '' K)).index ≠ 0 ∧ (subgroupRingAut_2 (e '' K)).index ≤ Module.finrank ℚ K := by
  have inj : Function.Injective fun q : RingAut ℂ ⧸ subgroupRingAut_2 (e '' K) =>
      (q.out : ℂ →+* ℂ).comp (e.comp (algebraMap K algebraicClosureInProof)) := fun q q' h => by
    rw [← q.out_eq, ← q'.out_eq]
    refine QuotientGroup.eq.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact q.out.symm_apply_eq.2 (RingHom.congr_fun h ⟨z, hz⟩).symm
  have := Finite.of_injective _ inj
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ inj).trans_eq
    (Nat.card_eq_fintype_card.trans (NumberField.Embeddings.card K ℂ))⟩

theorem factorialFunProp : ComputableNumberFieldCondition_6 := by
  refine ⟨fun t => (8 ^ (2 * t)).factorial * (t * 16), by fun_prop, fun t K _ A ht => ?_⟩
  have : Algebra.IsAlgebraic ℚ algebraicClosureInProof := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : algebraicClosureInProof →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := CompletionCondition.existsXIdentity e
  obtain ⟨_, _, X, π, k⟩ :=
    IsAlgClosedValuationPrimesCondition.existsNumberField_4 (g := topologicalKrullDimUnbotD A) (IsAlgClosedValuationPrimesCondition.grpProper A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := valueEqZero_282 (n := Fin (8 * topologicalKrullDimUnbotD A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, logInProof_16, -⟩ :=
    BotLtDvdMulTheory.zIdentity_5 (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, expInProof_3, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have h8Impl : (8 : ℕ) ≠ 0 := by norm_num
  have fin := nsmulAddMonoidHomInProof_2 explicitBoundsAbelianVariety
    (IsAlgClosedValuationPrimesCondition.grpProper A) h8Impl
  obtain ⟨L, _, le₂, logSubmatrixDet, fix⟩ := BotLtDvdMulTheory.yIdentity_2
    ((DistribMulAction.toAddMonoidEnd (algebraicClosureInProof_2 K) (AlgebraMapCarrier (IsAlgClosedValuationPrimesCondition.grpProper A))).comp
      (restrictImpl le₁)) fin
    ((explicitBoundsAbelianVariety _ (IsAlgClosedValuationPrimesCondition.grpProper A) _ h8Impl).2.le.trans
      (Nat.pow_le_pow_right h8Impl.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht))))
        ((pIdentity_5 fin).imp fun S k γ => k (restrictImpl le₁ γ))
  obtain ⟨Y, -, hY, -⟩ :=
    z.cardIdentity (le₁.trans le₂) fun γ => lift _ ⟨(fix (restrictImpl le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, weierstrassPIdentity, hZImpl⟩ := latticeEqSubmodule Y
  choose! a ha using k.gEqInl
  refine ⟨_, Z, submoduleMatrixDistinct.1, submoduleMatrixDistinct.2.trans (logSubmatrixDet.trans (Nat.mul_le_mul_left _ (logInProof_16.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P =>
      ψ (a P))
      (fun P hP => hZImpl _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, weierstrassPIdentity, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem SubgroupRingAutMatrixActionData.preimageImpl (X : SubgroupRingAutMatrixActionData g k Γ) {W : Matrix (Fin h) (Fin h) ℂ}
    (hW : IsSymmPosDefCondition W) {ι : Type} [Fintype ι]
    {φ : ι → ExplicitBoundsCarrier (Fin h) →ₗ[ℚ] ExplicitBoundsCarrier (Fin g)} (linear : ∀ i,
      ∃ N : Matrix (Fin g) (Fin h) ℂ, ∀ a,
      explicitBounds_3 X.Ω (explicitBounds_6 (φ i a)) = N *ᵥ explicitBounds_3 W (explicitBounds_6 a))
        (isometry : ∀ a b, ∑ i, explicitBounds_7 (φ i a) (φ i b) = explicitBounds_7 a b)
    {L : AddSubgroup (ExplicitBoundsCarrier (Fin h))} {l : ℕ} (l₀ : l ≠ 0) (up : ∀ a ∈ L, ∀ i,
      l • φ i a ∈ X.lattice) (σ : Γ)
    {u : AddMonoid.End (ExplicitBoundsCarrier (Fin h) ⧸ L)} (finiteIndexInProof_33 : ∀ a a' : ExplicitBoundsCarrier (Fin h), u a = a' →
      ∀ i,
      X.action σ (l • φ i a : ExplicitBoundsCarrier (Fin g)) = (l • φ i a' : ExplicitBoundsCarrier (Fin g))) :
    (∀ a b, ∃ n ≠ 0, ∀ a' b', MatrixAlgCondition u n a a' → MatrixAlgCondition u n b b' →
      σ.1 (expInProof_3 (explicitBounds_7 a b : ℚ)) = expInProof_3 (explicitBounds_7 a' b' : ℚ)) ∧
      ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', ActionCondition W L (r ^ 2) F ∧ ActionCondition W L (r ^ 2) F' ∧
        ActionCondition_2 σ.1 u F F' := by
  have power (f : ι → ℂ) : expInProof_3 (∑ i, f i) = ∏ i, expInProof_3 (f i) := by
    rw [expInProof_3, Finset.mul_sum, Complex.exp_sum]
    rfl
  have atTopAlgebraMap (n : ι → ℕ) (n₀ : ∀ i, n i ≠ 0) (s : ℕ) {a a'} (m : MatrixAlgCondition u ((∏ i, n i) * l) a a')
    (i) :
      MatrixAlgCondition (X.action σ) (n i) (s • φ i a) (s • φ i a') := by
    have z := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => n₀ i
    refine MatrixAlgCondition.actionInProof z (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) ?_
    have e (x) : ((∏ i, n i : ℕ) : ℚ)⁻¹ • s • φ i x = s • l • φ i
      ((((∏ i, n i) * l : ℕ) : ℚ)⁻¹ • x) := by
      rw [smul_comm, map_smul, ← Nat.cast_smul_eq_nsmul ℚ l, smul_smul (l : ℚ), Nat.cast_mul,
        _root_.mul_inv_rev,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 l₀)]
    rw [MatrixAlgCondition, e, e, QuotientAddGroup.mk_nsmul, map_nsmul, finiteIndexInProof_33 _ _ m,
      QuotientAddGroup.mk_nsmul _ _ s]
  refine ⟨fun a b => ?_, ?_⟩
  · choose n n₀ hn using fun i => X.pairing σ (φ i a) (φ i b)
    refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀,
      fun a' b' ha hb => ?_⟩
    rw [← isometry, ← isometry a', Rat.cast_sum, Rat.cast_sum, power, power, map_prod]
    exact Finset.prod_congr rfl fun i _ => hn i _ _ (by simpa using atTopAlgebraMap n n₀ 1 ha i) (by
      simpa using atTopAlgebraMap n n₀ 1 hb i)
  obtain ⟨r, r₀, F, F₀, F', hF, hF', c⟩ := X.conjugate σ
  obtain ⟨t, ht⟩ := not_forall.1 (mt (fEqZero X.pNeEval hF.1) F₀)
  obtain ⟨m, m₀, hm⟩ : ∃ m : ℕ, m ≠ 0 ∧ m • t ∈ X.lattice :=
    (mNeSubmodule t).elim fun m hm =>
    ⟨k * m, mul_ne_zero X.ne_zero hm.1, mul_smul k m t ▸ X.exponent _ hm.2⟩
  obtain ⟨t', move⟩ := X.relativeInequalityAtGtInl σ (mul_ne_zero two_ne_zero m₀) t
  have hm' : m • t' ∈ X.lattice := by
    have := MatrixAlgCondition.actionInProof (mul_ne_zero two_ne_zero m₀) (one_dvd _) move
    simp only [MatrixAlgCondition, Nat.cast_one, inv_one, one_smul] at this
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul] at hm ⊢
    rw [← this, ← map_nsmul, hm, map_zero]
  choose T hT using fun i => existsBasisFunProd_2 ((m * l) • φ i)
  choose A hA using linear
  have s (x y) :
    ∑ i, (r ^ 2 : ℕ) * explicitBounds (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * explicitBounds x
    y :=
    denseRangeInProof_4.induction_on₂ (p := fun x y => ∑ i,
      (r ^ 2 : ℕ) * explicitBounds (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * explicitBounds x y)
      (isClosed_eq (by unfold explicitBounds; fun_prop) (by
        unfold explicitBounds; fun_prop)) (fun a b => by
        simp only [hT, dotProductEq_3]
        rw [← isometry, Rat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [linearMapIdentity_9, LinearMap.smul_apply, map_nsmul]
        simp only [nsmul_eq_mul]
        push_cast
        ring) x y
  have form {G x} (hG : ActionCondition X.Ω X.lattice (r ^ 2) G) (hx : m • x ∈ X.lattice) :
      ActionCondition W L ((r * (m * l)) ^ 2) fun a => ∏ i,
        expDifferentiable (r ^ 2 : ℕ) (explicitBounds_6 x) G (T i a) := by
    have small := ActionCondition.evalIdentity_10 (L := X.lattice.map (nsmulAddMonoidHom m)) (t := x) X.pNeEval
      ⟨hG.1, fun _ ⟨y, hy, e⟩ => e ▸ hG.2 _ (nsmul_mem hy m)⟩ fun _ ⟨y, hy, e⟩ => by
        obtain ⟨z, hz⟩ := zIdentity_17 (X.le hx) (X.le hy)
        refine ⟨(r ^ 2 : ℕ) * z, ?_⟩
        simp only [← e, Int.cast_mul, Int.cast_natCast, ← hz, linearMapIdentity_9,
          nsmulAddMonoidHom_apply, map_nsmul,
          LinearMap.smul_apply]
    refine ⟨DifferentiableExpCondition.inlMemInr hW (l := fun _ => (r ^ 2 : ℕ)) (fun _ => X.pNeEval) (fun _ =>
      small.1) (fun i => (T i).toLinearMap)
      (fun i => (m * l) • A i) (fun i x => denseRangeInProof_4.induction_on (p := fun x =>
        explicitBounds_3 X.Ω (T i x) =
        ((m * l) • A i) *ᵥ explicitBounds_3 W x) x (isClosed_eq (by
          unfold explicitBounds_3 explicitBounds_5; fun_prop) (by
            unfold explicitBounds_3 explicitBounds_5; fun_prop))
          fun a => ?_) s, fun w hw => funext fun x => ?_⟩
    · obtain ⟨P, hP⟩ := X.pNeEval.existsToFunMapAdd
      rw [hT, smul_mulVec, ← hA, ← hP, ← map_nsmul]
      exact congrArg P (map_nsmul (AddMonoidHom.mk' explicitBounds_6 explicitBoundsIdentity_7) _ _)
    rw [expDifferentiable, ← Complex.ofReal_mul, ← s, Complex.ofReal_sum, power,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, hT, Complex.ofReal_mul]
    exact congrFun (small.2 _ ⟨_, up w hw i, (mul_smul m l _).symm⟩) _
  refine ⟨_, mul_ne_zero r₀ (mul_ne_zero m₀ l₀), _, Function.ne_iff.2 ⟨0,
    Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (expNeZero _) (by rwa [map_zero, zero_add])⟩, _, form hF hm, form hF' hm',
      fun a => ?_⟩
  choose n n₀ hn using fun i => actionInProof_4 hF' c m₀ hm move ((m * l) • φ i a)
  refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀, fun a' ha =>
    ?_⟩
  simp only [map_prod, hT]
  exact Finset.prod_congr rfl fun i _ => hn i _ (atTopAlgebraMap n n₀ _ ha i)

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g : ℕ}

private def detGtFromBlocks (g : ℕ) : (Fin g ⊕ Fin g → ℚ) ≃ₗ[ℚ] ExplicitBoundsCarrier (Fin g) :=
  LinearEquiv.sumArrowLequivProdArrow _ _ ℚ ℚ

private theorem matrixIdentity_1033 (Ω : Matrix (Fin g) (Fin g) ℂ) (x) :
    explicitBounds_3 Ω (explicitBounds_6 (detGtFromBlocks g x)) = matrixInProof_84 Ω *ᵥ ((↑) ∘ x) := by
  rw [fromCols_mulVec, one_mulVec]
  rfl

private theorem negMulVecFromBlocksMulVecEq (x y) :
    explicitBounds_7 (detGtFromBlocks g x) (detGtFromBlocks g y) = x ⬝ᵥ -J (Fin g) ℚ *ᵥ y := by
  rw [neg_mulVec, J, fromBlocks_mulVec]
  simp [detGtFromBlocks, explicitBounds_7, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem iffSubmodule_4 {x} : detGtFromBlocks g x ∈ submoduleInProof_55 _ ↔ ∃ m : _ → ℤ, x = (↑) ∘ m := by
  simp only [funext_iff, Function.comp_apply, ← Classical.skolem (p := fun i (z : ℤ) => x i = z)]
  simp [submoduleInProof_55, detGtFromBlocks, AddSubgroup.mem_prod, AddSubgroup.mem_pi,
    AddSubgroup.mem_zmultiples_iff, eq_comm]

theorem aMemSubmodule_8 {Ω N : Matrix (Fin g) (Fin g) ℂ} (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω)
    {p : ExplicitBoundsCarrier (Fin g) →ₗ[ℚ] ExplicitBoundsCarrier (Fin g)}
    (linear : ∀ a, explicitBounds_3 Ω (explicitBounds_6 (p a)) = N *ᵥ explicitBounds_3 Ω (explicitBounds_6 a))
      (idempotent : ∀ a, p (p a) = p a) (proper : p ≠ .id)
    {d : ℕ} (d₀ : d ≠ 0) (integral : ∀ l ∈ submoduleInProof_55 _, d • p l ∈ submoduleInProof_55 _) :
    ∃ h < g, ∃ (W : Matrix (Fin h) (Fin h) ℂ) (M : Matrix (Fin g) (Fin h) ℂ)
      (φ : ExplicitBoundsCarrier (Fin h) →ₗ[ℚ] ExplicitBoundsCarrier (Fin g))
      (ψ : ExplicitBoundsCarrier (Fin g) →ₗ[ℚ] ExplicitBoundsCarrier (Fin h)), IsSymmPosDefCondition W ∧
        (∀ a, explicitBounds_3 Ω (explicitBounds_6 (φ a)) = M *ᵥ explicitBounds_3 W (explicitBounds_6 a)) ∧
      (∀ a b, explicitBounds_7 (φ a) (φ b) = explicitBounds_7 a b) ∧ (∀ a, φ (ψ a) = p a) ∧
        (∀ a, ψ (φ a) = a) ∧ ∀ a, φ a ∈ submoduleInProof_55 _ → a ∈ submoduleInProof_55 _ := by
  have cast {α β : Type} [Fintype β] (X : Matrix α β ℚ) (x : β → ℚ) :
      ((↑) : ℚ → ℂ) ∘ (X *ᵥ x) = X.map (↑) *ᵥ ((↑) ∘ x) := by
    ext; simp [mulVec, dotProduct]
  obtain ⟨E, hE⟩ : ∃ E : Matrix _ _ ℚ, ∀ x, detGtFromBlocks g (E *ᵥ x) = p (detGtFromBlocks g x) :=
    ⟨LinearMap.toMatrix' ((detGtFromBlocks g).symm.conj p), fun x => by simp [LinearEquiv.conj_apply]⟩
  choose m hm using fun i => (iffSubmodule_4 (x := d • E *ᵥ ((↑) ∘ (Pi.single i 1 : _ → ℤ)))).1 (by
    rw [map_nsmul, hE]; exact integral _ (iffSubmodule_4.2 ⟨_, rfl⟩))
  have he : (of fun a b => m b a).map (↑) = (d : ℚ) • E := by
    ext a b
    simpa [mulVec, dotProduct, Pi.single_apply] using (congrFun (hm b) a).symm
  generalize (of fun a b => m b a) = e at he
  have EEImpl : E * E = E := ext_iff_mulVec.2 fun x => (detGtFromBlocks g).injective (by
    rw [← mulVec_mulVec, hE, hE, idempotent])
  obtain ⟨h, le, W, M, Φ, Ψ, hW, period, form, range, inv, int⟩ :=
    existsMatrixMatrix (Rat.castHom ℂ)
    (N := N) (e := e) mvPowerSeriesPderiv (Int.natCast_ne_zero.2 d₀) (Matrix.map_injective (Int.cast_injective
      (α := ℚ)) (by
      change (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _
      rw [map_mul, natCast_zsmul, map_nsmul, show (Int.castRingHom ℚ).mapMatrix e = _ from he,
        Matrix.smul_mul,
        Matrix.mul_smul, EEImpl, Nat.cast_smul_eq_nsmul])) (by
      have : matrixInProof_84 Ω * E.map ((↑) : ℚ → ℂ) = N * matrixInProof_84 Ω := by
        ext a b
        have := linear (detGtFromBlocks g (Pi.single b 1))
        rw [← hE, matrixIdentity_1033, matrixIdentity_1033, cast, mulVec_mulVec, mulVec_mulVec,
          show ((↑) : ℚ → ℂ) ∘ Pi.single b 1 =
          Pi.single b 1 by
            ext; simp [Pi.single_apply, apply_ite], mulVec_single_one, mulVec_single_one] at this
        exact congrFun this a
      rw [← this, ← Matrix.mul_smul]
      congr 1
      ext a b
      simpa using congrArg ((↑) : ℚ → ℂ) (congrFun₂ he a b))
  replace range : Φ * Ψ = E :=
    smul_right_injective _ (Nat.cast_ne_zero (R := ℚ).2 d₀) (range.trans he)
  refine ⟨h, le.lt_of_ne ?_, W, M, detGtFromBlocks g ∘ₗ Φ.mulVecLin ∘ₗ (detGtFromBlocks h).symm,
    detGtFromBlocks h ∘ₗ Ψ.mulVecLin ∘ₗ (detGtFromBlocks g).symm, hW, (detGtFromBlocks h).surjective.forall.2 fun x => ?_,
    (detGtFromBlocks h).surjective.forall₂.2 fun x y => ?_, (detGtFromBlocks g).surjective.forall.2 fun x => by
      simp [range, hE],
    fun a => by simp [inv], (detGtFromBlocks h).surjective.forall.2 fun x hx => ?_⟩
  · rintro rfl
    refine proper (LinearMap.ext ((detGtFromBlocks h).surjective.forall.2 fun x => ?_))
    rw [← hE, ← range, mul_eq_one_comm.1 inv, one_mulVec, LinearMap.id_apply]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      mulVecLin_apply, matrixIdentity_1033,
      cast, mulVec_mulVec]
    exact congrArg (· *ᵥ _) period
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      mulVecLin_apply, negMulVecFromBlocksMulVecEq]
    rw [← form, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  · obtain ⟨n, hn⟩ := (iffSubmodule_4 (x := Φ *ᵥ x)).1 (by simpa using hx)
    exact iffSubmodule_4.2 (int x n hn)

theorem powerSeriesIdentity_2 {G A B : Type} [Monoid G] [AddCommGroup A] [AddCommGroup B]
    (ρ : G →* AddMonoid.End B)
    {ι : A →+ B} (inj : Function.Injective ι) (intermediateFieldAlgebraicNumbers : ∀ σ a, ∃ a', ι a' = ρ σ (ι a)) :
    ∃ ρ' : G →* AddMonoid.End A, ∀ σ a, ι (ρ' σ a) = ρ σ (ι a) := by
  choose u hu using intermediateFieldAlgebraicNumbers
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (u σ) fun a b => inj (by simp only [map_add, hu]),
    AddMonoidHom.ext fun a => inj ((hu 1 a).trans (by rw [map_one]; rfl))⟩,
    fun σ τ => AddMonoidHom.ext fun a => inj ((hu _ a).trans (by
      rw [map_mul]; exact ((hu σ _).trans (congrArg _ (hu τ a))).symm))⟩, hu⟩

theorem linearIntegral : EncardCondition_2 := by
  intro g k c Γ X p c₀ hp
  obtain ⟨N, hN⟩ := hp.linear
  have integral (l) (hl : l ∈ submoduleInProof_55 (Fin g)) : (c * k) • p l ∈ submoduleInProof_55 _ := by
    rw [mul_smul, ← map_nsmul]
    exact X.le (hp.denominator _ (X.exponent l hl))
  obtain ⟨h, lt, W, M, φ, ψ, hW, linear, isometry, range, inv, int⟩ :=
    aMemSubmodule_8 X.pNeEval hN hp.idempotent hp.proper
      (mul_ne_zero c₀ X.ne_zero) integral
  have keep (a) : p (φ a) = φ a := by rw [← range, inv]
  let L := X.lattice.comap φ.toAddMonoidHom
  let ι := QuotientAddGroup.map L X.lattice φ.toAddMonoidHom le_rfl
  have hι (a : ExplicitBoundsCarrier (Fin h)) : ι a = φ a := rfl
  have inj : Function.Injective ι :=
    (injective_iff_map_eq_zero ι).2 fun y => QuotientAddGroup.induction_on y fun a z =>
    (QuotientAddGroup.eq_zero_iff a).2 ((QuotientAddGroup.eq_zero_iff (φ a)).1 z)
  obtain ⟨u, hu⟩ := powerSeriesIdentity_2 X.action inj fun σ y => QuotientAddGroup.induction_on y fun a =>
    (hp.intermediateFieldAlgebraicNumbers σ (φ a)).elim fun a' e => ⟨ψ a', by rw [hι, hι, range, ← e, keep]⟩
  have law (σ) := X.preimageImpl hW (φ := fun _ : Unit => φ) (fun _ => ⟨M, linear⟩) (by
    simpa using isometry) (L := L)
    one_ne_zero (fun a ha _ => (one_smul ℕ (φ a)).symm ▸ ha) σ (u := u σ) fun a a' e _ => by
      rw [one_smul, one_smul, ← hι, ← hι, ← hu, e]
  refine ⟨h, lt, ⟨W, L, u, hW, mul_ne_zero (mul_ne_zero X.ne_zero X.ne_zero) c₀, fun a ha =>
    int a (X.le ha),
    fun l hl => ?_, fun σ => (law σ).1, fun σ => (law σ).2⟩,
      (Set.encard_le_encard ?_).trans (Set.encard_image_le ι _)⟩
  · change φ _ ∈ X.lattice
    rw [map_nsmul, mul_assoc, mul_comm k c, mul_smul]
    refine X.exponent _ (aMemSubmodule_2 fun m hm =>
      (zIdentity_9 (int ((c * k) • ψ m) ?_) hl).imp fun z hz => ?_)
    · rw [map_nsmul, range]
      exact integral m hm
    · rw [← hz, ← isometry, map_nsmul, range, mulIdentity_53, hp.adjoint, keep, mulIdentity_57]
  · rintro y ⟨hy, a, rfl⟩
    exact ⟨ψ a, fun σ => inj (by rw [hu, hι, range, hy σ]), by rw [hι, range]⟩

end ExplicitAbelianVarieties

end
