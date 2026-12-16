import P.EffectiveAbelianVarieties.ComputableUniformBounds.ComputableEvenCondition
import P.EffectiveAbelianVarieties.RiemannForms.FlatLeCard
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable

namespace ExplicitAbelianVarieties

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module ThetaConstants ThetaConstants.repEqZero BotLtDvdMulTheory

variable {K M : snocLast} [NumberField K] [NumberField M] {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g : ℕ}

private theorem valueEqZero_282 {A : OverSpecGrpGaloisData K} {X : Ab M e ε (Fin g)} {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A} {n : Type}
    [Fintype n] [DecidableEq n] (h : KerIsOfFinAddOrderRangeKerData A X π) (q : n ≃ subringAlgebraicNumbers (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → ZmultiplesCarrier n →ₗ[ℚ] _) (l : ℕ) (ψ : ZmultiplesCarrier (Fin g) →ₗ[ℚ] _), subfieldInProof_2 X π W φ l ∧
      (∀ γ, subgroupRingAut A ε γ → KInProof ε π φ γ) ∧ (∀ i a, φ i (ψ a) = a ∨ φ i (ψ a) = 0) ∧ ∀ a, ψ a ∈ ChartsAndUniformization.submoduleInProof_19 _ → π a = 0 := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, sl⟩ := existsInj h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, subringMvPolynomial W ∧ MatrixCondition_7 W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := symIdentity_14 z.sp
    obtain ⟨-, s, w₂⟩ := matrixDistinct_2 (blockDiagonalInProof fun _ : Fin 8 => X.minpolyIdentity.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (existsEncArr a) :)⟩
  have rr : ∀ a, aevalIff_2 q.symm (aevalIff_2 q a) = a := aevalIffEqA q.symm
  let φ (i : Fin 8) := (continuousLinearMapProj i ∘ₗ T.toLinearMap) ∘ₗ aevalIff_2 q.symm
  have pi : ∀ i a, φ i (aevalIff_2 q (T.symm a)) = continuousLinearMapProj i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ ChartsAndUniformization.submoduleInProof_19 _ := fun a o => by
    simpa only [aevalIffEqA] using aevalIffMembership q (z.low (aevalIff_2 q.symm a) o)
  have up : ∀ a ∈ ChartsAndUniformization.submoduleInProof_19 _, ∀ i, π (l • φ i a) = 0 := fun a k i => z.up _ (aevalIffMembership q.symm k) i
  have l1 : MatrixCondition_7 (W.submatrix q q) W (aevalIff_2 q.symm) := by
    simpa using submatrixAevalIff q.symm (W.submatrix q q)
  have iso : subsemiringDep (W.submatrix q q) X.Ω φ l := ⟨fun i => linearMapCompApply l1 (linearMapCompApply lin (blockDiagonalInProof_2 i)),
    fun a b => ((sumIdentity_40 _ _).symm.trans (z.sp _ _)).trans (aevalIffIdentity_5 q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  refine ⟨W.submatrix q q, φ, l, aevalIff_2 q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i₀,
    ⟨h, submatrixInProof_2 q w, iso, fun x => ⟨_, fun i => pi i (linearIndependentIdentity x)⟩, low, up⟩, fun γ f => ⟨f, ?_⟩,
    fun i a => ?_, fun a o => sl a ?_⟩
  · obtain ⟨c, c0, k⟩ := z.lift h f
    refine ⟨c, c0, fun N U d u => ⟨aevalIff_2 q ∘ₗ T.symm.toLinearMap ∘ₗ toFunMapAdd_2 (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ aevalIff_2 q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, blockDiagonalEq]
      rfl
    · have := aevalIffMembership q (k N U d u (aevalIff_2 q.symm a) (by rw [← map_nsmul]; exact aevalIffMembership q.symm o))
      rwa [map_sub, aevalIffEqA] at this
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, injEqSingle, Pi.single_apply]
    exact ite_eq_or_eq _ _ _
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, rr] using aevalIffMembership q.symm o

private theorem univEqENNReal (Y : Ab K e ε (Fin g)) : ∃ X : SubgroupRingAutMatrixActionData g 1 (GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K)),
    X.lattice = submoduleInProof_19 _ ∧ ∀ a : ZmultiplesCarrier (Fin g), (∀ γ, Y.Φ γ a = a) → (a : ZmultiplesCarrier (Fin g) ⧸ X.lattice) ∈ X.isLocalRingIdentity := by
  choose s hs using fun σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K) => existsIsAlgClosureAlgebraicNumbers e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  let res : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K) →* DualCondition K := .mk' s fun σ τ => Subtype.ext (RingEquiv.ext fun z =>
    e.injective ((hs _ z).symm.trans ((congrArg σ.1 (hs τ z)).trans (hs σ _))))
  have law (σ) {N : ℕ} (N₀ : N ≠ 0) : ∃ U, ComplexTori.SubmoduleCondition_5 ε Y.θ (s σ).1 (N * (2 * N)) U ∧ ∀ a a', N • a ∈ submoduleInProof_19 _ →
      MatrixAlgCondition (Y.Φ (s σ)) (2 * N) a a' → N • U a ∈ submoduleInProof_19 _ ∧ ∃ l ∈ submoduleInProof_19 _, a' = U a + (2 * N) • l := by
    obtain ⟨U, h₁, h₂⟩ := Y.avImpl.law (s σ) (N * (2 * N)) (by positivity)
    have div (a : ZmultiplesCarrier (Fin g)) : (2 * N) • ((2 * N : ℕ) : ℚ)⁻¹ • a = a := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity)]
    exact ⟨U, h₁, fun a a' ha h => ⟨map_nsmul U N a ▸ h₁.1 _ ha, _, QuotientAddGroup.eq_iff_sub_mem.1
      (h.symm.trans (h₂ _ (by rwa [mul_smul, div]))), by rw [smul_sub, ← map_nsmul, div, div, add_sub_cancel]⟩⟩
  have c₀ : Y.c ≠ 0 := (algebraicNumbersNeZero Y.minpolyIdentity 0).elim fun _ => left_ne_zero_of_mul
  let F (a : V (Fin g)) := Y.c⁻¹ * intermediateFieldInProof Y.Ω ((2 : ℝ) • a)
  have value (a) : F (existsEncArr a) = e (Y.θ (2 • a)) := by
    rw [← inv_mul_cancel_left₀ c₀ (e _), ← Y.minpolyIdentity.polynomialMvPolynomial, subgroupEq]
    rfl
  have form : ActionCondition Y.Ω (submoduleInProof_19 _) (2 ^ 2) F := by
    obtain ⟨f, hf, h⟩ := Y.minpolyIdentity.sg.differentiableAtGtTop
    refine ⟨⟨fun z => Y.c⁻¹ * f ((2 : ℂ) • z), by fun_prop, fun a => ?_⟩,
      fun l hl => funext fun a => ?_⟩
    · simp only [F, h, Prod.smul_fst, symEq_2, smulFstSmulSndEq, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [mul_left_comm]
      congr 2
      push_cast
      ring
    obtain ⟨m, hm⟩ := PadicAlgClRingAutTheory.submoduleIff_7.1 hl
    have := congrFun (intermediateFieldIdentity_16 Y.minpolyIdentity.sg m) ((2 : ℝ) • a)
    simp only [F, algebraicIndependentEqZero, hm, smul_add, SpanBoundArithmeticActionCondition.symIdentity, SpanBoundArithmeticActionCondition.symIdentity_3] at this ⊢
    rw [← this, mul_left_comm]
    congr 3
    push_cast
    ring
  refine ⟨⟨Y.Ω, submoduleInProof_19 _, Y.Φ.comp res, Y.minpolyIdentity.sg, one_ne_zero, le_rfl, fun l hl => nsmul_mem hl 1, fun σ a b => ?_,
    fun σ => ⟨2, two_ne_zero, F, fun z => ?_, F, form, form, fun a => ?_⟩⟩, rfl, fun a h σ => h _⟩
  · obtain ⟨m, m₀, hm⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    obtain ⟨n, n₀, hn⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap b
    replace hm := submoduleMembership_29 (dvd_mul_right m n) hm
    replace hn := submoduleMembership_29 (dvd_mul_left n m) hn
    obtain ⟨U, act, h⟩ := law σ (mul_ne_zero m₀ n₀)
    refine ⟨2 * (m * n), by positivity, fun a' b' ha hb => ?_⟩
    obtain ⟨arithmeticActionDistBound, l, hl, rfl⟩ := h _ _ hm ha
    obtain ⟨ub, l', hl', rfl⟩ := h _ _ hn hb
    obtain ⟨x, hx⟩ := zIdentity_12 hl ub
    obtain ⟨y, hy⟩ := zIdentity_12 arithmeticActionDistBound hl'
    obtain ⟨z, hz⟩ := zIdentity_12 hl hl'
    rw [← Y.minpolyIdentity.ex, hs, (act.2 a (submoduleMembership_29 (dvd_mul_right _ _) hm)).2 b (submoduleMembership_29 (dvd_mul_right _ _) hn), Y.minpolyIdentity.ex]
    generalize m * n = N at hx hy
    refine (SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (x + y + 2 * N ^ 2 * z) ?_).symm
    simp only [subIsSymm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul] at hx hy hz ⊢
    norm_cast
    simp only [nsmul_eq_mul] at hx hy ⊢
    push_cast
    linear_combination 2 * hx + 2 * hy + 4 * N ^ 2 * hz
  · obtain ⟨b, hb⟩ := algebraicNumbersNeZero Y.minpolyIdentity 0
    obtain ⟨a, ha⟩ := aIdentity_19 two_ne_zero (natDegreeEqEval b)
    exact hb (by rw [ha]; simp [algebraicNumbers_10, (map_eq_zero e).1 ((value a).symm.trans (congrFun z _)), -nsmul_eq_mul])
  obtain ⟨N, N₀, hN⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
  obtain ⟨U, act, h⟩ := law σ N₀
  refine ⟨2 * N, by positivity, fun a' ha => ?_⟩
  obtain ⟨arithmeticActionDistBound, l, hl, rfl⟩ := h _ _ hN ha
  obtain ⟨x, hx⟩ := zIdentity_12 hl arithmeticActionDistBound
  rw [value, hs, (act.2 _ (submoduleMembership_29 (dvd_mul_right _ _) (smul_comm 2 N a ▸ nsmul_mem hN 2))).1, map_nsmul, ← value,
    ← congrFun (form.2 _ (nsmul_mem hl (2 * N))) (existsEncArr (U a)), algebraicIndependentEqZero, addIdentity_71, SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (t := 0) (4 * x), SpanBoundArithmeticActionCondition.oneIdentity,
    one_mul]
  replace hx := (symIdentity_11 _ _).trans (congrArg _ hx)
  rw [subgroupEq, SpanBoundArithmeticActionCondition.symIdentity_3] at hx
  rw [subgroupEq, SpanBoundArithmeticActionCondition.symIdentity]
  norm_cast
  push_cast at hx ⊢
  linear_combination 8 * hx

theorem submoduleMatrixDistinct :
    (GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K)).index ≠ 0 ∧ (GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K)).index ≤ Module.finrank ℚ K := by
  have inj : Function.Injective fun q : RingAut ℂ ⧸ GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K) =>
      (q.out : ℂ →+* ℂ).comp (e.comp (algebraMap K AlgebraicNumbers)) := fun q q' h => by
    rw [← q.out_eq, ← q'.out_eq]
    refine QuotientGroup.eq.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact q.out.symm_apply_eq.2 (RingHom.congr_fun h ⟨z, hz⟩).symm
  have := Finite.of_injective _ inj
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ inj).trans_eq
    (Nat.card_eq_fintype_card.trans (NumberField.Embeddings.card K ℂ))⟩

theorem factorialFunProp : ComputableNumberFieldCondition_6 := by
  refine ⟨fun t => (8 ^ (2 * t)).factorial * (t * 16), by fun_prop, fun t K _ A ht => ?_⟩
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := ThetaConstants.K.algebraicNumbersIdentity_2 e
  obtain ⟨_, _, X, π, k⟩ := existsNumberField (g := GaloisIsCommMonObjOfIsProperOfTheory.dim A) (comapIffValuation A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := valueEqZero_282 (n := Fin (8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, logInProof_16, -⟩ := zIdentity_5 (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have h8Impl : (8 : ℕ) ≠ 0 := by norm_num
  have fin := E3.nsmulAddMonoidHomInProof ChartsAndUniformization.finInf (comapIffValuation A) h8Impl
  obtain ⟨L, _, le₂, logSubmatrixDet, fix⟩ := yIdentity_2
    ((DistribMulAction.toAddMonoidEnd (DualCondition K) (AllData.MatrixMvPolynomialMatrixZeroLocus (comapIffValuation A))).comp (AlgebraicNumberSetting.finrankBound le₁)) fin
    ((ChartsAndUniformization.finInf _ (comapIffValuation A) _ h8Impl).2.le.trans (Nat.pow_le_pow_right h8Impl.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht)))) ((E3.pIdentity_2 fin).imp fun S k γ => k (AlgebraicNumberSetting.finrankBound le₁ γ))
  obtain ⟨Y, -, hY, -⟩ := z.cardIdentity (le₁.trans le₂) fun γ => lift _ ⟨(fix (AlgebraicNumberSetting.finrankBound le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, weierstrassPIdentity, hZImpl⟩ := univEqENNReal Y
  choose! a ha using k.gEqInl
  refine ⟨_, Z, submoduleMatrixDistinct.1, submoduleMatrixDistinct.2.trans (logSubmatrixDet.trans (Nat.mul_le_mul_left _ (logInProof_16.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P => ψ (a P))
      (fun P hP => hZImpl _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, weierstrassPIdentity, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end ExplicitAbelianVarieties
