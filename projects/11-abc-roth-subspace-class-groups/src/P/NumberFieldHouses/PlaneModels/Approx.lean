module
public import P.NumberFieldHouses.PlaneModels.SubEqWithZero

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace AlgebraicFunctionFields.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem withZeroIff {D : Dv k F} {f : F} : f ∈ pImpl D ↔ ∀ P, P.1 f ≤ WithZero.exp (D P) := Iff.rfl

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem valuationIdentityIff_3 {D : Dv k F} {f : F} (hf : f ≠ 0) : f ∈ pImpl D ↔ ∀ P, -D P ≤ P.valuationIdentity f := forall_congr' fun P => by
  change P.1 f ≤ _ ↔ _
  rw [valuationSubringInProof.valuationIdentity, neg_le_neg_iff, WithZero.log_le_iff_le_exp ((map_ne_zero _).2 hf)]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem withZeroExpLeExpLe {D E : Dv k F} (h : D ≤ E) : pImpl D ≤ pImpl E := fun _ hf P => (hf P).trans (WithZero.exp_le_exp.2 (h P))

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem mulMemAdd_2 {D E : Dv k F} {f g : F} (hf : f ∈ pImpl D) (hg : g ∈ pImpl E) :
    f * g ∈ pImpl (D + E) := fun v => by
  change v.1 (f * g) ≤ _
  rw [map_mul, Finsupp.add_apply, WithZero.exp_add]
  exact mul_le_mul' (hf v) (hg v)

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem valuationSubringInProof.subtypeIdentity (P : valuationSubringInProof k F) {f : F} (hf : f ≠ 0) : P.1 f = WithZero.exp (-P.valuationIdentity f) := by
  rw [valuationSubringInProof.valuationIdentity, neg_neg, WithZero.exp_log ((map_ne_zero _).2 hf)]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem valuationSubringInProof.orderIdentity_2 (P : valuationSubringInProof k F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.valuationIdentity (f * g) = P.valuationIdentity f + P.valuationIdentity g := by
  rw [valuationSubringInProof.valuationIdentity, map_mul, WithZero.log_mul ((map_ne_zero _).2 hf) ((map_ne_zero _).2 hg), neg_add]
  rfl

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem valuationSubringInProof.valuationIdentityIdentity (P : valuationSubringInProof k F) (f : F) (n : ℤ) : P.valuationIdentity (f ^ n) = n * P.valuationIdentity f := by
  rw [valuationSubringInProof.valuationIdentity, map_zpow₀, WithZero.log_zpow, valuationSubringInProof.valuationIdentity, smul_eq_mul, mul_neg]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem valuationSubringInProof.algebraMapEqZero (P : valuationSubringInProof k F) (a : k) : P.valuationIdentity (algebraMap k F a) = 0 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp [valuationSubringInProof.valuationIdentity]
  · simp [valuationSubringInProof.valuationIdentity, P.2.2 a h]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem valuationSubringInProof.vAddIffValuation (P : valuationSubringInProof k F) (f : F) : 0 ≤ P.valuationIdentity f ↔ P.1 f ≤ 1 := by
  rcases eq_or_ne f 0 with rfl | h
  · simp [valuationSubringInProof.valuationIdentity]
  · rw [P.subtypeIdentity h, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem valuationSubringInProof.valuationIdentityPos (P : valuationSubringInProof k F) {f : F} (hf : f ≠ 0) : 0 < P.valuationIdentity f ↔ P.1 f < 1 := by
  rw [P.subtypeIdentity hf, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem valuationSubringInProof.withZeroIdentity (P : valuationSubringInProof k F) : P.1 P.u = WithZero.exp (-1) ∧ P.valuationIdentity P.u = 1 ∧ P.u ≠ 0 := ⟨withZeroIdentity_5 P, by rw [valuationSubringInProof.valuationIdentity, withZeroIdentity_5, WithZero.log_exp, neg_neg], valueNeZero_261 P⟩

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem valuationSubringInProof.pEqQ_6 {P Q : valuationSubringInProof k F} (h : ∀ f, P.1 f ≤ 1 → Q.1 f ≤ 1) : P = Q := pEqQ_13 h

omit [submoduleInProof_4 k F] in
theorem transcendentalIffRange {f : F} : Transcendental k f ↔ f ∉ Set.range (algebraMap k F) := ⟨fun h ⟨a, e⟩ => h (e ▸ isAlgebraic_algebraMap a), fun h => transcendentalInProof_6 fun a e => h ⟨a, e⟩⟩

omit [IsAlgClosed k] in
theorem finiteDimensionalInProof {t : F} (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ F := finiteDimensionalInProof_9 ht

theorem existsMonicEvalEval : ∃ t : F, Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ F := existsTranscendentalIsSeparable

theorem isSeparableInProof (P : valuationSubringInProof k F) {t : F} (ht : P.valuationIdentity t = 1) : Algebra.IsSeparable k⟮t⟯ F := by
  have t0 : t ≠ 0 := fun e => by simp [e, valuationSubringInProof.valuationIdentity] at ht
  refine isSeparableInProof_4 (transcendentalInProof_5 P t0 ((P.valuationIdentityPos t0).1 (by omega)).ne) fun p hp x e => hp ?_
  rw [← e, ← zpow_natCast, valuationSubringInProof.valuationIdentityIdentity] at ht
  exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg p) ht

theorem valuationSubringInProof.specMapIdentity (P : valuationSubringInProof k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (f - algebraMap k F (P.ev f)) < 1 := by
  rw [valuationSubringInProof.ev, dif_pos (algebraMapLtOne P hf)]
  exact (algebraMapLtOne P hf).choose_spec

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem valuationSubringInProof.optionEquivLeftEqAeval (P : valuationSubringInProof k F) {f : F} {a : k} (ha : P.1 (f - algebraMap k F a) < 1) :
    P.ev f = a := by
  rw [valuationSubringInProof.ev, dif_pos ⟨a, ha⟩]
  exact aEqB_14 P (Exists.choose_spec (p := fun a : k => P.1 (f - algebraMap k F a) < 1) ⟨a, ha⟩) ha

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem valuationSubringInProof.valueEqZero_124 (P : valuationSubringInProof k F) {f : F} (hf : 1 < P.1 f) : P.ev f = 0 := dif_neg fun ⟨_, h⟩ => hf.not_ge (oneBound_38 P h)

theorem valuationSubringInProof.valuationIff_7 (P : valuationSubringInProof k F) {f : F} (hf : P.1 f ≤ 1) : P.ev f = 0 ↔ P.1 f < 1 :=
  ⟨fun e => by simpa [e] using P.specMapIdentity hf, fun e => P.optionEquivLeftEqAeval (by simpa using e)⟩

theorem valuationSubringInProof.addIdentity_16 (P : valuationSubringInProof k F) {f g : F} (hf : P.1 f ≤ 1) (hg : P.1 g ≤ 1) :
    P.ev (f + g) = P.ev f + P.ev g := P.optionEquivLeftEqAeval (by
  rw [map_add, add_sub_add_comm]
  exact P.1.map_add_lt (valuationSubringInProof.specMapIdentity P hf) (valuationSubringInProof.specMapIdentity P hg))

theorem valuationSubringInProof.searchProcedureMvPolynomial (P : valuationSubringInProof k F) {f g : F} (hf : P.1 f ≤ 1) (hg : P.1 g ≤ 1) :
    P.ev (f * g) = P.ev f * P.ev g := P.optionEquivLeftEqAeval (by
  rw [map_mul, show f * g - _ = (f - algebraMap k F (P.ev f)) * g +
    algebraMap k F (P.ev f) * (g - algebraMap k F (P.ev g)) by ring]
  refine P.1.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_right' hg).trans_lt (valuationSubringInProof.specMapIdentity P hf)
  · exact (mul_le_of_le_one_left' (algebraMapLeOne P _)).trans_lt (valuationSubringInProof.specMapIdentity P hg))

theorem valuationSubringInProof.homogeneousSubmoduleEqPow (P : valuationSubringInProof k F) : ∃ φ : P.1.valuationSubring →+* k, ∀ f, φ f = P.ev f :=
  ⟨{ toFun f := P.ev f
     map_one' := P.optionEquivLeftEqAeval (by simp)
     map_zero' := P.optionEquivLeftEqAeval (by simp)
     map_mul' f g := P.searchProcedureMvPolynomial f.2 g.2
     map_add' f g := P.addIdentity_16 f.2 g.2 }, fun _ => rfl⟩

theorem valuationSubringInProof.mvPolynomialIdentity_35 (P : valuationSubringInProof k F) {σ : Type} (f : σ → F) (hf : ∀ i, P.1 (f i) ≤ 1)
    (G : MvPolynomial σ k) : P.1 (MvPolynomial.aeval f G) ≤ 1 ∧
      P.ev (MvPolynomial.aeval f G) = MvPolynomial.eval (fun i => P.ev (f i)) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]
    exact ⟨algebraMapLeOne P a, P.optionEquivLeftEqAeval (by simp)⟩
  | add p q hp hq =>
    rw [map_add (MvPolynomial.aeval f), map_add (MvPolynomial.eval _)]
    exact ⟨P.1.map_add_le hp.1 hq.1, by rw [valuationSubringInProof.addIdentity_16 P hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul (MvPolynomial.eval _), MvPolynomial.aeval_X, MvPolynomial.eval_X]
    exact ⟨(map_mul P.1 _ _).trans_le (mul_le_one' hp.1 (hf i)), by
      rw [valuationSubringInProof.searchProcedureMvPolynomial P hp.1 (hf i), hp.2]⟩

theorem coeffIdentity_11 (O : ValuationSubring F) (hO : O ≠ ⊤) (hk : ∀ a : k, algebraMap k F a ∈ O) :
    ∃ P : valuationSubringInProof k F, ∀ f, f ∈ O ↔ P.1 f ≤ 1 := by
  obtain ⟨t, ht, _⟩ := existsMonicEvalEval (k := k) (F := F)
  have := finiteDimensionalInProof_9 ht
  suffices ∃ P : valuationSubringInProof k F, P.1.valuationSubring = O from this.imp fun P e f => by rw [← e]; rfl
  rcases O.mem_or_inv_mem t with h | h
  · exact valuationSubringEqO ht O hO hk h
  · have e : k⟮t⁻¹⟯ = k⟮t⟯ := le_antisymm
      (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k t)))
      (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k t⁻¹)))
    have ht' : Transcendental k t⁻¹ := fun c => ht (IsAlgebraic.inv_iff.1 c)
    have := finiteDimensionalInProof_9 ht'
    have : Algebra.IsSeparable k⟮t⁻¹⟯ F := by rwa [e]
    exact valuationSubringEqO ht' O hO hk h

theorem oneStrictBound_15 (A : Subalgebra k F) (I : Ideal A) (h0 : I ≠ ⊥) (h1 : I ≠ ⊤) :
    ∃ P : valuationSubringInProof k F, (∀ f ∈ A, P.1 f ≤ 1) ∧ ∀ f ∈ I, P.1 (f : F) < 1 := by
  obtain ⟨O, h2, h3⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A.toSubring) I h1
  have h4 : ∀ f ∈ I, (f : F) ≠ 0 → (f : F)⁻¹ ∉ O := fun f hf h =>
    (O.mem_nonunits_iff_or.1 (h3 ⟨f, hf, rfl⟩)).resolve_left h
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨P, hP⟩ := coeffIdentity_11 (k := k) O (fun e => h4 x hx (fun c => x0 (Subtype.ext c))
    (e ▸ trivial)) fun a => h2 (A.algebraMap_mem a)
  refine ⟨P, fun f hf => (hP f).1 (h2 hf), fun f hf => ?_⟩
  rcases eq_or_ne (f : F) 0 with e | e
  · simp [e]
  · have := h4 f hf e
    rwa [hP, not_le, map_inv₀, one_lt_inv₀ (zero_lt_iff.2 ((map_ne_zero _).2 e))] at this

theorem existsHeightOneSpectrumAsIdeal {t : F} (ht : Transcendental k t) (a : k) :
    ∃ P : valuationSubringInProof k F, P.1 (t - algebraMap k F a) < 1 := by
  have h0 : t - algebraMap k F a ≠ 0 := fun e => ht (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
  let x : Algebra.adjoin k {t} := ⟨t - algebraMap k F a,
    sub_mem (Algebra.self_mem_adjoin_singleton k t) (Subalgebra.algebraMap_mem _ a)⟩
  obtain ⟨P, -, h⟩ := oneStrictBound_15 (Algebra.adjoin k {t}) (Ideal.span {x})
    (fun e => h0 (congrArg Subtype.val (Ideal.span_singleton_eq_bot.1 e))) fun e => by
      obtain ⟨⟨y, hy⟩, e⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
      obtain ⟨q, rfl⟩ := hy
      have : (Polynomial.X - Polynomial.C a) * q = 1 := transcendental_iff_injective.1 ht (by
        simpa using congrArg Subtype.val e)
      simpa using congrArg (Polynomial.eval a) this
  exact ⟨P, h x (Ideal.mem_span_singleton_self x)⟩

instance instInfiniteValuationSubring : Infinite (valuationSubringInProof k F) := by
  obtain ⟨t, ht, -⟩ := submoduleInProof_4.ex (k := k) (F := F)
  choose P hP using existsHeightOneSpectrumAsIdeal ht
  exact Infinite.of_injective P fun a b e => aEqB_14 (P b) (e ▸ hP a) (hP b)

theorem lead (D : Dv k F) (P : valuationSubringInProof k F) : ∃ l : pImpl D →ₗ[k] k,
    (∀ f : pImpl D, l f = P.ev (f * P.u ^ (D P))) ∧
      ∀ f : pImpl D, l f = 0 ↔ (f : F) ∈ pImpl (D - mvPolynomialEqAeval P) := by
  classical
  have e : ∀ f, P.1 (f * P.u ^ D P) = P.1 f / WithZero.exp (D P) := fun f => by
    rw [map_mul, map_zpow₀, withZeroIdentity_5 P, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one,
      WithZero.exp_neg, div_eq_mul_inv]
  have kkImpl : ∀ f : pImpl D, P.1 (f * P.u ^ D P) ≤ 1 := fun f => by
    rw [e, div_le_one₀ WithZero.exp_pos]
    exact withZeroIff.1 f.2 P
  refine ⟨⟨⟨fun f => P.ev (f * P.u ^ D P), fun f g => by
    rw [Submodule.coe_add, add_mul, valuationSubringInProof.addIdentity_16 P (kkImpl f) (kkImpl g)]⟩, fun a f => by
      dsimp only
      rw [Submodule.coe_smul, Algebra.smul_def, mul_assoc, valuationSubringInProof.searchProcedureMvPolynomial P (algebraMapLeOne P a) (kkImpl f),
        P.optionEquivLeftEqAeval (a := a) (by simp)]
      rfl⟩, fun _ => rfl, fun f => ?_⟩
  refine (valuationSubringInProof.valuationIff_7 P (kkImpl f)).trans ?_
  rw [e, div_lt_one₀ WithZero.exp_pos, withZeroIff]
  refine ⟨fun c v => ?_, fun c => (c P).trans_lt (WithZero.exp_lt_exp.2 (by simp))⟩
  rcases eq_or_ne v P with rfl | hvImpl
  · rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
    simpa using c
  · simpa [Finsupp.single_eq_of_ne hvImpl] using withZeroIff.1 f.2 v

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem approx (S : Finset (valuationSubringInProof k F)) (a : valuationSubringInProof k F → F) (n : valuationSubringInProof k F → ℤ) :
    ∃ f : F, ∀ P ∈ S, P.1 (f - a P) = WithZero.exp (n P) := subEqWithZero_2 S a n

theorem isIntegralInProof_8 (A : Subalgebra k F) {f : F}
    (h : ∀ P : valuationSubringInProof k F, (∀ a ∈ A, P.1 a ≤ 1) → P.1 f ≤ 1) (hA : ∃ t ∈ A, Transcendental k t) :
    IsIntegral A f := by
  have h1 : f ∈ (integralClosure (Subring.closure (A : Set F)) F).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨O, hO⟩
    rcases eq_or_ne O ⊤ with rfl | c
    · trivial
    obtain ⟨P, hP⟩ := coeffIdentity_11 (k := k) O c fun a => hO (A.algebraMap_mem a)
    exact (hP f).2 (h P fun a ha => (hP a).1 (hO ha))
  rw [show Subring.closure (A : Set F) = A.toSubring from Subring.closure_eq A.toSubring] at h1
  exact h1

end AlgebraicFunctionFields.V

end
