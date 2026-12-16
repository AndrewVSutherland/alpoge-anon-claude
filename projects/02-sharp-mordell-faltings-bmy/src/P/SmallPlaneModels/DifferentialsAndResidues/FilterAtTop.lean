module
public import P.SmallPlaneModels.DifferentialsAndResidues.KGcMapComap

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace AlgebraicFunctionFields.V

variable {k F k' E k'' G : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F] [Field k']
  [IsAlgClosed k'] [Field E] [Algebra k' E] [submoduleInProof_4 k' E] [Field k''] [IsAlgClosed k''] [Field G]
  [Algebra k'' G] [submoduleInProof_4 k'' G]
open Polynomial

omit [submoduleInProof_4 k F] in
theorem coeffBound_42 (P : valuationSubringInProof k F) (p : F[X]) (y : F) {γ : ℤᵐ⁰}
    (h : ∀ c : k, P.1 (p.eval (algebraMap k F c * y)) ≤ γ) (j : ℕ) : P.1 (p.coeff j * y ^ j) ≤ γ := by
  let W : Submodule k F :=
    { carrier := {z | P.1 z ≤ γ}
      add_mem' a b := P.1.map_add_le a b
      zero_mem' := by simp
      smul_mem' c z hz := by
        rcases eq_or_ne c 0 with rfl | hc
        · simp
        · simpa [Algebra.smul_def, P.2.2 c hc] using hz }
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun l hl => ?_
  have : ∑ i ∈ Finset.range (p.natDegree + 1), monomial i (l (p.coeff i * y ^ i)) = 0 :=
    Polynomial.funext fun c => by
      rw [eval_zero, ← (Submodule.mem_dualAnnihilator l).1 hl _ (h c), eval_eq_sum_range (p := p),
        map_sum, eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval_monomial, mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_pow, map_pow,
        mul_left_comm]
  have := congrArg (coeff · j) this
  simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, coeff_zero] at this
  split_ifs at this with c
  · exact this
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, map_zero]

variable (m : EncPrimrecCondition k F k' E) {P : valuationSubringInProof k F}

omit [IsAlgClosed k] [submoduleInProof_4 k F] [IsAlgClosed k'] [submoduleInProof_4 k' E] in
theorem letIInProof_17 : letI := m.φ.toAlgebra; finrank F E = m.asIdealEqP := by
  let _ := m.φ.toAlgebra
  exact Algebra.finrank_eq_of_equiv_equiv m.φ.rangeRestrictFieldEquiv (RingEquiv.refl E) rfl

theorem letIInProof_8 : letI := m.φ.toAlgebra; FiniteDimensional F E := by
  let _ := m.φ.toAlgebra
  exact finite_of_finrank_pos (letIInProof_17 m ▸ m.finrankBound_5)

omit [IsAlgClosed k] [submoduleInProof_4 k F] [IsAlgClosed k'] [submoduleInProof_4 k' E] in
theorem mulIdentity_947 (f g : E) : m.dNotMemAdjoin (f * g) = m.dNotMemAdjoin f * m.dNotMemAdjoin g := map_mul _ f g

theorem valueNeZero_74 {f : E} (h : f ≠ 0) : m.dNotMemAdjoin f ≠ 0 := by
  let _ := m.φ.toAlgebra
  have := letIInProof_8 m
  exact Algebra.norm_ne_zero_iff.2 h

theorem finrankBoundLtOne {Q : valuationSubringInProof k' E} {a : F} (h : Q.1 (m.φ a) < 1) : (m.finrankBound Q).1 a < 1 := by
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  rw [← valuationSubringInProof.valuationIdentityPos _ ((_root_.map_ne_zero _).2 a0), m.valuationIdentityEqComapDistinct] at h
  exact (valuationSubringInProof.valuationIdentityPos _ a0).1 ((mul_pos_iff_of_pos_left (m.valuePos Q)).1 h)

theorem oneStrictBound_90 {f : E} (hf : ∀ Q, m.finrankBound Q = P → Q.1 f ≤ 1) :
    P.1 (m.dNotMemAdjoin f) ≤ 1 ∧ ∀ Q, m.finrankBound Q = P → Q.1 f < 1 → P.1 (m.dNotMemAdjoin f) < 1 := by
  let _ := m.φ.toAlgebra
  have := letIInProof_8 m
  let O := P.1.valuationSubring
  let _ := (m.φ.comp O.subtype).toAlgebra
  have : IsScalarTower O F E := .of_algebraMap_eq fun _ => rfl
  let A : Subalgebra k' E := { (m.φ.comp O.subtype).range.toSubsemiring with
    algebraMap_mem' a := ⟨⟨algebraMap k F (m.σ.symm a), (P.vAddIffValuation _).1 (P.algebraMapEqZero _).ge⟩,
      (m.comm _).trans (by simp)⟩ }
  let _ : Algebra O A := (m.φ.comp O.subtype).rangeRestrict.toAlgebra
  have : IsScalarTower O A E := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral O A :=
    Algebra.isIntegral_of_surjective (m.φ.comp O.subtype).rangeRestrict_surjective
  have hi : IsIntegral O f := isIntegral_trans f (isIntegralInProof_8 A
    (fun Q h => hf Q (m.isLocalRingIffValuation_2 fun a ha => h _ ⟨⟨a, ha⟩, rfl⟩))
    ⟨m.φ P.u, ⟨⟨_, (P.vAddIffValuation _).1 (zero_le_one.trans P.withZeroIdentity.2.1.ge)⟩, rfl⟩, transcendentalIffRange.2 fun ⟨a, ha⟩ => by
      obtain ⟨Q, rfl⟩ := m.surjectiveFinrankBound_2 P
      exact (m.valuePos Q).ne ((Q.algebraMapEqZero a).symm.trans (congrArg _ ha))⟩)
  have e : P.1 (m.dNotMemAdjoin f) = P.1 ((minpoly O f).coeff 0 : F) ^ finrank F⟮f⟯ E := by
    have hi' := Algebra.IsIntegral.isIntegral (R := F) f
    rw [EncPrimrecCondition.dNotMemAdjoin, Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hi',
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen, minpoly_gen,
      minpoly.isIntegrallyClosed_eq_field_fractions' F hi]
    simp
  refine ⟨e ▸ pow_le_one' ((minpoly O f).coeff 0).2 _, fun Q hQ h => ?_⟩
  rw [e]
  refine pow_lt_one' (hQ ▸ finrankBoundLtOne m ?_) finrank_pos.ne'
  have := congrArg (aeval f) (minpoly O f).X_mul_divX_add
  rw [minpoly.aeval, map_add, map_mul, aeval_X, aeval_C, add_eq_zero_iff_neg_eq] at this
  change Q.1 (algebraMap O E _) < 1
  rw [← this, Valuation.map_neg, map_mul]
  refine mul_lt_one_of_lt_of_le h ?_
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (((m.specIff Q P).2 hQ _).2 ((minpoly O f).divX.coeff i).2)
    (pow_le_one' (hf Q hQ) _)

theorem oneIdentity_133 {f : E} (hf : ∀ Q, m.finrankBound Q = P → Q.1 f = 1) : P.1 (m.dNotMemAdjoin f) = 1 := by
  obtain ⟨Q, hQ⟩ := m.surjectiveFinrankBound_2 P
  have pairIdentity : f ≠ 0 := fun e => by simpa [e] using hf Q hQ
  have : P.1 (m.dNotMemAdjoin f) * P.1 (m.dNotMemAdjoin f⁻¹) = 1 := by
    rw [← map_mul, ← mulIdentity_947, mul_inv_cancel₀ pairIdentity, EncPrimrecCondition.dNotMemAdjoin, map_one, map_one]
  exact (oneStrictBound_90 m fun Q h => (hf Q h).le).1.antisymm (this.ge.trans
    (mul_le_of_le_one_right' (oneStrictBound_90 m fun Q h => by simp [hf Q h]).1))

theorem sMembershipIdentity (P : valuationSubringInProof k F) : ∑ Q ∈ (m.sMembership P).toFinset, m.e Q = m.asIdealEqP :=
  (finsum_mem_eq_finite_toFinset_sum _ (m.sMembership P)).symm.trans (m.finrankBoundIdentity_14 P)

theorem valuationIdentityEqSMembership (P : valuationSubringInProof k F) (f : E) :
    P.valuationIdentity (m.dNotMemAdjoin f) = ∑ Q ∈ (m.sMembership P).toFinset, Q.valuationIdentity f := by
  classical
  let _ := m.φ.toAlgebra
  have := letIInProof_8 m
  rcases eq_or_ne f 0 with rfl | pairIdentity
  · simp [EncPrimrecCondition.dNotMemAdjoin, valuationSubringInProof.valuationIdentity]
  set S := (m.sMembership P).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.finrankBound Q = P := (m.sMembership P).mem_toFinset
  choose t ht using fun Q => approx S 0 fun Q' => if Q = Q' then -1 else 0
  simp only [Pi.zero_apply, sub_zero] at ht
  have t0 : ∀ Q ∈ S, t Q ≠ 0 := fun Q h e =>
    WithZero.exp_ne_zero ((ht Q Q h).symm.trans (by rw [e, map_zero]))
  have pr : ∀ (a : valuationSubringInProof k' E → ℤ), ∀ T ⊆ S, ∏ Q ∈ T, t Q ^ a Q ≠ 0 ∧
      P.valuationIdentity (m.dNotMemAdjoin (∏ Q ∈ T, t Q ^ a Q)) = ∑ Q ∈ T, a Q * P.valuationIdentity (m.dNotMemAdjoin (t Q)) ∧
      ∀ Q' ∈ S, Q'.valuationIdentity (∏ Q ∈ T, t Q ^ a Q) = ∑ Q ∈ T, if Q = Q' then a Q else 0 := fun a T hT => by
    induction T using Finset.induction_on with
    | empty => simp [EncPrimrecCondition.dNotMemAdjoin, valuationSubringInProof.valuationIdentity]
    | insert Q T h ih =>
      obtain ⟨i0, i1Impl, i2Impl⟩ := ih ((Finset.subset_insert _ _).trans hT)
      have n := zpow_ne_zero (a Q) (t0 Q (hT (Finset.mem_insert_self _ _)))
      simp only [Finset.prod_insert h, Finset.sum_insert h]
      refine ⟨mul_ne_zero n i0, ?_, fun Q' h' => ?_⟩
      · rw [mulIdentity_947, P.orderIdentity_2 (valueNeZero_74 m n) (valueNeZero_74 m i0), i1Impl, ← P.valuationIdentityIdentity]
        exact congrArg (P.valuationIdentity · + _) (map_zpow' (Algebra.norm F) Algebra.norm_inv _ _)
      · rw [Q'.orderIdentity_2 n i0, i2Impl Q' h', Q'.valuationIdentityIdentity, valuationSubringInProof.valuationIdentity, ht Q Q' h']
        split_ifs <;> simp
  have key : ∀ f ≠ 0, P.valuationIdentity (m.dNotMemAdjoin f) = ∑ Q ∈ S, Q.valuationIdentity f * P.valuationIdentity (m.dNotMemAdjoin (t Q)) := fun f pairIdentity => by
    obtain ⟨i0, i1Impl, i2Impl⟩ := pr (·.valuationIdentity f) S subset_rfl
    have := oneIdentity_133 m (P := P) (f := f / ∏ Q ∈ S, t Q ^ Q.valuationIdentity f) fun Q h => by
      rw [map_div₀, Q.subtypeIdentity pairIdentity, Q.subtypeIdentity i0, i2Impl Q (hS.2 h), Finset.sum_ite_eq', if_pos (hS.2 h),
        div_self WithZero.exp_ne_zero]
    rw [← div_mul_cancel₀ f i0, mulIdentity_947, P.orderIdentity_2 (valueNeZero_74 m (div_ne_zero pairIdentity i0)) (valueNeZero_74 m i0), i1Impl,
      valuationSubringInProof.valuationIdentity, this, div_mul_cancel₀ f i0]
    simp
  have k := key _ ((_root_.map_ne_zero m.φ).2 P.withZeroIdentity.2.2)
  rw [show m.dNotMemAdjoin (m.φ P.u) = _ from Algebra.norm_algebraMap P.u, letIInProof_17, ← zpow_natCast, P.valuationIdentityIdentity,
    P.withZeroIdentity.2.1, mul_one, ← sMembershipIdentity m P, Finset.sum_congr rfl fun Q h =>
      show Q.valuationIdentity (m.φ P.u) * _ = m.e Q * P.valuationIdentity (m.dNotMemAdjoin (t Q)) by
        rw [EncPrimrecCondition.e, hS.1 h]] at k
  have one : ∀ Q ∈ S, 1 ≤ P.valuationIdentity (m.dNotMemAdjoin (t Q)) := fun Q h =>
    (P.valuationIdentityPos (valueNeZero_74 m (t0 Q h))).2 ((oneStrictBound_90 m fun Q' h' => by
      rw [ht Q Q' (hS.2 h'), ← WithZero.exp_zero, WithZero.exp_le_exp]
      split_ifs <;> simp).2 Q (hS.1 h) (by
      rw [ht Q Q h, if_pos rfl, ← WithZero.exp_zero, WithZero.exp_lt_exp]; simp))
  have := (Finset.sum_eq_sum_iff_of_le fun Q h =>
    le_mul_of_one_le_right (m.valuePos Q).le (one Q h)).1 k
  rw [key f pairIdentity]
  exact Finset.sum_congr rfl fun Q h => by
    rw [mul_left_cancel₀ (m.valuePos Q).ne' ((this Q h).symm.trans (mul_one _).symm), mul_one]

theorem powDivisibility_47 {f : E} (hf : ∀ Q, m.finrankBound Q = P → Q.1 f ≤ 1) : ∃ χ : k[X], χ.Monic ∧
    χ.natDegree = m.asIdealEqP ∧ (∀ c, χ.eval c = P.ev (m.dNotMemAdjoin (m.φ (algebraMap k F c) - f))) ∧
    ∀ c (n : ℕ), (∀ c', P.1 (m.dNotMemAdjoin (m.φ (algebraMap k F c' * P.u + algebraMap k F c) - f)) ≤
      WithZero.exp (-n : ℤ)) → (X - C c) ^ n ∣ χ := by
  let _ := m.φ.toAlgebra
  have := letIInProof_8 m
  let p := (Algebra.lmul F E f).charpoly
  have ev : ∀ x, p.eval x = m.dNotMemAdjoin (m.φ x - f) := fun x => by
    rw [LinearMap.eval_charpoly, ← (Algebra.lmul F E).commutes, ← map_sub]
    rfl
  have coeffEqSupport : ∀ c, P.1 (algebraMap k F c) ≤ 1 := fun c => (P.vAddIffValuation _).1 (P.algebraMapEqZero _).ge
  obtain ⟨q, q1Impl, q2Impl, q3Impl⟩ := lifts_and_natDegree_eq_and_monic
    (f := P.1.valuationSubring.subtype) ((lifts_iff_coeff_lifts p).2 fun j => ⟨⟨_, show P.1 (p.coeff j) ≤ 1 by
      simpa only [one_pow, mul_one] using coeffBound_42 P p 1 (fun c => by
        rw [ev, mul_one, m.comm]
        exact (oneStrictBound_90 m fun Q h => Q.1.map_sub_le ((Q.vAddIffValuation _).1 (Q.algebraMapEqZero _).ge)
          (hf Q h)).1) j⟩, rfl⟩) (LinearMap.charpoly_monic _)
  obtain ⟨ρ, hρ⟩ := P.homogeneousSubmoduleEqPow
  have r : ∀ c, ρ ⟨_, coeffEqSupport c⟩ = c := fun c => (hρ _).trans (P.optionEquivLeftEqAeval (by simp))
  refine ⟨q.map ρ, q3Impl.map ρ, by rw [q3Impl.natDegree_map, q2Impl, LinearMap.charpoly_natDegree, letIInProof_17],
    fun c => ?_, fun c n h => X_sub_C_pow_dvd_iff.2 (X_pow_dvd_iff.2 fun j hj => ?_)⟩
  · rw [← ev, ← q1Impl]
    conv_lhs => rw [← r c, eval_map_apply, hρ]
    exact congrArg _ (eval_map_apply P.1.valuationSubring.subtype ⟨_, coeffEqSupport c⟩).symm
  · have := coeffBound_42 P (p.comp (X + C (algebraMap k F c))) P.u (fun c' => by simpa [ev] using h c') j
    have e : p.comp (X + C (algebraMap k F c)) =
        (q.comp (X + C ⟨_, coeffEqSupport c⟩)).map P.1.valuationSubring.subtype := by simp [map_comp, q1Impl]
    have e' : (q.map ρ).comp (X + C c) = (q.comp (X + C ⟨_, coeffEqSupport c⟩)).map ρ := by simp [map_comp, r]
    rw [e, coeff_map, map_mul, map_pow, P.withZeroIdentity.1, ← WithZero.exp_nsmul,
      ← le_div_iff₀ WithZero.exp_pos, ← WithZero.exp_sub] at this
    rw [e', coeff_map, hρ]
    refine P.optionEquivLeftEqAeval (((congrArg P.1 (by rw [map_zero, sub_zero]; rfl)).trans_le this).trans_lt ?_)
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    simp
    omega

theorem sMembershipIdentity_2 {f : E} (hf : ∀ Q, m.finrankBound Q = P → Q.1 f ≤ 1)
    (h : ∀ Q, m.finrankBound Q = P → Q.1 (f - algebraMap k' E (Q.ev f)) ≤ WithZero.exp (-m.e Q)) :
    m.σ (P.ev (m.dNotMemAdjoin f)) = ∏ Q ∈ (m.sMembership P).toFinset, Q.ev f ^ m.e Q := by
  classical
  obtain ⟨χ, c1, c2, c3Impl, ofNatCond⟩ := powDivisibility_47 m (P := P) (f := -f) (by simpa using hf)
  set S := (m.sMembership P).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.finrankBound Q = P := (m.sMembership P).mem_toFinset
  have eeImpl : ∀ Q, ((m.e Q).toNat : ℤ) = m.e Q := fun Q => Int.toNat_of_nonneg (m.valuePos Q).le
  let c := fun Q : valuationSubringInProof k' E => -m.σ.symm (Q.ev f)
  have d : ∏ Q ∈ S, (X - C (c Q)) ^ (m.e Q).toNat ∣ χ := by
    rw [← Finset.prod_fiberwise_of_maps_to fun Q h => Finset.mem_image_of_mem c h,
      Finset.prod_congr rfl fun a _ => (Finset.prod_congr rfl fun Q h => by
        rw [(Finset.mem_filter.1 h).2]).trans (Finset.prod_pow_eq_pow_sum ..)]
    refine Finset.prod_dvd_of_coprime (fun a _ b _ n => (pairwise_coprime_X_sub_C
      Function.injective_id n).pow) fun a _ => ofNatCond a _ fun c' => ?_
    set g := m.φ (algebraMap k F c' * P.u + algebraMap k F a) - -f with hg
    rcases eq_or_ne g 0 with z | g0Impl
    · let _ := m.φ.toAlgebra
      have := letIInProof_8 m
      simp [z, EncPrimrecCondition.dNotMemAdjoin]
    have coeffEqSupport : ∀ (Q : valuationSubringInProof k' E) a, Q.1 (algebraMap k' E a) ≤ 1 := fun Q a =>
      (Q.vAddIffValuation _).1 (Q.algebraMapEqZero _).ge
    have u : ∀ Q ∈ S, Q.1 (m.φ (algebraMap k F c' * P.u)) ≤ WithZero.exp (-m.e Q) := fun Q k => by
      rw [map_mul, map_mul, m.comm, Q.subtypeIdentity ((_root_.map_ne_zero m.φ).2 P.withZeroIdentity.2.2), ← hS.1 k]
      exact mul_le_of_le_one_left' (coeffEqSupport Q _)
    rw [P.subtypeIdentity (valueNeZero_74 m g0Impl), WithZero.exp_le_exp, neg_le_neg_iff, valuationIdentityEqSMembership, Nat.cast_sum,
      Finset.sum_filter]
    refine Finset.sum_le_sum fun Q k => ?_
    split_ifs with e
    · rw [eeImpl, ← neg_le_neg_iff (α := ℤ), ← WithZero.exp_le_exp, ← Q.subtypeIdentity g0Impl, hg, map_add, ← e, m.comm (c Q),
        map_neg, RingEquiv.apply_symm_apply, map_neg, sub_neg_eq_add, add_assoc, neg_add_eq_sub]
      exact Q.1.map_add_le (u Q k) (h Q (hS.1 k))
    · rw [Q.vAddIffValuation, hg, map_add, m.comm a]
      refine Q.1.map_sub_le (Q.1.map_add_le ((u Q k).trans ?_) (coeffEqSupport Q _)) (by simpa using hf Q (hS.1 k))
      rw [← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]
      exact (m.valuePos Q).le
  have := congrArg (eval 0) (eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun Q _ => (monic_X_sub_C _).pow _) c1 d (by
      rw [c2, natDegree_prod_of_monic _ _ fun Q _ => (monic_X_sub_C _).pow _]
      simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
      exact_mod_cast ((sMembershipIdentity m P).symm.trans (Finset.sum_congr rfl fun Q _ => (eeImpl Q).symm)).le))
  rw [c3Impl, map_zero, map_zero, zero_sub, neg_neg] at this
  rw [this, eval_prod, map_prod]
  exact Finset.prod_congr rfl fun Q _ => by simp [c, ← zpow_natCast, eeImpl]

theorem oneIdentity_206 {f : E} (hf : ∀ Q, m.finrankBound Q = P → Q.1 (f - 1) < 1) : P.ev (m.dNotMemAdjoin f) = 1 := by
  obtain ⟨χ, c1, -, c3Impl, -⟩ := powDivisibility_47 m (P := P) (f := 1 - f) fun Q h =>
    (Q.1.map_sub_swap _ _).trans_le (hf Q h).le
  have := c3Impl 1
  rw [map_one, map_one, sub_sub_cancel, (IsAlgClosed.splits χ).eval_eq_prod_roots_of_monic c1] at this
  refine this.symm.trans (Multiset.prod_eq_one fun x hx => ?_)
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  refine sub_eq_self.2 (by_contra fun a0 => ?_)
  have u := oneIdentity_133 m (P := P) (f := m.φ (algebraMap k F a) - (1 - f)) fun Q h => by
    have := Q.2.2 _ ((_root_.map_ne_zero m.σ).2 a0)
    rw [m.comm, Q.1.map_sub_eq_of_lt_left (by rw [this, Q.1.map_sub_swap]; exact hf Q h), this]
  exact ((P.valuationIff_7 u.le).1 ((c3Impl a).symm.trans (isRoot_of_mem_roots ha))).ne u

theorem EncPrimrecCondition.pushIdentity_27 (m : EncPrimrecCondition k F k' E) (f : E) : m.push (natDegreeBound k' f) = natDegreeBound k (m.dNotMemAdjoin f) := by
  classical
  ext P
  rw [valuationIdentityIdentity_3, valuationIdentityEqSMembership, EncPrimrecCondition.push, Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum]
  simp only [Finsupp.single_apply, ← Finset.sum_filter, ← valuationIdentityIdentity_3]
  exact Finset.sum_subset (fun Q h => by simpa using (Finset.mem_filter.1 h).2) fun Q h h' =>
    by_contra fun c => h' (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 c, by simpa using h⟩)

theorem EncPrimrecCondition.filterAtTop (m : EncPrimrecCondition k F k' E) (P : valuationSubringInProof k F) {f : E} (hf : ∀ Q, m.finrankBound Q = P → Q.1 f ≤ 1) :
    P.1 (m.dNotMemAdjoin f) ≤ 1 ∧ m.σ (P.ev (m.dNotMemAdjoin f)) = ∏ᶠ (Q) (_ : m.finrankBound Q = P), Q.ev f ^ m.e Q := by
  refine ⟨(oneStrictBound_90 m hf).1, Eq.trans ?_ (finprod_mem_eq_finite_toFinset_prod _ (m.sMembership P)).symm⟩
  have hS : ∀ {Q}, Q ∈ (m.sMembership P).toFinset ↔ m.finrankBound Q = P := (m.sMembership P).mem_toFinset
  by_cases z : ∃ Q, m.finrankBound Q = P ∧ Q.ev f = 0
  · obtain ⟨Q, a, b⟩ := z
    rw [(P.valuationIff_7 (oneStrictBound_90 m hf).1).2 ((oneStrictBound_90 m hf).2 Q a ((Q.valuationIff_7 (hf Q a)).1 b)),
      map_zero, Finset.prod_eq_zero (hS.2 a) (by rw [b, zero_zpow _ (m.valuePos Q).ne'])]
  push Not at z
  obtain ⟨g, hg⟩ := approx (m.sMembership P).toFinset (fun Q => algebraMap k' E (Q.ev f))
    fun Q => -m.e Q
  have g1 : ∀ Q, m.finrankBound Q = P → Q.1 (g - algebraMap k' E (Q.ev f)) < 1 := fun Q h => by
    rw [hg Q (hS.2 h), ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]
    exact m.valuePos Q
  have g2 : ∀ Q, m.finrankBound Q = P → Q.1 g = 1 := fun Q h => by
    have := Q.2.2 _ (z Q h)
    rw [← sub_add_cancel g, Q.1.map_add_eq_of_lt_right ((g1 Q h).trans_eq this.symm), this]
  obtain ⟨Q, hQ⟩ := m.surjectiveFinrankBound_2 P
  have g0Impl : g ≠ 0 := fun e => by simpa [e] using g2 Q hQ
  have continuousLinearMapInProof : ∀ Q, m.finrankBound Q = P → Q.1 (f / g - 1) < 1 := fun Q h => by
    rw [div_sub_one g0Impl, map_div₀, g2 Q h, div_one, ← sub_sub_sub_cancel_right]
    exact Q.1.map_sub_lt (Q.specMapIdentity (hf Q h)) (g1 Q h)
  rw [← div_mul_cancel₀ f g0Impl, mulIdentity_947, P.searchProcedureMvPolynomial (oneStrictBound_90 m fun Q h => by
      simpa [g2 Q h] using hf Q h).1 (oneIdentity_133 m g2).le, oneIdentity_206 m continuousLinearMapInProof, one_mul,
    sMembershipIdentity_2 m (fun Q h => (g2 Q h).le) fun Q h => by rw [Q.optionEquivLeftEqAeval (g1 Q h), hg Q (hS.2 h)],
    div_mul_cancel₀ f g0Impl]
  exact Finset.prod_congr rfl fun Q h => by rw [Q.optionEquivLeftEqAeval (g1 Q (hS.1 h))]

end AlgebraicFunctionFields.V

end
