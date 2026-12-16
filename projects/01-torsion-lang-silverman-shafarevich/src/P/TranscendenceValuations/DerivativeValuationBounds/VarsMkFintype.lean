import Mathlib
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

noncomputable section
namespace UniformBounds.UnreachableTacticUnusedTacticTheory
open MvPolynomial Set
section one
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] {O : ValuationSubring K} {u : σ → K} {i : σ}
  (l : O.valuation (u i) < 1) (h : ∀ P : MvPolynomial σ k, P ≠ 0 → i ∉ P.vars → O.valuation (aeval u P) = 1)
include h

theorem algebraMapMemO (c : k) : algebraMap k K c ∈ O := by
  by_cases z : c = 0
  · rw [z, map_zero]
    exact zero_mem O
  · have := h (C c) (by simpa using z) (by simp)
    rw [aeval_C] at this
    exact (O.valuation_le_one_iff _).1 this.le

include l
theorem oMembership_3 (j : σ) : u j ∈ O := by
  by_cases e : i = j
  · exact (O.valuation_le_one_iff _).1 (e ▸ l.le)
  · have := h (X j) (X_ne_zero j) (by simpa [vars_X] using e)
    rw [aeval_X] at this
    exact (O.valuation_le_one_iff _).1 this.le

theorem evalMembership (P : MvPolynomial σ k) : aeval u P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact algebraMapMemO h c
  | add p q a b => rw [map_add]; exact add_mem a b
  | mul_X p j a => rw [map_mul, aeval_X]; exact mul_mem a (oMembership_3 l h j)

theorem small (P : MvPolynomial σ k) : O.valuation (aeval u (X i * P)) < 1 := by
  rw [map_mul, aeval_X, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (evalMembership l h P))) l

theorem mvPolynomialIdentity {P : MvPolynomial σ k} (n : ¬X i ∣ P) : O.valuation (aeval u P) = 1 := by
  have a := h (P.modMonomial (Finsupp.single i 1)) (fun z => n (X_dvd_iff_modMonomial_eq_zero.2 z)) fun m => by
    obtain ⟨d, hd, m⟩ := (mem_vars i).1 m
    exact mem_support_iff.1 hd (coeff_modMonomial_of_le _ (Finsupp.single_le_iff.2
      (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 m))))
  rw [← divMonomial_add_modMonomial_single P i, map_add, O.valuation.map_add_eq_of_lt_right (a ▸ small l h _), a]

theorem adjoinEqTop (z : u i ≠ 0) : AlgebraicIndependent k u := by
  refine algebraicIndependent_iff.2 fun P e => by_contra fun n => ?_
  obtain ⟨m, Q, q, rfl⟩ := WfDvdMonoid.max_power_factor' n (X_prime (i := i)).not_unit
  rw [map_mul, map_pow, aeval_X] at e
  have := mvPolynomialIdentity l h q
  rw [(mul_eq_zero.1 e).resolve_left (pow_ne_zero _ z), map_zero] at this
  exact zero_ne_one this

theorem mvPolynomialIffMatrix (z : u i ≠ 0) (δ : Derivation ℤ K K) (p : ∀ c, δ (algebraMap k K c) ∈ O) (q : ∀ j, δ (u j) ∈ O) (a : K)
    (m : a ∈ IntermediateField.adjoin k (range u)) (o : a ∈ O) : δ a ∈ O := by
  have d : ∀ P : MvPolynomial σ k, δ (aeval u P) ∈ O := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => rw [aeval_C]; exact p c
    | add p q a b => rw [map_add, map_add]; exact add_mem a b
    | mul_X r j a =>
      rw [map_mul, aeval_X, δ.leibniz]
      exact add_mem (mul_mem (evalMembership l h r) (q j)) (mul_mem (oMembership_3 l h j) a)
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff k u a).1 m
  clear m
  by_cases n : Q = 0
  · rw [n, map_zero, div_zero, map_zero]
    exact zero_mem O
  obtain ⟨m, Q, q, rfl⟩ := WfDvdMonoid.max_power_factor' n (X_prime (i := i)).not_unit
  clear n
  have v := mvPolynomialIdentity l h q
  have v0 : aeval u Q ≠ 0 := fun e => by
    rw [e, map_zero] at v
    exact zero_ne_one v
  induction m generalizing P with
  | zero =>
    have : (aeval u Q)⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, v, inv_one])
    rw [pow_zero, one_mul, δ.leibniz_div]
    exact mul_mem (pow_mem this 2) (sub_mem (mul_mem (evalMembership l h Q) (d P)) (mul_mem (evalMembership l h P) (d Q)))
  | succ m ih =>
    have w : aeval u (X i ^ (m + 1) * Q) ≠ 0 := by
      rw [map_mul, map_pow, aeval_X]
      exact mul_ne_zero (pow_ne_zero _ z) v0
    obtain ⟨P, rfl⟩ : X i ∣ P := by_contra fun n => by
      have a := mvPolynomialIdentity l h n
      rw [← div_mul_cancel₀ (aeval u P) w, map_mul, pow_succ', mul_assoc] at a
      rw [pow_succ', mul_assoc] at o
      exact (lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 o)) (small l h _)).ne a
    have e : aeval u (X i * P) / aeval u (X i ^ (m + 1) * Q) = aeval u P / aeval u (X i ^ m * Q) := by
      rw [pow_succ', mul_assoc, map_mul, map_mul (aeval u) (X i), aeval_X, mul_div_mul_left _ _ z]
    rw [e] at o ⊢
    exact ih P o
end one

section two
variable {k K σ ι : Type} [Field k] [Field K] [Algebra k K] {O : ValuationSubring K}

theorem finrankBound {u : σ → K} {i : σ} (f : ι → σ) (singleMembership : Function.Injective f) (fs : ∀ j ≠ i, j ∈ range f)
    (h : ∀ P : MvPolynomial ι k, P ≠ 0 → O.valuation (aeval (u ∘ f) P) = 1) (P : MvPolynomial σ k) (n : P ≠ 0)
    (v : i ∉ P.vars) : O.valuation (aeval u P) = 1 := by
  obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range P f singleMembership fun j m => fs j fun e => v (e ▸ m)
  rw [aeval_rename]
  exact h Q fun z => n (by rw [z, map_zero])

open IsLocalRing in
theorem valuationEqOne_14 [Algebra k O] [IsScalarTower k O K] (x : ι → O) :
    AlgebraicIndependent k (algebraMap O (ResidueField O) ∘ x) ↔
      ∀ P : MvPolynomial ι k, P ≠ 0 → O.valuation (aeval (algebraMap O K ∘ x) P) = 1 := by
  rw [algebraicIndependent_iff]
  refine forall_congr' fun P => ?_
  rw [aeval_algebraMap_apply, aeval_algebraMap_apply, ← not_imp_not]
  exact imp_congr Iff.rfl ((residue_ne_zero_iff_isUnit _).trans (O.valuation_eq_one_iff _))

theorem qIdentity_43 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (Q : MvPolynomial ι B)
    (h : ∀ α, Q.coeff α ∈ range f) : ∃ P, map f P = Q := by
  choose g hg using h
  refine ⟨∑ α ∈ Q.support, monomial α (g α), ?_⟩
  rw [map_sum]
  conv_rhs => rw [Q.as_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [map_monomial, hg]
end two

section three
open IsLocalRing
variable {k Ω R ι : Type} [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R]
  {O : ValuationSubring R} {valuationSubringRatFunc_4 : ValuationSubring Ω} [Algebra valuationSubringRatFunc_4 O] [IsScalarTower valuationSubringRatFunc_4 O R] [IsLocalHom (algebraMap valuationSubringRatFunc_4 O)]

theorem up (x : ι → O) (h : AlgebraicIndependent (ResidueField valuationSubringRatFunc_4) (algebraMap O (ResidueField O) ∘ x)) :
    AlgebraicIndependent Ω (algebraMap O R ∘ x) := by
  refine algebraicIndependent_iff.2 fun P e => by_contra fun n => ?_
  obtain ⟨a, ha, valuationBound⟩ := P.support.exists_max_image (fun α => valuationSubringRatFunc_4.valuation (P.coeff α)) (support_nonempty.2 n)
  have c := mem_support_iff.1 ha
  obtain ⟨Q, hQ⟩ := qIdentity_43 (algebraMap valuationSubringRatFunc_4 Ω) (C (P.coeff a)⁻¹ * P) fun α => by
    rw [coeff_C_mul]
    by_cases m : α ∈ P.support
    · obtain ⟨b, hb⟩ := (valuationSubringRatFunc_4.valuation_le_iff _ _).1 (valuationBound α m)
      exact ⟨b, by rw [← hb, mul_comm (b : Ω), inv_mul_cancel_left₀ c]; rfl⟩
    · exact ⟨0, by rw [notMem_support_iff.1 m, mul_zero, map_zero]⟩
  have q1Impl : Q.coeff a = 1 := Subtype.ext (by
    show algebraMap valuationSubringRatFunc_4 Ω _ = 1
    rw [← coeff_map, hQ, coeff_C_mul, inv_mul_cancel₀ c])
  have q0 : aeval x Q = 0 := Subtype.ext (by
    show algebraMap O R _ = 0
    rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap Ω, hQ, map_mul, e, mul_zero])
  have := algebraicIndependent_iff.1 h (map (algebraMap valuationSubringRatFunc_4 (ResidueField valuationSubringRatFunc_4)) Q) (by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, q0, map_zero])
  have := congrArg (fun P => P.coeff a) this
  simp only [coeff_map, q1Impl, map_one] at this
  exact one_ne_zero (this.trans (by simp))

theorem comapIffValuation_2 (a : valuationSubringRatFunc_4) : (algebraMap valuationSubringRatFunc_4 O a : R) = algebraMap Ω R a := (IsScalarTower.algebraMap_apply valuationSubringRatFunc_4 O R a).symm

theorem valuationIdentity_2 [IsDiscreteValuationRing O] (t : Ω) (ht : t ∉ valuationSubringRatFunc_4) : ∃ π : valuationSubringRatFunc_4, (π : Ω) ≠ 0 ∧ valuationSubringRatFunc_4.valuation π < 1 ∧
    O.valuation (algebraMap Ω R π) < 1 ∧ ∀ a, valuationSubringRatFunc_4.valuation a < 1 → valuationSubringRatFunc_4.valuation a ≤ valuationSubringRatFunc_4.valuation π := by
  have t0 : t ≠ 0 := fun e => ht (e ▸ zero_mem valuationSubringRatFunc_4)
  obtain ⟨π, ⟨p0, p1⟩, aevalEqZero⟩ := (InvImage.wf (algebraMap valuationSubringRatFunc_4 O) wellFounded_dvdNotUnit).has_min
    {x : valuationSubringRatFunc_4 | (x : Ω) ≠ 0 ∧ ¬IsUnit x} ⟨⟨t⁻¹, (valuationSubringRatFunc_4.mem_or_inv_mem t).resolve_left ht⟩, inv_ne_zero t0, fun e => by
      have := (valuationSubringRatFunc_4.valuation_eq_one_iff _).1 e
      rw [map_inv₀, inv_eq_one] at this
      exact ht ((valuationSubringRatFunc_4.valuation_le_one_iff _).1 this.le)⟩
  refine ⟨π, p0, (valuationSubringRatFunc_4.valuation_lt_one_iff π).1 p1, ?_, fun a ha => ?_⟩
  · rw [← comapIffValuation_2 (O := O)]
    exact (O.valuation_lt_one_iff _).1 fun e => p1 (IsUnit.of_map (algebraMap valuationSubringRatFunc_4 O) _ e)
  refine le_of_not_gt fun g => ?_
  have a0 : a ≠ 0 := fun e => by
    rw [e, map_zero] at g
    exact not_lt_zero g
  obtain ⟨c, hc⟩ := (valuationSubringRatFunc_4.valuation_le_iff _ _).1 g.le
  lift a to valuationSubringRatFunc_4 using (valuationSubringRatFunc_4.valuation_le_one_iff _).1 ha.le
  refine aevalEqZero a ⟨a0, (valuationSubringRatFunc_4.valuation_lt_one_iff a).2 ha⟩ ⟨fun e => a0 ?_, algebraMap valuationSubringRatFunc_4 O c, fun e => g.ne ?_, ?_⟩
  · have := comapIffValuation_2 (O := O) a
    rw [e] at this
    exact (map_eq_zero _).1 this.symm
  · rw [← hc, map_mul, (valuationSubringRatFunc_4.valuation_eq_one_iff c).1 (IsUnit.of_map (algebraMap valuationSubringRatFunc_4 O) _ e), one_mul]
  · rw [← map_mul, mul_comm]
    exact congrArg _ (Subtype.ext hc.symm)

open Cardinal in
theorem sMemEval [IsDiscreteValuationRing O] [Algebra k valuationSubringRatFunc_4] [IsScalarTower k valuationSubringRatFunc_4 Ω] [Algebra k O] [IsScalarTower k O R]
    [IsScalarTower k valuationSubringRatFunc_4 O] {τ κ : Type} [Fintype τ] [Fintype κ] {t : τ → Ω} {u : τ ⊕ κ → R} {i : τ ⊕ κ}
    (tt : IsTranscendenceBasis k t) (submoduleInProof_36 : IsTranscendenceBasis k u) (l : O.valuation (u i) < 1)
    (h : ∀ P : MvPolynomial (τ ⊕ κ) k, P ≠ 0 → i ∉ P.vars → O.valuation (aeval u P) = 1) (s : Ω) (hs : s ∉ valuationSubringRatFunc_4) :
    ∃ (u₀ : τ → Ω) (w : κ → R) (i₀ : τ), (IsTranscendenceBasis k (Sum.elim (algebraMap Ω R ∘ u₀) w) ∧
      O.valuation (algebraMap Ω R (u₀ i₀)) < 1 ∧ ∀ P : MvPolynomial (τ ⊕ κ) k, P ≠ 0 → .inl i₀ ∉ P.vars →
        O.valuation (aeval (Sum.elim (algebraMap Ω R ∘ u₀) w) P) = 1) ∧
      (IsTranscendenceBasis k u₀ ∧ valuationSubringRatFunc_4.valuation (u₀ i₀) < 1 ∧ ∀ P : MvPolynomial τ k, P ≠ 0 → i₀ ∉ P.vars →
        valuationSubringRatFunc_4.valuation (aeval u₀ P) = 1) ∧ (u₀ i₀ ≠ 0 ∧ valuationSubringRatFunc_4.valuation (u₀ i₀) < 1 ∧
          ∀ a, valuationSubringRatFunc_4.valuation a < 1 → valuationSubringRatFunc_4.valuation a ≤ valuationSubringRatFunc_4.valuation (u₀ i₀)) ∧ IsTranscendenceBasis Ω w := by
  classical
  obtain ⟨π, p0, p1, p2, p3Impl⟩ := valuationIdentity_2 (O := O) s hs
  obtain ⟨A, a, ta⟩ := exists_isTranscendenceBasis' k (ResidueField valuationSubringRatFunc_4)
  obtain ⟨B, b, tb⟩ := exists_isTranscendenceBasis' (ResidueField valuationSubringRatFunc_4) (ResidueField O)
  choose x hx using fun j => residue_surjective (a j)
  choose y hy using fun j => residue_surjective (b j)
  obtain rfl : algebraMap valuationSubringRatFunc_4 (ResidueField valuationSubringRatFunc_4) ∘ x = a := funext hx
  obtain rfl : algebraMap O (ResidueField O) ∘ y = b := funext hy
  have tendstoGtAtTop := (valuationEqOne_14 x).1 ta.1
  have r1 := (valuationEqOne_14 (k := k) (Sum.elim y (algebraMap valuationSubringRatFunc_4 O ∘ x))).1 (by
    convert ta.1.sumElim_comp tb.1 using 1
    funext j
    rcases j with j | j
    · rfl
    · exact (IsScalarTower.algebraMap_apply valuationSubringRatFunc_4 O (ResidueField O) (x j)).symm.trans
        (IsScalarTower.algebraMap_apply valuationSubringRatFunc_4 (ResidueField valuationSubringRatFunc_4) (ResidueField O) (x j)))
  let v : Option A → Ω := fun o => o.elim π (algebraMap valuationSubringRatFunc_4 Ω ∘ x)
  have lieLeNorm : AlgebraicIndependent k v := adjoinEqTop (O := valuationSubringRatFunc_4) (i := none) p1 (finrankBound some (Option.some_injective A)
    (fun j n => (Option.ne_none_iff_exists.1 n)) tendstoGtAtTop) p0
  have isIntegralZMod := up y tb.1
  have valuationEqOne_8 := (valuationEqOne_14 (k := k) fun j : {j // j ≠ i} => (⟨u j.1, oMembership_3 l h j.1⟩ : O)).2 fun P n => by
    have := h (rename Subtype.val P) (fun z => n (rename_injective _ Subtype.val_injective (z.trans (map_zero _).symm)))
      fun m => by
        obtain ⟨j, _, e⟩ := mem_vars_rename _ _ m
        exact j.2 e
    rwa [aeval_rename] at this
  have e1 : Algebra.trdeg Ω R = #κ := by
    have := trdeg_add_eq k Ω (A := R)
    rw [← tt.cardinalMk_eq_trdeg, ← submoduleInProof_36.cardinalMk_eq_trdeg, mk_sum, lift_id, lift_id] at this
    exact Cardinal.eq_of_add_eq_add_left this (lt_aleph0_of_finite τ)
  have c1 := lieLeNorm.cardinalMk_le_trdeg
  have c2 := isIntegralZMod.cardinalMk_le_trdeg
  have c3Impl := valuationEqOne_8.cardinalMk_le_trdeg
  rw [← tt.cardinalMk_eq_trdeg] at c1
  rw [e1] at c2
  rw [← trdeg_add_eq k (ResidueField valuationSubringRatFunc_4), ← ta.cardinalMk_eq_trdeg, ← tb.cardinalMk_eq_trdeg] at c3Impl
  have : Finite (Option A) := lt_aleph0_iff_finite.1 (c1.trans_lt (lt_aleph0_of_finite τ))
  have : Finite A := .of_injective _ (Option.some_injective A)
  have : Finite B := lt_aleph0_iff_finite.1 (c2.trans_lt (lt_aleph0_of_finite κ))
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  have ofNatCond := Fintype.card_congr (Equiv.optionSubtypeNe i)
  rw [Fintype.card_option, Fintype.card_sum] at ofNatCond
  rw [mk_fintype, mk_fintype, Nat.cast_le] at c1 c2
  rw [mk_fintype, mk_fintype, mk_fintype, ← Nat.cast_add, Nat.cast_le] at c3Impl
  have ofNatCond_2 : Fintype.card (Option A) = Fintype.card A + 1 := Fintype.card_option
  let α : τ ≃ Option A := Fintype.equivOfCardEq (by omega)
  let β : κ ≃ B := Fintype.equivOfCardEq (by omega)
  have t0 : IsTranscendenceBasis k (v ∘ α) :=
    (lieLeNorm.comp _ α.injective).isTranscendenceBasis_of_trdeg_le_of_finite tt.cardinalMk_eq_trdeg.ge
  have t1 : IsTranscendenceBasis Ω ((algebraMap O R ∘ y) ∘ β) :=
    (isIntegralZMod.comp _ β.injective).isTranscendenceBasis_of_trdeg_le_of_finite e1.le
  have e0 : (v ∘ α) (α.symm none) = π := congrArg v (α.apply_symm_apply none)
  have sj : ∀ j ≠ α.symm none, j ∈ range (α.symm ∘ some) := fun j n => by
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists.1 fun e => n (α.eq_symm_apply.2 e)
    exact ⟨c, α.symm_apply_eq.2 hc⟩
  refine ⟨v ∘ α, (algebraMap O R ∘ y) ∘ β, α.symm none, ⟨?_, e0 ▸ p2, ?_⟩, ⟨t0, e0 ▸ p1, ?_⟩, ?_, t1⟩
  · convert (t0.sumElim_comp t1).comp_equiv (Equiv.sumComm τ κ) using 1
    funext j
    rcases j with j | j <;> rfl
  · refine finrankBound (Sum.elim (Sum.inr ∘ β.symm) (Sum.inl ∘ α.symm ∘ some)) ?_ ?_ ?_
    · rintro (j | j) (j' | j') e <;> simpa using e
    · rintro (j | j) n
      · obtain ⟨c, hc⟩ := sj j fun e => n (congrArg _ e)
        exact ⟨.inr c, congrArg Sum.inl hc⟩
      · exact ⟨.inl (β j), congrArg Sum.inr (β.symm_apply_apply j)⟩
    · convert r1 using 6
      funext j
      rcases j with j | j
      · exact congrArg (algebraMap O R ∘ y) (β.apply_symm_apply j)
      · exact (congrArg (algebraMap Ω R ∘ v) (α.apply_symm_apply (some j))).trans (comapIffValuation_2 (O := O) (x j)).symm
  · refine finrankBound (α.symm ∘ some) (α.symm.injective.comp (Option.some_injective A)) sj ?_
    convert tendstoGtAtTop using 6
    funext j
    exact congrArg v (α.apply_symm_apply (some j))
  · rw [e0]
    exact ⟨p0, p1, p3Impl⟩
end three

theorem valuationBound_74 {k Ω R : Type} [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R]
    (O : ValuationSubring R) [IsDiscreteValuationRing O] {τ κ : Type} [Fintype τ] [Fintype κ] {t : τ → Ω} {u : τ ⊕ κ → R}
    {i : τ ⊕ κ} (tt : IsTranscendenceBasis k t) (submoduleInProof_36 : IsTranscendenceBasis k u) (l : O.valuation (u i) < 1)
    (h : ∀ P : MvPolynomial (τ ⊕ κ) k, P ≠ 0 → i ∉ P.vars → O.valuation (aeval u P) = 1) (s : Ω)
    (hs : algebraMap Ω R s ∉ O) (valuationSubringRatFunc_4 : ValuationSubring Ω) (e : valuationSubringRatFunc_4 = O.comap (algebraMap Ω R)) :
    ∃ (u₀ : τ → Ω) (w : κ → R) (i₀ : τ), (IsTranscendenceBasis k (Sum.elim (algebraMap Ω R ∘ u₀) w) ∧
      O.valuation (algebraMap Ω R (u₀ i₀)) < 1 ∧ ∀ P : MvPolynomial (τ ⊕ κ) k, P ≠ 0 → .inl i₀ ∉ P.vars →
        O.valuation (aeval (Sum.elim (algebraMap Ω R ∘ u₀) w) P) = 1) ∧
      (IsTranscendenceBasis k u₀ ∧ valuationSubringRatFunc_4.valuation (u₀ i₀) < 1 ∧ ∀ P : MvPolynomial τ k, P ≠ 0 → i₀ ∉ P.vars →
        valuationSubringRatFunc_4.valuation (aeval u₀ P) = 1) ∧ (u₀ i₀ ≠ 0 ∧ valuationSubringRatFunc_4.valuation (u₀ i₀) < 1 ∧
          ∀ a, valuationSubringRatFunc_4.valuation a < 1 → valuationSubringRatFunc_4.valuation a ≤ valuationSubringRatFunc_4.valuation (u₀ i₀)) ∧ IsTranscendenceBasis Ω w := by
  have m : ∀ a, a ∈ valuationSubringRatFunc_4 ↔ algebraMap Ω R a ∈ O := fun a => by rw [e, ValuationSubring.mem_comap]
  let _ : Algebra valuationSubringRatFunc_4 O := (((algebraMap Ω R).comp valuationSubringRatFunc_4.subtype).codRestrict O fun a => (m a).1 a.2).toAlgebra
  have : IsScalarTower valuationSubringRatFunc_4 O R := .of_algebraMap_eq fun _ => rfl
  have : IsLocalHom (algebraMap valuationSubringRatFunc_4 O) := ⟨fun a arithmeticActionDistBound => by
    have v : O.valuation (algebraMap Ω R a) = 1 := (O.valuation_eq_one_iff _).1 arithmeticActionDistBound
    have a0 : (a : Ω) ≠ 0 := fun z => by
      rw [z, map_zero, map_zero] at v
      exact zero_ne_one v
    exact IsUnit.of_mul_eq_one ⟨(a : Ω)⁻¹, (m _).2 ((O.valuation_le_one_iff _).1 (by rw [map_inv₀, map_inv₀, v, inv_one]))⟩
      (Subtype.ext (mul_inv_cancel₀ a0))⟩
  let _ : Algebra k O := ((algebraMap k R).codRestrict O (algebraMapMemO h)).toAlgebra
  have : IsScalarTower k O R := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra k valuationSubringRatFunc_4 := ((algebraMap k Ω).codRestrict valuationSubringRatFunc_4 fun c => (m _).2 (by
    rw [← IsScalarTower.algebraMap_apply]
    exact algebraMapMemO h c)).toAlgebra
  have : IsScalarTower k valuationSubringRatFunc_4 Ω := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k valuationSubringRatFunc_4 O := .of_algebraMap_eq fun c => Subtype.ext (IsScalarTower.algebraMap_apply k Ω R c)
  exact sMemEval tt submoduleInProof_36 l h s fun q => hs ((m s).1 q)

end UniformBounds.UnreachableTacticUnusedTacticTheory
