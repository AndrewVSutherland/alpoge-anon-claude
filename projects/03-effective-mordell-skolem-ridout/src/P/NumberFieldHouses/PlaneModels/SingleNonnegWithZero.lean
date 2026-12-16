module
public import P.NumberFieldHouses.PlaneModels.ValuationIdentityEqAlgebraMap

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace AlgebraicFunctionFields.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

theorem degreeBoundInProof_2 {D E : Dv k F} (hD : D ≤ E) : D.degree - canonicalHeights_2 D ≤ E.degree - canonicalHeights_2 E := by
  have := canonicalHeightsBound_2 E (sub_nonneg.2 hD)
  rw [sub_sub_cancel, map_sub] at this
  omega

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem submoduleSubsetSpanMem_7 (f : F) : natDegreeBound k f ∈ submoduleInProof_244 k F := Submodule.subset_span ⟨f, rfl⟩

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem yMembership_8 {D : Dv k F} (hD : 0 < canonicalHeights_2 D) : ∃ f ∈ pImpl D, f ≠ 0 :=
  (pImpl D).exists_mem_ne_zero_of_ne_bot fun e => by
    rw [canonicalHeights_2, e, finrank_bot] at hD
    exact hD.false

theorem degreeEqCanonicalHeights {D : Dv k F} (hD : 0 < canonicalHeights_2 D) :
    ∃ A : Dv k F, A.degree = 0 ∧ 0 ≤ D + A ∧ ∀ E, canonicalHeights_2 (E + A) = canonicalHeights_2 E := by
  obtain ⟨f, f1, pairIdentity⟩ := yMembership_8 hD
  exact ⟨natDegreeBound k f, pderivLeTotalDegree f, add_comm D _ ▸ (addIff_4 pairIdentity).1 f1, canonicalHeightsIdentity_5 (submoduleSubsetSpanMem_7 f)⟩

theorem valueNonneg_168 (f : F) : ∃ E : Dv k F, 0 ≤ E ∧ f ∈ pImpl E := by
  rcases eq_or_ne f 0 with rfl | pairIdentity
  · exact ⟨0, le_rfl, zero_mem _⟩
  exact ⟨-natDegreeBound k f ⊔ 0, le_sup_right, withZeroExpLeExpLe le_sup_left ((addIff_4 pairIdentity).2 (by simp))⟩

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem powMembership_31 {H : Dv k F} {t : F} (hH : t ∈ pImpl H) (i : ℕ) : t ^ i ∈ pImpl (i • H) := by
  induction i with
  | zero => exact withZeroIff.2 fun v => by simp
  | succ i ih =>
    rw [pow_succ, succ_nsmul]
    exact mulMemAdd_2 ih hH

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem linearIndependentGtPow_18 {t : F} (h : Transcendental k t) : LinearIndependent k fun i : ℕ => t ^ i := by
  have := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval t).toLinearMap (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 h))
  simpa [Function.comp_def, Polynomial.aeval_monomial] using this

theorem degreeLeM {t : F} (h : Transcendental k t) :
    ∃ M : ℤ, ∀ n : ℕ, (n • (natDegreeBound k t)⁻).degree - canonicalHeights_2 (n • (natDegreeBound k t)⁻) ≤ M := by
  have := finiteDimensionalInProof h
  have t0 : t ≠ 0 := fun c => h (c ▸ isAlgebraic_zero)
  have hH : t ∈ pImpl (natDegreeBound k t)⁻ := (addIff_4 t0).2 (by
    rw [← eq_add_of_sub_eq (posPart_sub_negPart (natDegreeBound k t))]
    exact posPart_nonneg _)
  have hd := degreeEqFinrank h
  have H0 := negPart_nonneg (natDegreeBound k t)
  generalize (natDegreeBound k t)⁻ = H at hH hd H0
  let e := finBasis k⟮t⟯ F
  choose E subalgebraInProof_4 E1Impl using fun j => valueNonneg_168 (k := k) (e j)
  have s0 : 0 ≤ ∑ j, E j := Finset.sum_nonneg fun j _ => subalgebraInProof_4 j
  refine ⟨(∑ j, E j).degree, fun n => (degreeBoundInProof_2 (le_add_of_nonneg_right s0)).trans ?_⟩
  have l2Impl : LinearIndependent k fun i : Fin n => AdjoinSimple.gen k t ^ i.val :=
    .of_comp k⟮t⟯.val.toLinearMap ((linearIndependentGtPow_18 h).comp _ Fin.val_injective)
  have expLeNorm := linearIndependent_smul l2Impl e.linearIndependent
  have m : ∀ q : Fin n × Fin (finrank k⟮t⟯ F),
      AdjoinSimple.gen k t ^ q.1.val • e q.2 ∈ pImpl (n • H + ∑ j, E j) := fun q =>
    mulMemAdd_2 (withZeroExpLeExpLe (nsmul_le_nsmul_left H0 q.1.2.le) (powMembership_31 hH _))
      (withZeroExpLeExpLe (Finset.single_le_sum (fun j _ => subalgebraInProof_4 j) (Finset.mem_univ _)) (E1Impl q.2))
  have logLeMul := (LinearIndependent.of_comp (v := fun q => (⟨_, m q⟩ : pImpl _)) (pImpl _).subtype
    expLeNorm).fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at logLeMul
  rw [map_add, map_nsmul, hd, nsmul_eq_mul, canonicalHeights_2]
  have : (n : ℤ) * finrank k⟮t⟯ F ≤ finrank k (pImpl (n • H + ∑ j, E j)) := by exact_mod_cast logLeMul
  omega

theorem degreeLeM_2 : ∃ M : ℤ, ∀ D : Dv k F, D.degree - canonicalHeights_2 D ≤ M := by
  obtain ⟨t, h, _⟩ := submoduleInProof_4.ex (k := k) (F := F)
  obtain ⟨M, hM⟩ := degreeLeM h
  have hd := degreeEqFinrank h
  generalize (natDegreeBound k t)⁻ = H at hM hd
  refine ⟨M, fun D => (degreeBoundInProof_2 (le_sup_left (b := 0))).trans ?_⟩
  let n := (M + (D ⊔ 0).degree + 1).toNat
  have h1 := hM n
  have h2 := canonicalHeightsBound_2 (n • H) (le_sup_right : 0 ≤ D ⊔ 0)
  have h3 : (n : ℤ) ≤ (n • H).degree := by
    rw [map_nsmul, hd, nsmul_eq_mul]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast finrank_pos)
  obtain ⟨A, a1, a2, a3⟩ := degreeEqCanonicalHeights (D := n • H - D ⊔ 0) (by omega)
  have h4 := degreeBoundInProof_2 (D := D ⊔ 0 - A) (E := n • H) (by
    rw [← sub_nonneg]; convert a2 using 1; abel)
  rw [← a3, sub_add_cancel, map_sub, a1] at h4
  omega

theorem existsGenus : ∃ g, GenusImpl k F g := by
  obtain ⟨M, hM⟩ := degreeLeM_2 (k := k) (F := F)
  obtain ⟨_, ⟨D₀, rfl⟩, h⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ D : Dv k F, D.degree - canonicalHeights_2 D = z) ⟨M, by rintro _ ⟨D, rfl⟩; exact hM D⟩
    ⟨_, 0, rfl⟩
  replace h := fun D : Dv k F => h _ ⟨D, rfl⟩
  have mvPolynomialInProof := h 0
  have k1Impl := canonicalHeightsLeDegree (k := k) (F := F) (D := 0) (by simp)
  rw [map_zero] at mvPolynomialInProof k1Impl
  refine ⟨(D₀.degree - canonicalHeights_2 D₀ + 1).toNat, D₀.degree + (D₀.degree - canonicalHeights_2 D₀ + 1), fun D hD => ?_⟩
  have k2Impl := h (D - D₀)
  rw [map_sub] at k2Impl
  obtain ⟨A, a1, a2, a3⟩ := degreeEqCanonicalHeights (D := D - D₀) (by omega)
  have k3 := degreeBoundInProof_2 (D := D₀) (E := D + A) (by rw [← sub_nonneg]; convert a2 using 1; abel)
  have k4 := h D
  rw [a3, map_add, a1] at k3
  omega

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem withZeroBound_2 {P : valuationSubringInProof k F} {f : F} {n : ℤ} (h : P.1 f < WithZero.exp n) :
    P.1 f ≤ WithZero.exp (n - 1) := by
  rcases eq_or_ne (P.1 f) 0 with z | z
  · rw [z]; exact zero_le
  rw [← WithZero.exp_log z, WithZero.exp_lt_exp] at h
  rw [← WithZero.exp_log z, WithZero.exp_le_exp]
  omega

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem withZeroIdentity_2 {D : Dv k F} {P : valuationSubringInProof k F} {f : F} (h : f ∈ pImpl D) (h' : f ∉ pImpl (D - mvPolynomialEqAeval P)) :
    P.1 f = WithZero.exp (D P) := by
  by_contra c
  refine h' (withZeroIff.2 fun v => ?_)
  rcases eq_or_ne v P with rfl | e
  · rw [Finsupp.sub_apply, Finsupp.single_eq_same]
    exact withZeroBound_2 (lt_of_le_of_ne (withZeroIff.1 h v) c)
  · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne e, sub_zero]
    exact withZeroIff.1 h v

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem fNotMemSub {D : Dv k F} {P : valuationSubringInProof k F} {f : F} (h : P.1 f = WithZero.exp (D P)) :
    f ∉ pImpl (D - mvPolynomialEqAeval P) := fun c => by
  have := withZeroIff.1 c P
  rw [h, WithZero.exp_le_exp, Finsupp.sub_apply, Finsupp.single_eq_same] at this
  omega

omit [submoduleInProof_4 k F] in
theorem withZeroIdentity_4 {A : Dv k F} {W : Submodule k F} (hW : W ≤ pImpl A) (S : Finset (valuationSubringInProof k F))
    (h : ∀ P ∈ S, ¬ W ≤ pImpl (A - mvPolynomialEqAeval P)) : ∃ f ∈ W, ∀ P ∈ S, P.1 f = WithZero.exp (A P) := by
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun P : S => (pImpl (A - mvPolynomialEqAeval P.1)).comap W.subtype) fun P e => h P P.2 fun x hx =>
      e.ge (Submodule.mem_top (x := (⟨x, hx⟩ : W)))
  exact ⟨x, x.2, fun P hP => withZeroIdentity_2 (hW x.2) (hx ⟨P, hP⟩)⟩

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem valuationIdentityIdentity_10 {P : valuationSubringInProof k F} {f : F} {n : ℤ} (h : P.1 f = WithZero.exp n) : P.valuationIdentity f = -n := by
  rw [valuationSubringInProof.valuationIdentity, h, WithZero.log_exp]

theorem genusGenus : GenusImpl k F (genusImpl k F) := by
  rw [genusImpl, dif_pos existsGenus]
  exact existsGenus.choose_spec

theorem GenusImpl.eq {g : ℕ} (h : GenusImpl k F g) : g = genusImpl k F := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := genusGenus (k := k) (F := F)
  obtain ⟨P⟩ := (instInfiniteValuationSubring (k := k) (F := F)).nonempty
  have a := hN (Finsupp.single P (max N N')) (by simp)
  have b := hN' (Finsupp.single P (max N N')) (by simp)
  omega

theorem degreeLeGenus (D : Dv k F) : D.degree + 1 ≤ (canonicalHeights_2 D : ℤ) + genusImpl k F := by
  obtain ⟨N, hN⟩ := genusGenus (k := k) (F := F)
  obtain ⟨P⟩ := (instInfiniteValuationSubring (k := k) (F := F)).nonempty
  have a := hN (D + Finsupp.single P ((N - D.degree).toNat : ℤ)) (by
    rw [map_add, Finsupp.degree_single]; omega)
  have b := degreeBoundInProof_2 (D := D) (E := D + Finsupp.single P ((N - D.degree).toNat : ℤ))
    (le_add_of_nonneg_right (Finsupp.single_nonneg.2 (by omega)))
  omega

theorem canonicalHeightsEqDegree_2 {D E : Dv k F} (h : D ≤ E) (hD : (canonicalHeights_2 D : ℤ) + genusImpl k F = D.degree + 1) :
    (canonicalHeights_2 E : ℤ) + genusImpl k F = E.degree + 1 := by
  have := degreeBoundInProof_2 h
  have := degreeLeGenus E
  omega

theorem starIdentity {A : Dv k F} (L : Submodule k F) (hL : L ≤ pImpl A)
    (hb : ∀ P : valuationSubringInProof k F, ∃ s ∈ L, P.1 s = WithZero.exp (A P)) :
    ∃ a ∈ L, ∃ b ∈ L, ∀ P : valuationSubringInProof k F, P.1 a = WithZero.exp (A P) ∨ P.1 b = WithZero.exp (A P) := by
  obtain ⟨P₀⟩ := (instInfiniteValuationSubring (k := k) (F := F)).nonempty
  obtain ⟨s, hs, hi⟩ := hb P₀
  have s0 : s ≠ 0 := fun c => by simpa [c] using hi.symm
  obtain ⟨b, b₁, b₂⟩ := withZeroIdentity_4 hL (A + natDegreeBound k s).support fun P _ c =>
    (hb P).elim fun j hj => fNotMemSub hj.2 (c hj.1)
  refine ⟨s, hs, b, b₁, fun P => ?_⟩
  by_cases c : P ∈ (A + natDegreeBound k s).support
  · exact .inr (b₂ P c)
  · rw [Finsupp.notMem_support_iff, Finsupp.add_apply, valuationIdentityIdentity_3] at c
    exact .inl (by rw [P.subtypeIdentity s0, show -P.valuationIdentity s = A P by omega])

theorem degreeEqWithZero : ∃ N : ℕ, (∀ D : Dv k F, (N : ℤ) ≤ D.degree →
    (canonicalHeights_2 D : ℤ) + genusImpl k F = D.degree + 1) ∧ ∀ A : Dv k F, (N : ℤ) ≤ A.degree →
      ∀ P : valuationSubringInProof k F, ∃ s ∈ pImpl A, P.1 s = WithZero.exp (A P) := by
  obtain ⟨N, hN⟩ := genusGenus (k := k) (F := F)
  refine ⟨(N + 1).toNat, fun D h => hN D (by omega), fun A h P => ?_⟩
  have b := hN A (by omega)
  have b' := hN (A - mvPolynomialEqAeval P) (by rw [map_sub, Finsupp.degree_single]; omega)
  rw [map_sub, Finsupp.degree_single] at b'
  obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.1 fun c : pImpl A ≤ pImpl (A - mvPolynomialEqAeval P) => by
    have a : canonicalHeights_2 _ ≤ canonicalHeights_2 _ := Submodule.finrank_mono c
    omega
  exact ⟨s, s1, withZeroIdentity_2 s1 s2⟩

theorem aevalDistinct_4 (o : valuationSubringInProof k F) (f : F) : ∃ (n : ℕ) (a b : F), a ∈ pImpl (n • mvPolynomialEqAeval o) ∧
    b ∈ pImpl (n • mvPolynomialEqAeval o) ∧ b ≠ 0 ∧ f = a / b := by
  obtain ⟨E, subalgebraInProof_4, hE⟩ := valueNonneg_168 (k := k) f
  let n := (E.degree + genusImpl k F).toNat
  have r := degreeLeGenus (n • mvPolynomialEqAeval o - E)
  rw [map_sub, map_nsmul, Finsupp.degree_single, nsmul_eq_mul, mul_one] at r
  obtain ⟨b, hb, b0Impl⟩ := yMembership_8 (D := n • mvPolynomialEqAeval o - E) (by omega)
  refine ⟨n, f * b, b, ?_, withZeroExpLeExpLe (sub_le_self _ subalgebraInProof_4) hb, b0Impl, (mul_div_cancel_right₀ f b0Impl).symm⟩
  simpa using mulMemAdd_2 hE hb

theorem genusEqZero {t : F} (ht : k⟮t⟯ = ⊤) : genusImpl k F = 0 := by
  obtain ⟨e, e1, e2⟩ := valuationIdentityEqAlgebraMap ht
  obtain ⟨N, hN⟩ := genusGenus (k := k) (F := F)
  have tr : Transcendental k t := transcendentalIffRange.2 (by
    rintro ⟨a, rfl⟩
    rw [valuationSubringInProof.algebraMapEqZero] at e1
    omega)
  have t0 : t ≠ 0 := fun c => tr (c ▸ isAlgebraic_zero)
  have hH : t ∈ pImpl (mvPolynomialEqAeval (e none)) := (addIff_4 t0).2 (by
    have := e2 0
    rw [map_zero, sub_zero] at this
    rw [this, sub_add_cancel]
    exact Finsupp.single_nonneg.2 zero_le_one)
  have m : ∀ i : Fin (N.toNat + 1), t ^ i.1 ∈ pImpl (N.toNat • mvPolynomialEqAeval (e none)) := fun i =>
    withZeroExpLeExpLe (nsmul_le_nsmul_left (Finsupp.single_nonneg.2 zero_le_one) (Nat.le_of_lt_succ i.2))
      (powMembership_31 hH _)
  have l := (LinearIndependent.of_comp (v := fun i => (⟨_, m i⟩ : pImpl _)) (pImpl _).subtype
    ((linearIndependentGtPow_18 tr).comp _ Fin.val_injective)).fintype_card_le_finrank
  have d : (N.toNat • mvPolynomialEqAeval (e none)).degree = N.toNat := by simp
  have := hN (N.toNat • mvPolynomialEqAeval (e none)) (by omega)
  rw [Fintype.card_fin] at l
  rw [canonicalHeights_2] at this
  omega

end AlgebraicFunctionFields.V

end
