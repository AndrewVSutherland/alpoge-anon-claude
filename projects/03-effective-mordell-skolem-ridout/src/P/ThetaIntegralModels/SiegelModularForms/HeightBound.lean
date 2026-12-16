module
public import P.ThetaIntegralModels.SiegelModularForms.AddGtExp
public import P.ThetaIntegralModels.GenericSmoothness.TrdegBound
public import P.ThetaIntegralModels.KrullDimension.ArithmeticAbelianHeightsCondition2
public import P.ThetaIntegralModels.ThetaConstants.MatrixPos
public import P.ThetaIntegralModels.SiegelModularForms.JEqTop
public import P.ThetaIntegralModels.SiegelModularForms.InfG

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

section Dimension

private theorem ringKrullDimBound (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.IsIntegral R A] : ringKrullDim A ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono (fun P : PrimeSpectrum A => (⟨P.asIdeal.under R, inferInstance⟩ : PrimeSpectrum R))
    fun _ _ hPQ => Ideal.IsIntegral.under_lt_under (R := R) hPQ

private theorem ringKrullDimBound_4 (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.IsIntegral R A] (h : Function.Injective (algebraMap R A)) :
    ringKrullDim R ≤ ringKrullDim A := by
  refine iSup_le fun l => ?_
  obtain ⟨Q, -, hQ, hQl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := A) l.head.asIdeal ⊥
    (Ideal.comap_bot_le_of_injective _ h)
  have : Q.LiesOver l.head.asIdeal := ⟨hQl.symm⟩
  obtain ⟨L, hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
  rw [← hlen]
  exact Order.LTSeries.length_le_krullDim L

private theorem ringKrullDimLeM (k A : Type) [Field k] [CommRing A] [Nontrivial A] [Algebra k A]
    [Algebra.FiniteType k A] {m : ℕ} (h : Algebra.trdeg k A ≤ m) : ringKrullDim A ≤ m := by
  obtain ⟨s, φ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := φ.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have hs : s ≤ m := by
    have hx := (MvPolynomial.algebraicIndependent_X (Fin s) k).map' hinj
    have := hx.cardinalMk_le_trdeg.trans h
    simpa using this
  calc ringKrullDim A ≤ ringKrullDim (MvPolynomial (Fin s) k) := ringKrullDimBound _ _
    _ = s := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
    _ ≤ m := by exact_mod_cast hs

private theorem withBotLeRingKrullDim_3 (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] {m : ℕ} (h : (m : Cardinal) ≤ Algebra.trdeg k A) :
    (m : WithBot ℕ∞) ≤ ringKrullDim A := by
  obtain ⟨s, φ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := φ.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have : FaithfulSMul (MvPolynomial (Fin s) k) A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have htrImpl := trdeg_add_eq (R := k) (S := MvPolynomial (Fin s) k) (A := A)
  rw [trdeg_eq_zero (R := MvPolynomial (Fin s) k) (A := A), add_zero, MvPolynomial.trdeg_of_isDomain] at htrImpl
  have hs : m ≤ s := by
    have := h.trans htrImpl.ge
    simpa using this
  calc (m : WithBot ℕ∞) ≤ s := by exact_mod_cast hs
    _ = ringKrullDim (MvPolynomial (Fin s) k) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
    _ ≤ ringKrullDim A := ringKrullDimBound_4  _ _ hinj

end Dimension

section Jacobian

variable {k L H ι : Type*} [Field k] [CommRing L] [CommRing H] [Algebra k L] [Algebra L H]
  [Algebra k H] [IsScalarTower k L H]

private theorem mvPolynomialIdentity_9 [Fintype ι] (D : Derivation L H H) (x : ι → H) (p : MvPolynomial ι k) :
    D (aeval x p) = ∑ i, aeval x (pderiv i p) * D (x i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, IsScalarTower.algebraMap_apply k L H, Derivation.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, aeval_X]
    simp only [Derivation.leibniz, map_mul, map_add, pderiv_X, aeval_X, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.mul_sum]
    simp only [apply_ite (aeval x), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring_nf

private theorem algebraicIndependent_26 [CharZero k] [IsDomain H] [Fintype ι] [DecidableEq ι]
    (x : ι → H) (d : ι → Derivation L H H) (hdetImpl : (Matrix.of fun s t => d t (x s)).det ≠ 0) :
    AlgebraicIndependent k x := by
  rw [algebraicIndependent_iff_injective_aeval]
  refine (RingHom.injective_iff_ker_eq_bot (aeval (R := k) x).toRingHom).mpr ?_
  by_contra hNeInProof
  have hstab : ∀ i, ∀ p ∈ RingHom.ker (aeval (R := k) x).toRingHom,
      pderiv i p ∈ RingHom.ker (aeval (R := k) x).toRingHom := by
    intro i p hp
    rw [RingHom.mem_ker] at hp ⊢
    change aeval x p = 0 at hp
    change aeval x (pderiv i p) = 0
    set J : Matrix ι ι H := Matrix.of fun s t => d t (x s) with hJImpl
    set v : ι → H := fun s => aeval x (pderiv s p) with hvImpl
    have hSubmoduleIdentity_5 : Matrix.vecMul v J = 0 := by
      funext t
      have h := mvPolynomialIdentity_9 (d t) x p
      rw [hp, map_zero] at h
      simp only [Matrix.vecMul, dotProduct, hJImpl, Matrix.of_apply, Pi.zero_apply, hvImpl]
      exact h.symm
    have h2 : J.det • v = 0 := by
      have h3 := congrArg (fun w => Matrix.vecMul w J.adjugate) hSubmoduleIdentity_5
      simp only [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.zero_vecMul] at h3
      rwa [Matrix.vecMul_smul, Matrix.vecMul_one] at h3
    have h4 := congrFun h2 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at h4
    exact h4.resolve_left hdetImpl
  have h1 := (Ideal.eq_top_iff_one _).mp (AwayLocalizationTheory.jEqTop _ hstab hNeInProof)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

end Jacobian

section SubgroupCoreConditionCondition

variable {g : ℕ}

private theorem subalgebraOpens_51 (d : ℕ) : MatrixOpensCondition d (0 : subalgebraOpens g) :=
  ⟨0, fun x => by simp⟩

private theorem subalgebraOpens_47 : MatrixOpensCondition 0 (1 : subalgebraOpens g) := by
  simpa using algebraMapSubalgebraOpens_2 (g := g) 1

private theorem subalgebraOpensSucc {d : ℕ} {F : subalgebraOpens g} (hF : MatrixOpensCondition d F) (n : ℕ) :
    MatrixOpensCondition (n * d) (F ^ n) := by
  induction n with
  | zero => simpa using subalgebraOpens_47 (g := g)
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hF

private theorem finsuppWeight_29 {σ : Type*} {w : σ → ℕ} {v : σ → subalgebraOpens g}
    (hvImpl : ∀ s, MatrixOpensCondition (w s) (v s)) (u : σ →₀ ℕ) (c : ℚ) :
    MatrixOpensCondition (Finsupp.weight w u) (aeval v (monomial u c)) := by
  classical
  rw [aeval_monomial, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum]
  have h : MatrixOpensCondition (∑ i ∈ u.support, u i • w i) (∏ i ∈ u.support, v i ^ u i) := by
    induction u.support using Finset.induction_on with
    | empty => simpa using subalgebraOpens_47 (g := g)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact (subalgebraOpensSucc (hvImpl a) (u a)).mul ih
  have hc : MatrixOpensCondition 0 (algebraMap ℚ (subalgebraOpens g) c) := by
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (subalgebraOpens g)]
    exact algebraMapSubalgebraOpens_2 _
  simpa using hc.mul h

private theorem aevalInProof_59 {σ : Type*} {w : σ → ℕ} {v : σ → subalgebraOpens g}
    (hvImpl : ∀ s, MatrixOpensCondition (w s) (v s)) {p : MvPolynomial σ ℚ} {m : ℕ}
    (hp : p.IsWeightedHomogeneous w m) : MatrixOpensCondition m (aeval v p) := by
  classical
  rw [p.as_sum, map_sum]
  refine Finset.sum_induction _ (MatrixOpensCondition m) (fun _ _ h₁ h₂ => h₁.add h₂)
    (subalgebraOpens_51 m) ?_
  intro u hu
  rw [← hp (mem_support_iff.mp hu)]
  exact finsuppWeight_29 hvImpl u _

private theorem supportEqP_2 {σ : Type*} (w : σ → ℕ) (p : MvPolynomial σ ℚ) :
    ∑ m ∈ p.support.image (Finsupp.weight w), weightedHomogeneousComponent w m p = p := by
  classical
  have hsub : (Function.support fun m => weightedHomogeneousComponent w m p) ⊆
      ((p.support.image (Finsupp.weight w) : Finset ℕ) : Set ℕ) := by
    intro m hm
    by_contra hmt
    exact hm (weightedHomogeneousComponent_eq_zero' m p fun d hd hdm =>
      hmt (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, hdm⟩)))
  rw [← finsum_eq_sum_of_support_subset _ hsub, finsum_weightedHomogeneousComponent]

private theorem aevalEqZero_129 {σ : Type*} {w : σ → ℕ}
    {v : σ → subalgebraOpens g} (hvImpl : ∀ s, MatrixOpensCondition (w s) (v s)) {p : MvPolynomial σ ℚ}
    (hp : aeval v p = 0) (m : ℕ) : aeval v (weightedHomogeneousComponent w m p) = 0 := by
  classical
  set s := p.support.image (Finsupp.weight w)
  by_cases hm : m ∈ s
  · have h0 : ∑ k ∈ s, aeval v (weightedHomogeneousComponent w k p) = 0 := by
      rw [← map_sum, supportEqP_2, hp]
    exact MatrixOpensCondition.valueEqZero_56
      (fun k _ => aevalInProof_59 hvImpl (weightedHomogeneousComponent_isWeightedHomogeneous k p))
      h0 m hm
  · rw [weightedHomogeneousComponent_eq_zero' m p fun d hd hdm =>
      hm (Finset.mem_image.mpr ⟨d, hd, hdm⟩), map_zero]

end SubgroupCoreConditionCondition

section Degenerate

variable {g' M : ℕ}

private theorem elimAevalElim (s : EquivPermCarrier_3 (g' + 1) M) (j : Fin (g' + 1))
    (o : Option (CharZeroDerivationRankGermData (g' + 1) M)) :
    MatrixOpensCondition (elimInProof_79 (g' + 1) M o) (aevalElim_6 M j (aevalElim_8 s (X o))) := by
  cases o with
  | none =>
    simpa [aevalElim_8, aevalElim_6, elimInProof_79] using algebraMapSubalgebraOpens_2 (g := g') (expInProof_7 M)
  | some a =>
    have h1 : MatrixOpensCondition 0 (algebraMap ℂ (subalgebraOpens g') (expInProof_7 M) ^ (s.2 a : ℕ)) := by
      rw [← map_pow]
      exact algebraMapSubalgebraOpens_2 _
    have h2 : MatrixOpensCondition 1 (if ((s.1 a).1 j : ℕ) = 0 then expInProof_5 M ((s.1 a).erase j) else 0) := by
      split_ifs
      · exact expInProof_23 M _
      · exact subalgebraOpens_51 1
    simpa [aevalElim_8, aevalElim_6, elimInProof_79] using h1.mul h2

private theorem aevalElimEqZero_4 (s : EquivPermCarrier_3 (g' + 1) M) (j : Fin (g' + 1))
    {r : MvPolynomialCarrier_5 (g' + 1) M} (hr : aevalElim_6 M j (aevalElim_8 s r) = 0) (m : ℕ) :
    aevalElim_6 M j (aevalElim_8 s (weightedHomogeneousComponent (elimInProof_79 (g' + 1) M) m r)) = 0 := by
  have hφ := MvPolynomial.aeval_unique ((aevalElim_6 M j).comp (aevalElim_8 s))
  have hr' : ((aevalElim_6 M j).comp (aevalElim_8 s)) r = 0 := hr
  rw [hφ] at hr'
  have := aevalEqZero_129
    (fun o => elimAevalElim s j o) hr' m
  change ((aevalElim_6 M j).comp (aevalElim_8 s)) _ = 0
  rw [hφ]
  exact this

private theorem aevalElimIdentity_7 (j : Fin (g' + 1)) :
    aevalElim_6 M j = (aevalElim_7 g' M).comp (aeval fun o : Option (CharZeroDerivationRankGermData (g' + 1) M) =>
      o.elim (X none) fun a => if (a.1 j : ℕ) = 0 then X (some (a.erase j)) else 0) := by
  refine MvPolynomial.algHom_ext fun o => ?_
  cases o with
  | none => simp [aevalElim_6, aevalElim_7]
  | some a =>
    by_cases h : (a.1 j : ℕ) = 0 <;> simp [aevalElim_6, aevalElim_7, h]

private theorem aevalElimMembership_2 (j : Fin (g' + 1)) (r : MvPolynomialCarrier_5 (g' + 1) M) :
    aevalElim_6 M j r ∈ subalgebraSubalgebraOpens g' M := by
  rw [aevalElimIdentity_7]
  exact aevalElimMembership M _

end Degenerate

private theorem cardEqAdd_16 (g : ℕ) : Fintype.card (arithmeticAbelianHeights g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private theorem cardIdentity_167 (g' : ℕ) :
    Fintype.card (arithmeticAbelianHeights_4 (g' + 1)) = Fintype.card (arithmeticAbelianHeights_4 g') + (g' + 1) := by
  simp only [Fintype.card_option, cardEqAdd_16]
  have h : (g' + 1) * (g' + 1 + 1) = g' * (g' + 1) + (g' + 1) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ two_pos]
  ring

private theorem subalgebraOpensNeZero_3 {g M : ℕ} {c : ℝ} (hL : FactorialConditionCondition g c M) :
    ∃ f : Frame g M, subalgebraOpens_3 M f ≠ 0 := by
  obtain ⟨K, -, hJImpl⟩ := matrixPos_4 g hL.matrixPosDef_2
  obtain ⟨C, hC, hMulEqMulLeMulOfNonnegRight⟩ := hJImpl M hL.aIdentity hL.factorialCondition
  obtain ⟨t, ht⟩ := siegelMatrix (g := g)
  obtain ⟨Γ, hΓ⟩ := hL.infInProof_2 le_rfl (matrixInProof_117 t) ht
  have hpos := (mul_pos hC (Real.exp_pos _)).trans_le (hMulEqMulLeMulOfNonnegRight _ hΓ)
  obtain ⟨f, hf⟩ : ∃ f, genFinsuppMembership M (Γ.act (matrixInProof_117 t)) f ≠ 0 := by
    by_contra! h0
    have h0Impl : genFinsuppMembership M (Γ.act (matrixInProof_117 t)) = 0 := funext h0
    rw [h0Impl, norm_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hx1⟩ := matrixIdentity_48 hΓ.1 1
  refine ⟨f, fun h0 => hf ?_⟩
  have h := subalgebraOpensEqMatrix M f x
  rw [h0, hx, hx1, one_pow, one_mul] at h
  exact h.symm

private theorem algebraicIndependentGtExp_2 {g M : ℕ} (f : Frame g M) (hf : subalgebraOpens_3 M f ≠ 0) :
    AlgebraicIndependent ℚ fun t => expInProof_5 M (f t) := by
  classical
  refine algebraicIndependent_26 (L := ℂ) _
    (fun t => MatrixConditionSubmonoidSingleData.subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1)) fun h0 => hf ?_
  have h1 : MatrixConditionSubmonoidSingleData.subalgebraInProof_12.matrixDependent (fun t => expInProof_5 M (f t)) = 0 := by
    rw [MatrixConditionSubmonoidSingleData.subalgebraInProof_12.matrixDependent]
    convert h0
  simp [subalgebraOpens_3, subalgebraOpens_5, h1]

private theorem heightBound_30 (hB : SubringCarrier.IsDomainFiniteTypeCondition_4) {g' M : ℕ} (hg' : 1 ≤ g')
    (hradImpl : ∀ r : EquivPermCarrier_3 (g' + 1) M → Fin (g' + 1) → MvPolynomialCarrier_5 (g' + 1) M,
        (∀ s j, ∃ d, (r s j).IsWeightedHomogeneous (elimInProof_79 (g' + 1) M) d) →
        (∀ s j, aevalElim_6 M j (aevalElim_8 s (r s j)) = 0) →
        (⟨aevalElim_7 (g' + 1) M (∏ s, ∏ j, r s j), aevalElimMembership M _⟩ : subalgebraSubalgebraOpens (g' + 1) M) ∈
          (Ideal.span (Set.range fun σ : {σ : CharZeroDerivationRankGermData (g' + 1) 2 → CharZeroDerivationRankGermData (g' + 1) M //
            ArithmeticAbelianHeightsCondition_9 σ} => expInProof_16 M σ.1)).radical)
    (htrImpl : TrdegCardCondition (g' + 1) M) (ringKrullDimInProof : TrdegCardCondition g' M)
    (f : Frame (g' + 1) M) (hf : subalgebraOpens_3 M f ≠ 0) (P : GenRootAlgebraMapWeightedData (g' + 1) M)
    (Q : Ideal P.ring) (hQ : Q.IsPrime)
    (hMap_298 : ∀ σ, ArithmeticAbelianHeightsCondition_9 σ → ∀ x : P.ring,
      (x : FractionRingSubalgebraOpensCarrier (g' + 1)) = algebraMap (subalgebraOpens (g' + 1)) (FractionRingSubalgebraOpensCarrier (g' + 1)) (expInProof_16 M σ).1 →
        x ∈ Q) :
    2 ≤ Q.height := by
  classical
  set ι := IsScalarTower.toAlgHom ℚ (subalgebraOpens (g' + 1)) (FractionRingSubalgebraOpensCarrier (g' + 1)) with hι
  have hmodImpl : ∀ F ∈ subalgebraSubalgebraOpens (g' + 1) M, ι F ∈ P.ring := fun F hF =>
    P.hAdjoinBound (Subalgebra.mem_map.mpr ⟨F, hF, rfl⟩)
  let Θ : MvPolynomialCarrier_5 (g' + 1) M →ₐ[ℚ] P.ring :=
    (ι.comp (aevalElim_7 (g' + 1) M)).codRestrict P.ring fun r => hmodImpl _ (aevalElimMembership M r)
  let S : Subalgebra ℚ P.ring := Θ.range
  let ExpIdentityCarrier : MvPolynomialCarrier_5 (g' + 1) M →ₐ[ℚ] S := Θ.rangeRestrict
  have hSBound_11 : Function.Surjective ExpIdentityCarrier := Θ.rangeRestrict_surjective
  have hRingKrullDim : ∀ a : CharZeroDerivationRankGermData (g' + 1) M, algebraMapExp M a ∈ P.ring := fun a =>
    Algebra.subset_adjoin ⟨Sum.inl a, rfl⟩
  let θ' : CharZeroDerivationRankGermData (g' + 1) M → P.ring := fun a => ⟨algebraMapExp M a, hRingKrullDim a⟩
  have hAlgebraMapEqIntermediateField : ∀ a, θ' a ∈ S := fun a =>
    ⟨X (some a), Subtype.ext (by simp [Θ, θ', aevalElim_7, algebraMapExp, ι])⟩
  have : Algebra.FiniteType ℚ P.ring := Algebra.FiniteType.adjoin_of_finite (Set.finite_range P.cardCarrier)
  have : Algebra.FiniteType ℚ S := Algebra.FiniteType.of_surjective ExpIdentityCarrier hSBound_11
  have hMvPolynomial_31 : ∀ p : MvPolynomial (CharZeroDerivationRankGermData (g' + 1) M) ℤ,
      eval₂Hom (Int.castRingHom P.ring) θ' p ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C n => simp
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p a hp => simpa using mul_mem hp (hAlgebraMapEqIntermediateField a)
  let φ : MvPolynomial (CharZeroDerivationRankGermData (g' + 1) M) ℤ →+* S :=
    (eval₂Hom (Int.castRingHom P.ring) θ').codRestrict S hMvPolynomial_31
  have hφ : P.ring.val.toRingHom.comp ((algebraMap S P.ring).comp φ) =
      eval₂Hom (Int.castRingHom (FractionRingSubalgebraOpensCarrier (g' + 1))) (algebraMapExp M) :=
    MvPolynomial.ringHom_ext (fun n => by simp [φ]) (fun a => by simp [φ, θ'])
  have : Algebra.IsIntegral S P.ring := by
    refine ⟨fun x => ?_⟩
    obtain ⟨y, hy⟩ := x
    change y ∈ Algebra.adjoin ℚ (Set.range P.cardCarrier) at hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      cases i with
      | inl a => exact isIntegral_algebraMap (x := (⟨θ' a, hAlgebraMapEqIntermediateField a⟩ : S))
      | inr e =>
        obtain ⟨q, hq, hq0Impl⟩ := P.integral e
        refine ⟨q.map φ, hq.map φ, ?_⟩
        rw [Polynomial.eval₂_map]
        apply Subtype.val_injective
        have h := Polynomial.hom_eval₂ q ((algebraMap S P.ring).comp φ) P.ring.val.toRingHom
          ⟨P.cardCarrier (Sum.inr e), Algebra.subset_adjoin ⟨Sum.inr e, rfl⟩⟩
        rw [hφ] at h
        exact h.trans hq0Impl
    | algebraMap q => exact isIntegral_algebraMap (x := algebraMap ℚ S q)
    | add a b ha hb iha ihb => exact iha.add ihb
    | mul a b ha hb iha ihb => exact iha.mul ihb
  have hind : AlgebraicIndependent ℚ fun t => ExpIdentityCarrier (X (some (f t))) := by
    have h := (algebraicIndependentGtExp_2 f hf).map' (f := ι) (IsFractionRing.injective _ _)
    refine AlgebraicIndependent.of_comp (P.ring.val.comp S.val) ?_
    convert h using 1
    funext t
    change ι (aevalElim_7 (g' + 1) M (X (some (f t)))) = ι (expInProof_5 M (f t))
    simp [aevalElim_7]
  have hlowImpl : (Fintype.card (arithmeticAbelianHeights_4 (g' + 1)) : WithBot ℕ∞) ≤ ringKrullDim S := by
    refine withBotLeRingKrullDim_3 ℚ S ?_
    simpa using hind.cardinalMk_le_trdeg
  have hupImpl : ringKrullDim S ≤ Fintype.card (arithmeticAbelianHeights_4 (g' + 1)) :=
    ringKrullDimLeM ℚ S
      ((trdeg_le_of_injective S.val Subtype.val_injective).trans (P.trdegLeCard htrImpl))
  have := hQ
  have key : ∃ (s : EquivPermCarrier_3 (g' + 1) M) (j : Fin (g' + 1)),
      ∀ r, aevalElim_6 M j (aevalElim_8 s r) = 0 → Θ r ∈ Q := by
    by_contra hcon
    push Not at hcon
    have hhom : ∀ s j, ∃ r : MvPolynomialCarrier_5 (g' + 1) M, (∃ d, r.IsWeightedHomogeneous (elimInProof_79 (g' + 1) M) d) ∧
        aevalElim_6 M j (aevalElim_8 s r) = 0 ∧ Θ r ∉ Q := by
      intro s j
      obtain ⟨r, hr0, hLeTransIdentity_23⟩ := hcon s j
      by_contra! hallImpl
      apply hLeTransIdentity_23
      rw [← supportEqP_2 (elimInProof_79 (g' + 1) M) r, map_sum]
      exact Ideal.sum_mem _ fun m _ =>
        hallImpl _ ⟨m, weightedHomogeneousComponent_isWeightedHomogeneous m r⟩
          (aevalElimEqZero_4 s j hr0 m)
    choose r hrh hr0 hLeTransIdentity_23 using hhom
    obtain ⟨n, hn⟩ := hradImpl r hrh hr0
    let ψ : subalgebraSubalgebraOpens (g' + 1) M →ₐ[ℚ] P.ring :=
      (ι.comp (subalgebraSubalgebraOpens (g' + 1) M).val).codRestrict P.ring fun F => hmodImpl _ F.2
    have hspanImpl : Ideal.span (Set.range fun σ : {σ : CharZeroDerivationRankGermData (g' + 1) 2 → CharZeroDerivationRankGermData (g' + 1) M //
        ArithmeticAbelianHeightsCondition_9 σ} => expInProof_16 M σ.1) ≤ Q.comap ψ := by
      rw [Ideal.span_le]
      rintro _ ⟨σ, rfl⟩
      exact hMap_298 σ.1 σ.2 _ rfl
    have hpowImpl := hspanImpl hn
    rw [Ideal.mem_comap, map_pow] at hpowImpl
    have hprodImpl := hQ.mem_of_pow_mem n hpowImpl
    have heq : ψ ⟨aevalElim_7 (g' + 1) M (∏ s, ∏ j, r s j), aevalElimMembership M _⟩ =
        ∏ s, ∏ j, Θ (r s j) := by
      change Θ (∏ s, ∏ j, r s j) = _
      simp only [map_prod]
    rw [heq] at hprodImpl
    obtain ⟨s, -, hs⟩ := Ideal.IsPrime.prod_mem_iff.mp hprodImpl
    obtain ⟨j, -, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp hs
    exact hLeTransIdentity_23 s j hj
  obtain ⟨s, j, hsj⟩ := key
  let Ψ := (aevalElim_6 M j).comp (aevalElim_8 s)
  let I : Ideal S := (RingHom.ker Ψ).map ExpIdentityCarrier
  have hIQ : I.map (algebraMap S P.ring) ≤ Q := by
    change ((RingHom.ker Ψ).map ExpIdentityCarrier).map (algebraMap S P.ring) ≤ Q
    rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro r hr
    exact hsj r hr
  have hquot : ringKrullDim (S ⧸ I) ≤ ringKrullDim (MvPolynomialCarrier_5 (g' + 1) M ⧸ RingHom.ker Ψ) :=
    ringKrullDim_le_of_surjective
      (Ideal.Quotient.lift (RingHom.ker Ψ) ((Ideal.Quotient.mk I).comp ExpIdentityCarrier.toRingHom)
        fun r hr => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr))
      (Ideal.Quotient.lift_surjective_of_surjective (I := RingHom.ker Ψ) _
        (Ideal.Quotient.mk_surjective.comp hSBound_11))
  have hIdealEqBy_18 : ∀ q : MvPolynomialCarrier_5 (g' + 1) M ⧸ RingHom.ker Ψ, Ideal.kerLiftAlg Ψ q ∈ subalgebraSubalgebraOpens g' M := by
    intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact aevalElimMembership_2 j _
  let toAffinePoint_50 := (Ideal.kerLiftAlg Ψ).codRestrict (subalgebraSubalgebraOpens g' M) hIdealEqBy_18
  have hMulLeLam : Function.Injective toAffinePoint_50 := fun a b h =>
    Ideal.kerLiftAlg_injective Ψ (congrArg Subtype.val h)
  have : Nontrivial (MvPolynomialCarrier_5 (g' + 1) M ⧸ RingHom.ker Ψ) := RingHom.domain_nontrivial toAffinePoint_50.toRingHom
  have hRingKrullDimIdentity_2 : ringKrullDim (MvPolynomialCarrier_5 (g' + 1) M ⧸ RingHom.ker Ψ) ≤ Fintype.card (arithmeticAbelianHeights_4 g') :=
    ringKrullDimLeM ℚ _ ((trdeg_le_of_injective toAffinePoint_50 hMulLeLam).trans ringKrullDimInProof)
  have hcard := cardIdentity_167 g'
  have hdim : ringKrullDim (S ⧸ I) + 2 ≤ ringKrullDim S := by
    calc ringKrullDim (S ⧸ I) + 2 ≤ (Fintype.card (arithmeticAbelianHeights_4 g') : WithBot ℕ∞) + 2 := by
          gcongr
          exact hquot.trans hRingKrullDimIdentity_2
      _ ≤ Fintype.card (arithmeticAbelianHeights_4 (g' + 1)) := by
          rw [hcard]
          norm_cast
          omega
      _ ≤ ringKrullDim S := hlowImpl
  have hI : I ≠ ⊥ := by
    intro hI0
    have h1 : ringKrullDim (S ⧸ I) = ringKrullDim S := by
      rw [hI0]
      exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot S)
    have h2 : ringKrullDim S = Fintype.card (arithmeticAbelianHeights_4 (g' + 1)) := le_antisymm hupImpl hlowImpl
    rw [h1, h2] at hdim
    norm_cast at hdim
    omega
  exact hB ℚ S P.ring I Subtype.val_injective hI hdim Q hQ hIQ

theorem GenRootAlgebraMapWeightedData.heightBound_13 (hB : SubringCarrier.IsDomainFiniteTypeCondition_4) {g M : ℕ} {c : ℝ}
    (hg : 2 ≤ g) (hL : FactorialConditionCondition g c M) (hF : ∀ g' ≤ g, ArithmeticAbelianHeightsCondition_25 g' M) :
    ∀ (P : GenRootAlgebraMapWeightedData g M) (Q : Ideal P.ring), Q.IsPrime →
      (∀ σ, ArithmeticAbelianHeightsCondition_9 σ → ∀ x : P.ring,
        (x : FractionRingSubalgebraOpensCarrier g) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_16 M σ).1 → x ∈ Q) →
      2 ≤ Q.height := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  intro P Q hQ hMap_298
  obtain ⟨f, rEqZero⟩ := subalgebraOpensNeZero_3 hL
  exact heightBound_30 hB (by omega) (addGtExp (by omega) hL hF)
    (hF (g' + 1) le_rfl).2.1 (hF g' (by omega)).2.1 f rEqZero P Q hQ hMap_298

theorem GenRootAlgebraMapWeightedData.heightBound_18 (hB : SubringCarrier.IsDomainFiniteTypeCondition_4) (hr : ArithmeticAbelianHeightsCondition_7) (hf : ArithmeticAbelianHeightsCondition_20)
    {g : ℕ} (hg : 2 ≤ g) : ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ∀ (P : GenRootAlgebraMapWeightedData g M)
      (Q : Ideal P.ring), Q.IsPrime →
        (∀ σ, ArithmeticAbelianHeightsCondition_9 σ → ∀ x : P.ring,
          (x : FractionRingSubalgebraOpensCarrier g) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_16 M σ).1 → x ∈ Q) →
        2 ≤ Q.height := by
  obtain ⟨c, M₁, hM₁⟩ := existsRangeMemRange hr g
  choose N hN using hf
  refine ⟨max M₁ ((Finset.range (g + 1)).sup N), fun M hM hOneBound_23 h4 => ?_⟩
  refine GenRootAlgebraMapWeightedData.heightBound_13 hB hg (hM₁ M (le_of_max_le_left hOneBound_23) hM h4)
    fun g' hg' => hN g' M hM ?_ h4
  exact (Finset.le_sup (Finset.mem_range.mpr (by omega))).trans (le_of_max_le_right hOneBound_23)

end Arithmetic.AbelianHeights
