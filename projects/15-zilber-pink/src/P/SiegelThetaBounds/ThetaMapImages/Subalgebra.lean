import P.SiegelThetaBounds.ThetaMapImages.ValuationValuationSubring
import P.SiegelThetaBounds.ThetaCharacteristics.HomExtOfCompEq
import P.SiegelThetaBounds.IntegralClosureBounds.Star
import P.PureShimuraVarieties.AdelicGaloisAction.Cardinal

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.MonicScaleRootsIffCoeffScaleRootsTheory
open MvPolynomial SiegelModularVarieties.IntegralClosureBounds.hMap_9 SiegelModularVarieties.GaloisOrbitLemmas.PbImpl
open SiegelModularVarieties.IntegralClosureBounds hiding PbImpl mvPolynomialInProof_87 mvPolynomialIdentity_57 mvPolynomialMemA
variable {σ τ L : Type} [Field L] [CharZero L] {T : σ → L}

theorem existsMatrix_12 (f : MvPolynomial τ ℤ) : ∃ Y, matrixInProof_9 f Y := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨a.natAbs, (submoduleInProof_10.C a).mono (Nat.zero_le _) (by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast Nat.lt_two_pow_self.le)⟩
  | add f g a b =>
    obtain ⟨x, a⟩ := a
    obtain ⟨y, b⟩ := b
    exact ⟨x + y + 1, ((matrixInProof_46 a (Nat.le_add_right x y)).add (matrixInProof_46 b (Nat.le_add_left y x))).mono (Nat.le_succ _)
      (by rw [pow_succ]; linarith)⟩
  | mul_X f i a => exact a.elim fun x a => ⟨_, matrixInProof_99 a (matrixMvPolynomial_2 i)⟩
theorem natDegreeScaleRoots {p : Polynomial (MvPolynomial τ ℤ)} {Y Y' : ℕ} (h : MonicNatDegreeCondition_2 p Y) (l : Y ≤ Y') : MonicNatDegreeCondition_2 p Y' :=
  ⟨h.1, h.2.1.trans l, fun k => matrixInProof_46 (h.2.2 k) l⟩
theorem evalEqZero_16 {ι : Type} [Fintype ι] {a : ι → L} (h : ∀ i, a i ∈ subringInProof_15 T) : ∃ p Y, MonicNatDegreeCondition_2 p Y ∧ ∀ i, p.eval₂ (mvPolynomialInProof_8 T) (a i) = 0 := by
  choose q q1Impl q2Impl using fun i => subringIffIsIntegralElem.1 (h i)
  choose Y hY using fun k => existsMatrix_12 ((∏ i, q i).coeff k)
  refine ⟨∏ i, q i, (∏ i, q i).natDegree + (∏ i, q i).support.sup Y, ⟨Polynomial.monic_prod_of_monic _ _ fun i _ => q1Impl i,
    Nat.le_add_right _ _, fun k => ?_⟩, fun i => ?_⟩
  · by_cases e : k ∈ (∏ i, q i).support
    · exact matrixInProof_46 (hY k) ((Finset.le_sup e).trans (Nat.le_add_left _ _))
    · rw [Polynomial.notMem_support_iff.1 e]
      simpa using matrixMvPolynomial_8 (τ := σ) (Nat.zero_le _)
  · rw [Polynomial.eval₂_finset_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (q2Impl i)
theorem mvPolynomialEqMul_8 (f : MvPolynomial σ ℚ) : ∃ M : ℕ, 0 < M ∧ ∃ g : MvPolynomial σ ℤ, map (Int.castRingHom ℚ) g = M * f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨a.den, a.pos, C a.num, by rw [map_C, ← map_natCast (C : ℚ →+* _), ← map_mul, Rat.den_mul_eq_num]; rfl⟩
  | add f g a b =>
    obtain ⟨x, x0, u, a⟩ := a
    obtain ⟨y, y0Impl, w, b⟩ := b
    exact ⟨x * y, mul_pos x0 y0Impl, y * u + x * w, by simp only [map_add, map_mul, map_natCast, a, b]; push_cast; ring⟩
  | mul_X f i a => exact a.imp fun M a => a.imp_right fun ⟨g, a⟩ => ⟨g * X i, by rw [map_mul, a, map_X, mul_assoc]⟩
theorem mvPolynomialEqAeval_48 (g : MvPolynomial σ ℤ) : mvPolynomialInProof_87 T (map (Int.castRingHom ℚ) g) = aeval T g :=
  RingHom.congr_fun (ringHom_ext' (f := (mvPolynomialInProof_87 T).comp (map (Int.castRingHom ℚ))) (g := mvPolynomialInProof_8 T) (RingHom.ext_int _ _)
    fun i => by simp [mvPolynomialInProof_8]) g
theorem mulPos_2 {ι : Type} (s : Finset ι) (A : Subring L) {a : ι → L} (h : ∀ i, ∃ M : ℕ, 0 < M ∧ M * a i ∈ A) :
    ∃ M : ℕ, 0 < M ∧ ∀ i ∈ s, M * a i ∈ A := by
  choose M M0 h using h
  refine ⟨∏ i ∈ s, M i, Finset.prod_pos fun i _ => M0 i, fun i hi => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem M hi
  rw [e, Nat.cast_mul, mul_right_comm]
  exact mul_mem (h i) (natCast_mem _ c)
theorem mvPolynomialPos_2 (f : MvPolynomial σ ℚ) : ∃ M : ℕ, 0 < M ∧ M * mvPolynomialInProof_87 T f ∈ (mvPolynomialInProof_8 T).range :=
  (mvPolynomialEqMul_8 f).imp fun M h => h.imp_right fun ⟨g, e⟩ => ⟨g, ((mvPolynomialEqAeval_48 g).symm.trans (by rw [e, map_mul, map_natCast]))⟩
theorem subringPos_2 {a : L} (h : a ∈ subringInProof_12 T) : ∃ M : ℕ, 0 < M ∧ M * a ∈ subringInProof_15 T := by
  obtain ⟨p, hp, e⟩ := mvPolynomialIff_7.1 h
  obtain ⟨M, M0, hM⟩ := mulPos_2 (Finset.range p.natDegree) _ fun k => mvPolynomialPos_2 (T := T) (p.coeff k)
  refine ⟨M, M0, aMembership_12 (p := (p.map (mvPolynomialInProof_87 T)).scaleRoots M) ((Polynomial.monic_scaleRoots_iff _).2 (hp.map _)) (fun k => ?_)
    (by rw [Polynomial.scaleRoots_eval_mul, Polynomial.eval_map, e, mul_zero])⟩
  rw [Polynomial.coeff_scaleRoots, hp.natDegree_map, Polynomial.coeff_map]
  rcases lt_trichotomy k p.natDegree with l | rfl | l
  · obtain ⟨g, hg⟩ := hM k (Finset.mem_range.2 l)
    rw [← Nat.sub_add_cancel (Nat.sub_pos_of_lt l), pow_succ, mul_comm, mul_assoc, ← hg]
    exact mul_mem (pow_mem (natCast_mem _ M) _) (aevalMemAdjoin _ (subringMembership_6 T) g)
  · simpa [hp] using one_mem _
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt l, map_zero, zero_mul]; exact zero_mem _
theorem supIdentity [Fintype σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {t : σ → F}
    (ht : AlgebraicIndependent ℚ t) : ∃ j : L →+* F, ∀ i, j (T i) = t i := by
  obtain ⟨φ, h⟩ := (submoduleInProof_66.canonicalHeights_2 σ L T hT F).1 t
  obtain ⟨j, e⟩ := intermediateFieldEqAlgebraMap hT φ (by rwa [_root_.funext h])
  exact ⟨j, fun i => (e _ (aMembershipSubringMembershipMem T i)).trans (h i)⟩
theorem aIdentity_48 {a b : ℂ} (ha : IsIntegral ℤ a) (h : Polynomial.aeval b (minpoly ℤ a) = 0) : ∃ s : ℂ ≃+* ℂ, s b = a := by
  have i : IsIntegral ℚ a := ha.tower_top
  have := IntermediateField.adjoin.finiteDimensional i
  have r : Polynomial.aeval b (minpoly ℚ (IntermediateField.adjoin.powerBasis i).gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ha, Polynomial.aeval_map_algebraMap, h]
  obtain ⟨s, hs⟩ := (SiegelModularVarieties.F.cardinalInProof (IntermediateField.adjoin ℚ {a}).toSubfield
    (Module.finBasis ℚ (IntermediateField.adjoin ℚ {a})).equivFun.injective.countable).1
      ((IntermediateField.adjoin.powerBasis i).lift b r).toRingHom
  exact ⟨s.symm, s.symm_apply_eq.2 ((hs (IntermediateField.adjoin.powerBasis i).gen).trans (PowerBasis.lift_gen _ b r)).symm⟩

structure subalgebraInProof_8 (κ : Type) where
  n : ℕ
  K : Type
  [singleMembership : Field K]
  [zeroLocusGt : CharZero K]
  [ac : IsAlgClosed K]
  j : K →+* ℂ
  x : Fin n → K
  ξ : κ → K
  M : ℕ
  bas : IsTranscendenceBasis ℚ x
  pos : 0 < M
  int : ∀ i, M * ξ i ∈ subringInProof_15 x
  mNePolynomial : ∀ i, M * x i ∈ (mvPolynomialInProof_8 ξ).range
attribute [instance] subalgebraInProof_8.singleMembership subalgebraInProof_8.zeroLocusGt subalgebraInProof_8.ac

theorem ringHomEqP {κ : Type} [Fintype κ] (P : Ideal (MvPolynomial κ ℚ)) [P.IsPrime] : ∃ G : subalgebraInProof_8 κ, RingHom.ker (mvPolynomialInProof_87 G.ξ) = P := by
  obtain ⟨n, g, g1, g2⟩ := exists_integral_inj_algHom_of_fg ℚ (MvPolynomial κ ℚ ⧸ P)
  obtain ⟨K, _, _, _, x, hx⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (x : Fin n → K),
      IsTranscendenceBasis ℚ x := by
    obtain ⟨K, _, a, _, x, hx⟩ := nMembership_2 ℚ n
    have := algebraRat.charZero K
    exact ⟨K, _, this, ‹_›, x, by convert hx using 1; exact Subsingleton.elim _ _⟩
  obtain ⟨ψ, hψ⟩ := submoduleInProof_66.existsLetIToAlgebra _ _ K g.toRingHom (mvPolynomialInProof_87 x) g2 g1 hx.1
  have inj := injectiveInProof_94 g2 ψ (hψ ▸ hx.1)
  obtain ⟨t, ht⟩ := (SiegelModularVarieties.F.cardinalInProof ⊥ (Cardinal.mk_le_aleph0_iff.1 (Subfield.closure_empty (K := ℂ) ▸
    (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))).2 n
  obtain ⟨j, -⟩ := supIdentity hx (ht.restrictScalars (R := ℚ) (algebraMap ℚ _).injective)
  have e : mvPolynomialInProof_87 (fun i => ψ (Ideal.Quotient.mk P (X i))) = ψ.comp (Ideal.Quotient.mk P) := hom_ext_of_comp_eq fun i => mvPolynomialIdentity_55 i
  obtain ⟨M, M0, hM⟩ := mulPos_2 Finset.univ _ fun i => subringPos_2 (T := x) (a := ψ (Ideal.Quotient.mk P (X i)))
    (mvPolynomialIff_7.2 (hψ ▸ isIntegralElemInProof ψ (g2 _)))
  obtain ⟨M', M1Impl, hM'⟩ := mulPos_2 (a := x) Finset.univ (mvPolynomialInProof_8 fun i => ψ (Ideal.Quotient.mk P (X i))).range fun i => by
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (g (X i))
    have : mvPolynomialInProof_87 (fun i => ψ (Ideal.Quotient.mk P (X i))) f = x i := by
      rw [e, RingHom.comp_apply, hf, ← mvPolynomialIdentity_55 (T := x) i, ← hψ]; rfl
    exact this ▸ mvPolynomialPos_2 f
  refine ⟨⟨n, K, j, x, fun i => ψ (Ideal.Quotient.mk P (X i)), M * M', hx, mul_pos M0 M1Impl, fun i => ?_, fun i => ?_⟩, ?_⟩
  · rw [Nat.cast_mul, mul_right_comm]; exact mul_mem (hM i (Finset.mem_univ i)) (natCast_mem _ _)
  · rw [Nat.cast_mul, mul_assoc]; exact mul_mem (natCast_mem _ _) (hM' i (Finset.mem_univ i))
  · show RingHom.ker (mvPolynomialInProof_87 fun i => ψ (Ideal.Quotient.mk P (X i))) = P
    rw [e, RingHom.ker_comp_of_injective _ inj, Ideal.mk_ker]

theorem subalgebraInProof_8.aMembership {κ : Type} (G : subalgebraInProof_8 κ) (i : κ) : G.ξ i ∈ subringInProof_12 G.x := aMembership_10 G.pos (aMembership_6 (G.int i))
theorem subalgebraInProof_8.mvPolynomialEqAeval {κ : Type} (G : subalgebraInProof_8 κ) {s : κ → ℂ} (h : RingHom.ker (mvPolynomialInProof_87 G.ξ) ≤ RingHom.ker (mvPolynomialInProof_87 s)) :
    ∃ p : subringInProof_12 G.x →+* ℂ, ∀ i, val p (G.ξ i) = s i := by
  obtain ⟨p, hp⟩ := submoduleInProof_66.ext _ (subringInProof_12 G.x) ℂ ((mvPolynomialInProof_87 G.ξ).codRestrict _ (mvPolynomialMemA _ G.aMembership (subringMembership_4 _))) (mvPolynomialInProof_87 s) (fun a =>
    isIntegralElemInProof_4 (i := (subringInProof_12 G.x).subtype) Subtype.val_injective ((isIntegralIffPolynomial (mvPolynomialInProof_87 G.ξ)).2 fun O hO => by
      have q : ∀ q : ℚ, (q : G.K) ∈ O := fun q => mvPolynomialEqQ_2 (T := G.ξ) q ▸ hO _
      refine aMemO_2.1 a.2 O (fun i => ?_) q
      obtain ⟨f, hf⟩ := G.mNePolynomial i
      have := mul_mem (q (G.M : ℚ)⁻¹) (hf ▸ aevalMemAdjoin O (fun i => mvPolynomialIdentity_55 (T := G.ξ) i ▸ hO _) f : (G.M : G.K) * G.x i ∈ O)
      rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 G.pos.ne')] at this))
    fun f hf => h (congrArg Subtype.val hf)
  exact ⟨p, fun i => by
    rw [valInProof p (G.aMembership i), ← mvPolynomialIdentity_55 (T := s) i, ← hp]; exact congrArg p (Subtype.ext (mvPolynomialIdentity_55 i).symm)⟩

theorem mvPolynomialEqRange (mvPolynomialMemP : CardAlgebraicIndependentCondition) {κ : Type} [Fintype κ] {ζ : ℂ} (hζ : IsIntegral ℤ ζ) (o : κ) (𝒮 : Set (κ → ℂ)) (hMem_30 : ∀ s ∈ 𝒮, s o = ζ)
    (h : subalgebraInProof_8 κ → MvPolynomial κ ℤ) (h0 : ∀ G, aeval G.ξ (h G) ≠ 0) : ∃ ℒ : Set (subalgebraInProof_8 κ), ℒ.Finite ∧
    (∀ G ∈ ℒ, G.j (G.ξ o) = ζ ∧ ∀ f : MvPolynomial κ ℤ, (∀ s ∈ 𝒮, aeval s f = 0) → aeval G.ξ f = 0) ∧
    ∀ s ∈ 𝒮, ∃ G ∈ ℒ, aeval s (h G) ≠ 0 ∧ ∃ p : subringInProof_12 G.x →+* ℂ, ∀ i, val p (G.ξ i) = s i := by
  have key : ∀ P : Ideal (MvPolynomial κ ℚ), ∃ (f : MvPolynomial κ ℤ) (G : subalgebraInProof_8 κ), P.IsPrime → map (Int.castRingHom ℚ) f ∉ P ∧
      ((∀ s ∈ 𝒮, aeval s f = 0) ∨ f = h G ∧ RingHom.ker (mvPolynomialInProof_87 G.ξ) = P ∧ G.j (G.ξ o) = ζ ∧
        ∀ f : MvPolynomial κ ℤ, (∀ s ∈ 𝒮, aeval s f = 0) → aeval G.ξ f = 0) := fun P => by
    by_cases hP : P.IsPrime
    swap
    · exact ⟨0, (ringHomEqP ⊥).choose, fun a => (hP a).elim⟩
    obtain ⟨G, rfl⟩ := ringHomEqP P
    by_cases! a : ∀ f : MvPolynomial κ ℤ, (∀ s ∈ 𝒮, aeval s f = 0) → aeval G.ξ f = 0
    · obtain ⟨s, hs⟩ := aIdentity_48 hζ (b := G.j (G.ξ o)) (by
        have := a (Polynomial.aeval (X o) (minpoly ℤ ζ)) fun s b => by
          rw [← Polynomial.aeval_algHom_apply, aeval_X, hMem_30 s b, minpoly.aeval]
        rw [← Polynomial.aeval_algHom_apply, aeval_X] at this
        exact (Polynomial.aeval_algHom_apply G.j.toIntAlgHom _ _).trans ((congrArg _ this).trans (map_zero _)))
      let G' : subalgebraInProof_8 κ := {G with j := s.toRingHom.comp G.j}
      exact ⟨h G', G', fun _ => ⟨fun e => h0 G' ((mvPolynomialEqAeval_48 _).symm.trans e), .inr ⟨rfl, rfl, hs, a⟩⟩⟩
    · obtain ⟨f, a, b⟩ := a
      exact ⟨f, G, fun _ => ⟨fun e => b ((mvPolynomialEqAeval_48 _).symm.trans e), .inl a⟩⟩
  choose f G key using key
  obtain ⟨t, t1, t2⟩ := mvPolynomialMemP _ (fun P => map (Int.castRingHom ℚ) (f P)) fun P a => (key P a).1
  refine ⟨G '' {P ∈ t | ¬ ∀ s ∈ 𝒮, aeval s (f P) = 0}, (t.finite_toSet.sep _).image _, ?_, fun s a => ?_⟩
  · rintro _ ⟨P, ⟨a, b⟩, rfl⟩
    exact ((key P (t1 P a)).2.resolve_left b).2.2
  obtain ⟨P, b, c, d⟩ := t2 _ (RingHom.ker_isPrime (mvPolynomialInProof_87 s))
  replace d : aeval s (f P) ≠ 0 := fun e => d ((mvPolynomialEqAeval_48 _).trans e)
  obtain ⟨e1, e2, -⟩ := (key P (t1 P b)).2.resolve_left fun e => d (e s a)
  exact ⟨_, ⟨P, ⟨b, fun e => d (e s a)⟩, rfl⟩, e1 ▸ d, (G P).mvPolynomialEqAeval (e2.trans_le c)⟩

variable [Fintype σ] [IsAlgClosed L]
theorem finrankLeCard_5 (hT : IsTranscendenceBasis ℚ T) {ι : Type} [Fintype ι] {x : ι → L} {R : Finset L}
    (h : ∀ (g : L ≃ₐ[submoduleMatrix_5 T] L) i, g (x i) ∈ R) :
    Module.finrank (submoduleMatrix_5 T) (IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range x)) ≤ R.card ^ Fintype.card ι := by
  classical
  have := hT.isAlgebraic_field
  have := finiteDimensionalIntermediateField_2 (K := submoduleMatrix_5 T) x
  rw [← AlgHom.card (submoduleMatrix_5 T) _ L, ← Fintype.card_coe R, ← Fintype.card_fun]
  refine Fintype.card_le_of_injective (fun φ i => ⟨φ ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩,
    (existsHaveINormal _ φ).elim fun g e => e _ ▸ h g i⟩) fun φ ψ e => IntermediateField.adjoin_algHom_ext _ ?_
  rintro _ ⟨i, rfl⟩
  exact congrArg Subtype.val (congrFun e i)
theorem cardBound_53 (hT : IsTranscendenceBasis ℚ T) {a : L} {R : Finset L} (h : ∀ g : L ≃ₐ[submoduleMatrix_5 T] L, g a ∈ R) : asIdealEqP T a ≤ R.card := by
  have := hT.isAlgebraic_field
  have := finrankLeCard_5 hT (x := fun _ : Unit => a) fun g _ => h g
  rwa [Set.range_const, IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral a), Fintype.card_unit, pow_one] at this
theorem fixedFieldMemIcc [Fintype τ] {w : τ → L} {W : Finset L} (h : ∀ (g : L ≃ₐ[submoduleMatrix_5 T] L) i, g (w i) ∈ W) {p} {Y : ℕ} (hp : MonicNatDegreeCondition_2 p Y) :
    ∃ R : Finset L, R.card ≤ W.card ^ Fintype.card τ * Y ∧ ∀ (g : L ≃ₐ[submoduleMatrix_5 T] L) a, p.eval₂ (mvPolynomialInProof_8 w) a = 0 → g a ∈ R := by
  classical
  refine ⟨(Fintype.piFinset fun _ : τ => W).biUnion fun w' => (p.map (mvPolynomialInProof_8 w')).roots.toFinset,
    (Finset.card_biUnion_le_card_mul _ _ Y fun w' _ => (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (Polynomial.natDegree_map_le.trans hp.2.1))).trans_eq (by simp), fun g a e => Finset.mem_biUnion.2 ⟨fun i => g (w i),
      Fintype.mem_piFinset.2 (h g), Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hp.1.map _).ne_zero).2 ?_)⟩⟩
  have : mvPolynomialInProof_8 (fun i => g (w i)) = (g : L →+* L).comp (mvPolynomialInProof_8 w) := ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [mvPolynomialInProof_8]
  rw [Polynomial.IsRoot, Polynomial.eval_map, this]
  exact (Polynomial.hom_eval₂ p _ (g : L →+* L) a).symm.trans ((congrArg _ e).trans (map_zero _))
theorem natAbsSubgroup (hT : IsTranscendenceBasis ℚ T) [Fintype τ] {w : τ → L} {p} {Y ν : ℕ} (hp : MonicNatDegreeCondition_2 p Y) (hValuePos_28 : 0 < ν)
    (hν : ν ≤ 2 ^ Y) (hw : ∀ i, PowLePowRightOneLeTwoCondition T (ν * w i) Y) {a : L} (e : p.eval₂ (mvPolynomialInProof_8 w) a = 0) : PowLePowRightOneLeTwoCondition T (ν ^ Y * a) (rtImpl Y) := by
  simpa using natAbsInProof_3 subgroupInProof_6.valuationEqOne_3 ForAllDataInProof.submoduleSubgroup_3 hT (N := 1) rfl hp.2.1 hp.1.coeff_natDegree one_ne_zero hp.2.2 hValuePos_28 hν hw zeroLeSubringClass (by simp)
    ((Polynomial.eval_map _ _).trans e)
theorem yBound_3 (Y : ℕ) : Y ≤ rtImpl Y := Nat.le_add_left _ _
theorem powEquivSubmoduleMatrix (hT : IsTranscendenceBasis ℚ T) [Fintype τ] {n : ℕ} {t : Fin n → L} {u : τ → L} {p q} {Y ν : ℕ} (hp : MonicNatDegreeCondition_2 p Y)
    (hq : MonicNatDegreeCondition_2 q Y) (hValuePos_28 : 0 < ν) (hν : ν ≤ 2 ^ Y) (ht : ∀ i, PowLePowRightOneLeTwoCondition T (t i) Y ∧ t i ∈ submoduleMatrix_5 T) (hu : ∀ i, q.eval₂ (mvPolynomialInProof_8 t) (ν * u i) = 0) :
    ∃ R : Finset L, R.card ≤ ((n ^ n * Y) ^ Fintype.card τ * Y) ^ 2 ∧ ∀ a, p.eval₂ (mvPolynomialInProof_8 u) a = 0 → ν ^ rtImpl Y * a ∈ subringInProof_15 T ∧
      ∀ b, p.eval₂ (mvPolynomialInProof_8 u) b = 0 → PowLePowRightOneLeTwoCondition T (ν ^ rtImpl Y * (a - b)) (rtImpl (rtImpl Y) + 1) ∧ ∀ g : L ≃ₐ[submoduleMatrix_5 T] L, g (ν ^ rtImpl Y * (a - b)) ∈ R := by
  classical
  obtain ⟨W, w1Impl, w2Impl⟩ := fixedFieldMemIcc (T := T) (w := t) (W := Finset.univ.image t) (fun g i =>
    Finset.mem_image.2 ⟨i, Finset.mem_univ i, (g.commutes ⟨_, (ht i).2⟩).symm⟩) hq
  obtain ⟨R, r1, r2⟩ := fixedFieldMemIcc (T := T) (w := u) (W := W.image (· / ν)) (fun g i => Finset.mem_image.2 ⟨_, w2Impl g _ (hu i), by
    rw [map_mul, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hValuePos_28.ne')]⟩) hp
  have z : ∀ a, p.eval₂ (mvPolynomialInProof_8 u) a = 0 → PowLePowRightOneLeTwoCondition T (ν ^ rtImpl Y * a) (rtImpl (rtImpl Y)) := fun a => natAbsSubgroup hT (natDegreeScaleRoots hp (yBound_3 Y)) hValuePos_28
    (boundedDegree_13 hν (yBound_3 Y)) fun i => by
      simpa using natAbsSubgroup hT hq one_pos Nat.one_le_two_pow (fun i => by simpa using (ht i).1) (hu i)
  refine ⟨(R ×ˢ R).image fun x => ν ^ rtImpl Y * (x.1 - x.2), Finset.card_image_le.trans ?_, fun a e => ⟨(z a e).1, fun b e' =>
    ⟨mul_sub (ν ^ rtImpl Y : L) a b ▸ ((z a e).intermediateFieldGt (z b e')).mono (Nat.le_succ _) (by rw [pow_succ]; linarith), fun g =>
      Finset.mem_image.2 ⟨(g a, g b), Finset.mem_product.2 ⟨r2 g a e, r2 g b e'⟩, by simp⟩⟩⟩⟩
  rw [Finset.card_product, ← sq]
  refine Nat.pow_le_pow_left (r1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Finset.card_image_le.trans (w1Impl.trans
    (Nat.mul_le_mul_right _ ?_))) _))) _
  rw [Fintype.card_fin]
  exact Nat.pow_le_pow_left (Finset.card_image_le.trans (by simp)) _

end PureShimura.H.MonicScaleRootsIffCoeffScaleRootsTheory
