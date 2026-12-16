module
public import P.VarietiesOverNumberFields.ProjBasicOpens.NumberFieldAbcStatementCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

section

attribute [-instance] SchemeToBaseSpecToBaseData.instCharZeroAdjoinRoot

private noncomputable def awayMvPolynomial_2 (i j : Fin 2) : Away submoduleMvPolynomial_5 (X i) :=
  Away.mk submoduleMvPolynomial_5 (mvPolynomialMembership_5 i) 1 (X j) (by simpa using mvPolynomialMembership_5 j)

private noncomputable def domainInProof_2 (i : Fin 2) : ℚ →+* Away submoduleMvPolynomial_5 (X i) :=
  (algebraMap (submoduleMvPolynomial_5 0) (Away submoduleMvPolynomial_5 (X i))).comp (algebraMap ℚ (submoduleMvPolynomial_5 0))

private noncomputable def polynomialAway_2 (i : Fin 2) : Polynomial ℚ →+* Away submoduleMvPolynomial_5 (X i) :=
  Polynomial.eval₂RingHom (domainInProof_2 i) (awayMvPolynomial_2 i (i + 1))

private noncomputable def mvPolynomialPolynomial_5 (i : Fin 2) : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
  eval₂Hom Polynomial.C fun k ↦ if k = i then 1 else Polynomial.X

private noncomputable def localizationAwayInProof_9 (i : Fin 2) :
    Localization.Away (X i : MvPolynomial (Fin 2) ℚ) →+* Polynomial ℚ :=
  IsLocalization.Away.lift (X i) (g := mvPolynomialPolynomial_5 i) (by simp [mvPolynomialPolynomial_5])

private lemma localizationAwayEqP (i : Fin 2) (p : Polynomial ℚ) :
    localizationAwayInProof_9 i (algebraMap _ _ (polynomialAway_2 i p)) = p := by
  have key : (localizationAwayInProof_9 i).comp ((algebraMap (Away submoduleMvPolynomial_5 (X i))
      (Localization.Away (X i : MvPolynomial (Fin 2) ℚ))).comp (polynomialAway_2 i)) =
      RingHom.id _ := by
    refine Polynomial.ringHom_ext' (RingHom.ext_rat _ _) ?_
    have h := IsLocalization.mk'_spec (Localization.Away (X i : MvPolynomial (Fin 2) ℚ))
      (X (i + 1)) (⟨X i ^ 1, 1, rfl⟩ : Submonoid.powers (X i : MvPolynomial (Fin 2) ℚ))
    have h2 := congrArg (localizationAwayInProof_9 i) h
    simp only [map_mul, localizationAwayInProof_9, IsLocalization.Away.lift_eq] at h2
    simp only [RingHom.coe_comp, Function.comp_apply, polynomialAway_2, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, HomogeneousLocalization.algebraMap_apply, awayMvPolynomial_2, Away.val_mk,
      Localization.mk_eq_mk', RingHom.id_apply, localizationAwayInProof_9]
    fin_cases i <;> simpa [mvPolynomialPolynomial_5] using h2
  exact RingHom.congr_fun key p

private lemma injectivePolynomialAway (i : Fin 2) : Function.Injective (polynomialAway_2 i) :=
  Function.LeftInverse.injective (g := fun y ↦ localizationAwayInProof_9 i (algebraMap _ _ y))
    (localizationAwayEqP i)

private lemma rEqAlgebraMap_2 (r : submoduleMvPolynomial_5 0) :
    r = algebraMap ℚ (submoduleMvPolynomial_5 0) ((r : MvPolynomial (Fin 2) ℚ).coeff 0) := by
  apply Subtype.ext
  have h : (r : MvPolynomial (Fin 2) ℚ).totalDegree = 0 :=
    (totalDegree_zero_iff_isHomogeneous _).2 r.2
  rw [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq]
  exact totalDegree_eq_zero_iff_eq_C.1 h

private lemma mvPolynomialEqTop_3 :
    Algebra.adjoin (submoduleMvPolynomial_5 0) (Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℚ)) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun p ↦ ?_
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : (C c : MvPolynomial (Fin 2) ℚ) ∈ submoduleMvPolynomial_5 0 := isHomogeneous_C _ c
    exact Subalgebra.algebraMap_mem _ (⟨C c, hc⟩ : submoduleMvPolynomial_5 0)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p n hp => exact mul_mem hp (Algebra.subset_adjoin ⟨n, rfl⟩)

private lemma awayEqPow (i j : Fin 2) (hij : i ≠ j) (a : ℕ) (algebraicIndependentElim : Fin 2 → ℕ)
    (hai : ∑ k, algebraicIndependentElim k • 1 = a • 1) (hmem : (∏ k, X k ^ algebraicIndependentElim k : MvPolynomial (Fin 2) ℚ) ∈
      submoduleMvPolynomial_5 (a • 1)) :
    Away.mk submoduleMvPolynomial_5 (mvPolynomialMembership_5 i) a (∏ k, X k ^ algebraicIndependentElim k) hmem =
      awayMvPolynomial_2 i j ^ algebraicIndependentElim j := by
  apply val_injective
  simp only [Fin.sum_univ_two, smul_eq_mul, mul_one] at hai
  rw [val_pow, awayMvPolynomial_2, Away.val_mk, Away.val_mk, Localization.mk_pow,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Fin.prod_univ_two, OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, pow_one]
  subst hai
  fin_cases i <;> fin_cases j <;> simp_all <;> ring

private lemma surjectivePolynomialAway (i : Fin 2) : Function.Surjective (polynomialAway_2 i) := by
  intro x
  have hij : i ≠ i + 1 := by fin_cases i <;> decide
  have htop := Away.adjoin_mk_prod_pow_eq_top (mvPolynomialMembership_5 i) (Fin 2) X
    mvPolynomialEqTop_3 (fun _ ↦ 1) mvPolynomialMembership_5
  have hx : x ∈ Algebra.adjoin (submoduleMvPolynomial_5 0) _ := htop ▸ Algebra.mem_top
  change x ∈ (polynomialAway_2 i).range
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, algebraicIndependentElim, hai, _, rfl⟩ := hy
    rw [awayEqPow i (i + 1) hij a algebraicIndependentElim hai]
    exact ⟨Polynomial.X ^ algebraicIndependentElim (i + 1), by simp [polynomialAway_2]⟩
  | algebraMap r =>
    rw [rEqAlgebraMap_2 r]
    exact ⟨Polynomial.C ((r : MvPolynomial (Fin 2) ℚ).coeff 0), by simp [polynomialAway_2, domainInProof_2]⟩
  | add y z _ _ hy hz => exact add_mem hy hz
  | mul y z _ _ hy hz => exact mul_mem hy hz

private noncomputable def polynomialAway (i : Fin 2) : Polynomial ℚ ≃+* Away submoduleMvPolynomial_5 (X i) :=
  RingEquiv.ofBijective (polynomialAway_2 i) ⟨injectivePolynomialAway i, surjectivePolynomialAway i⟩

private noncomputable def awayMvPolynomial (i : Fin 2) :
    Away submoduleMvPolynomial_5 (X i) →+* schemeInProof_2.functionField :=
  haveI := specCommRingCat_3 i
  (schemeInProof_2.germToFunctionField (opensInProof_2 i)).hom.comp
    (Proj.awayToSection submoduleMvPolynomial_5 (X i)).hom

private lemma functionFieldIdentity : functionFieldInProof_2 = awayMvPolynomial 0 (awayMvPolynomial_2 0 1) := rfl

private lemma fromSpecMemU {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

private lemma instNontrivialHomogeneous {f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0) :
    Nontrivial (Away submoduleMvPolynomial_5 f) := by
  have := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have h' := congrArg HomogeneousLocalization.val h
  rw [val_zero, val_one] at h'
  exact zero_ne_one h'

private lemma projBasicOpen : Nonempty (Proj.basicOpen submoduleMvPolynomial_5 (X 0 * X 1)) := by
  have hf := SetLike.mul_mem_graded (mvPolynomialMembership_5 0) (mvPolynomialMembership_5 1)
  have := instNontrivialHomogeneous (mul_ne_zero (X_ne_zero (R := ℚ) (0 : Fin 2)) (X_ne_zero 1))
  have hU := Proj.isAffineOpen_basicOpen submoduleMvPolynomial_5 _ hf (by norm_num)
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (Away submoduleMvPolynomial_5 (X 0 * X 1))) := inferInstance
  exact ⟨⟨_, fromSpecMemU hU
    (PrimeSpectrum.comap (Proj.basicOpenIsoAway submoduleMvPolynomial_5 _ hf (by norm_num)).inv.hom q)⟩⟩

private lemma haveIInProof_6 (i : Fin 2)
    {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ submoduleMvPolynomial_5 1) (hx : X 0 * X 1 = X i * g)
    (a : Away submoduleMvPolynomial_5 (X i)) :
    haveI := projBasicOpen
    awayMvPolynomial i a = schemeInProof_2.germToFunctionField (Proj.basicOpen submoduleMvPolynomial_5 (X 0 * X 1))
      (Proj.awayToSection submoduleMvPolynomial_5 (X 0 * X 1) (awayMap submoduleMvPolynomial_5 hg hx a)) := by
  have h := congrArg (fun φ ↦ φ.hom a) (Proj.awayMap_awayToSection submoduleMvPolynomial_5 hg hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at h
  simp only [awayMvPolynomial, RingHom.coe_comp, Function.comp_apply]
  rw [h]
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

private lemma awayMapInProof :
    awayMap submoduleMvPolynomial_5 (mvPolynomialMembership_5 1) (x := X 0 * X 1) rfl (awayMvPolynomial_2 0 1) *
      awayMap submoduleMvPolynomial_5 (mvPolynomialMembership_5 0) (x := X 0 * X 1) (mul_comm _ _)
        (awayMvPolynomial_2 1 0) = 1 := by
  apply val_injective
  rw [val_mul, awayMvPolynomial_2, awayMvPolynomial_2, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, val_one,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private lemma functionFieldIdentity_2 : functionFieldInProof_2⁻¹ = awayMvPolynomial 1 (awayMvPolynomial_2 1 0) := by
  have := projBasicOpen
  rw [functionFieldIdentity]
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [haveIInProof_6 0 (mvPolynomialMembership_5 1) rfl,
    haveIInProof_6 1 (mvPolynomialMembership_5 0) (mul_comm _ _), ← map_mul, ← map_mul,
    awayMapInProof, map_one, map_one]

private lemma addEqFunctionField (b : Fin 2) :
    awayMvPolynomial b (awayMvPolynomial_2 b (b + 1)) = functionFieldInProof_5 (b + 1) / functionFieldInProof_5 b := by
  fin_cases b
  · change awayMvPolynomial 0 (awayMvPolynomial_2 0 1) = functionFieldInProof_5 1 / functionFieldInProof_5 0
    simp [functionFieldInProof_5, functionFieldIdentity]
  · change awayMvPolynomial 1 (awayMvPolynomial_2 1 0) = functionFieldInProof_5 0 / functionFieldInProof_5 1
    simp [functionFieldInProof_5, ← functionFieldIdentity_2]

theorem isoProj : PolynomialAlgebraMapCondition := by
  intro b
  have := specCommRingCat_3 b
  let iso := Proj.basicOpenIsoAway submoduleMvPolynomial_5 (X b) (mvPolynomialMembership_5 b) one_pos
  refine ⟨iso.commRingCatIsoToRingEquiv.symm.trans (polynomialAway b).symm, fun x hx ↦ ?_⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField (X := schemeInProof_2) hx, ← addEqFunctionField]
  simp only [RingEquiv.symm_trans_apply, RingEquiv.symm_symm, polynomialAway,
    RingEquiv.ofBijective_apply, polynomialAway_2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  rfl

end

end Arithmetic.V.SchemeSetting
