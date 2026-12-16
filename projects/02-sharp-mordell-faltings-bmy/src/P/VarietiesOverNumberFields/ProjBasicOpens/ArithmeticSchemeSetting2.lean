module
public import P.VarietiesOverNumberFields.ProjBasicOpens.OpensConditionCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma fromSpecMemU {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

private lemma regAtIffAsIdeal {X : Scheme.{0}} [IsIntegral X] {U : X.Opens}
    (hU : IsAffineOpen U) [Nonempty U] (p : PrimeSpectrum Γ(X, U)) (y : X.functionField) :
    RegAt (hU.fromSpec p) y ↔
      ∃ s ∉ p.asIdeal, X.germToFunctionField U s * y ∈ Set.range (X.germToFunctionField U) := by
  have hx : hU.fromSpec p ∈ U := fromSpecMemU hU p
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec p, hx⟩
  have : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk (hU.fromSpec p)) :=
    hU.isLocalization_stalk' p hx
  have hcomp : ∀ f : Γ(X, U), algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField
      (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) f) = X.germToFunctionField U f :=
    fun f ↦ Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl z
    refine ⟨s, s.2, a, ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s)
    rw [map_mul, hcomp, hcomp] at h
    rw [mul_comm, h]
  · rintro ⟨s, hs, a, ha⟩
    let s' : p.asIdeal.primeCompl := ⟨s, hs⟩
    refine ⟨IsLocalization.mk' (X.presheaf.stalk (hU.fromSpec p)) a s', ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s')
    rw [map_mul, hcomp, hcomp] at h
    have hs0 : X.germToFunctionField U s ≠ 0 := by
      intro h0
      apply hs
      rw [(Scheme.germToFunctionField_injective X U).eq_iff' (map_zero _)] at h0
      rw [h0]
      exact p.asIdeal.zero_mem
    apply mul_right_cancel₀ hs0
    rw [h, ha, mul_comm]

private lemma rangeIffRegAt {X : Scheme.{0}} [IsIntegral X] {U : X.Opens}
    (hU : IsAffineOpen U) [Nonempty U] (y : X.functionField) :
    y ∈ Set.range (X.germToFunctionField U) ↔ ∀ x ∈ U, RegAt x y := by
  constructor
  · rintro ⟨f, rfl⟩ x hx
    exact ⟨X.presheaf.germ U x hx f, Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f⟩
  · intro hy
    let I : Ideal Γ(X, U) :=
      { carrier := {a | X.germToFunctionField U a * y ∈ Set.range (X.germToFunctionField U)}
        add_mem' := by
          rintro a c ⟨a', ha⟩ ⟨c', hc⟩
          exact ⟨a' + c', by simp only [map_add, ha, hc, add_mul]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c a ⟨a', ha⟩
          exact ⟨c * a', by simp only [smul_eq_mul, map_mul, ha, mul_assoc]⟩ }
    have hI : I = ⊤ := by
      by_contra hNeInProof
      obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hNeInProof
      obtain ⟨s, hs, hsy⟩ := (regAtIffAsIdeal hU ⟨m, hm.isPrime⟩ y).1
        (hy _ (fromSpecMemU hU _))
      exact hs (hIm hsy)
    obtain ⟨c, hc⟩ : (1 : Γ(X, U)) ∈ I := hI ▸ Submodule.mem_top
    exact ⟨c, by simpa using hc⟩

private lemma instNontrivialHomogeneous {f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0) :
    Nontrivial (Away submoduleMvPolynomial_5 f) := by
  have := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have h' := congrArg HomogeneousLocalization.val h
  rw [val_zero, val_one] at h'
  exact zero_ne_one h'

private lemma projBasicOpen_2 {f : MvPolynomial (Fin 2) ℚ} {m : ℕ} (hf : f ∈ submoduleMvPolynomial_5 m)
    (hm : 0 < m) (rEqZero : f ≠ 0) : Nonempty (Proj.basicOpen submoduleMvPolynomial_5 f) := by
  have := instNontrivialHomogeneous rEqZero
  have hU := Proj.isAffineOpen_basicOpen submoduleMvPolynomial_5 f hf hm
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (Away submoduleMvPolynomial_5 f)) := inferInstance
  exact ⟨⟨_, fromSpecMemU hU
    (PrimeSpectrum.comap (Proj.basicOpenIsoAway submoduleMvPolynomial_5 f hf hm).inv.hom q)⟩⟩

private lemma onePosXNeZero (i : Fin 2) : Nonempty (opensInProof_2 i) :=
  projBasicOpen_2 (mvPolynomialMembership_5 i) one_pos (X_ne_zero i)

private noncomputable def awayMvPolynomial [IsIntegral schemeInProof_2] (i : Fin 2) :
    Away submoduleMvPolynomial_5 (X i) →+* schemeInProof_2.functionField :=
  haveI := onePosXNeZero i
  (schemeInProof_2.germToFunctionField (opensInProof_2 i)).hom.comp
    (Proj.awayToSection submoduleMvPolynomial_5 (X i)).hom

private noncomputable def awayMvPolynomial_2 (i j : Fin 2) : Away submoduleMvPolynomial_5 (X i) :=
  Away.mk submoduleMvPolynomial_5 (mvPolynomialMembership_5 i) 1 (X j) (by simpa using mvPolynomialMembership_5 j)

private lemma haveIInProof_10 [IsIntegral schemeInProof_2] (i : Fin 2) :
    haveI := onePosXNeZero i
    Set.range (schemeInProof_2.germToFunctionField (opensInProof_2 i)) = Set.range (awayMvPolynomial i) := by
  have := onePosXNeZero i
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨(Proj.basicOpenIsoAway submoduleMvPolynomial_5 (X i) (mvPolynomialMembership_5 i) one_pos).inv s, ?_⟩
    simp only [awayMvPolynomial, RingHom.coe_comp, Function.comp_apply]
    congr 1
    exact (Proj.basicOpenIsoAway submoduleMvPolynomial_5 (X i) (mvPolynomialMembership_5 i) one_pos).inv_hom_id_apply s
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩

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

private lemma adjoinMembership_21 [IsIntegral schemeInProof_2] (i j : Fin 2) (hij : i ≠ j)
    (x : Away submoduleMvPolynomial_5 (X i)) :
    awayMvPolynomial i x ∈ @Algebra.adjoin ℚ _ _ _ schemeFunctionField {awayMvPolynomial i (awayMvPolynomial_2 i j)} := by
  let := schemeFunctionField
  have htop := Away.adjoin_mk_prod_pow_eq_top (mvPolynomialMembership_5 i) (Fin 2) X
    mvPolynomialEqTop_3 (fun _ ↦ 1) mvPolynomialMembership_5
  have hx : x ∈ Algebra.adjoin (submoduleMvPolynomial_5 0) _ := htop ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, algebraicIndependentElim, hai, _, rfl⟩ := hy
    rw [awayEqPow i j hij a algebraicIndependentElim hai, map_pow]
    exact pow_mem (Algebra.self_mem_adjoin_singleton ℚ _) _
  | algebraMap r =>
    rw [rEqAlgebraMap_2 r]
    have h := eq_ratCast ((awayMvPolynomial i).comp ((algebraMap (submoduleMvPolynomial_5 0)
      (Away submoduleMvPolynomial_5 (X i))).comp (algebraMap ℚ (submoduleMvPolynomial_5 0))))
      ((r : MvPolynomial (Fin 2) ℚ).coeff 0)
    simp only [RingHom.coe_comp, Function.comp_apply] at h
    rw [h, ← eq_ratCast (algebraMap ℚ schemeInProof_2.functionField)]
    exact Subalgebra.algebraMap_mem _ _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz

private lemma opensIffAdjoin [IsIntegral schemeInProof_2] (i j : Fin 2) (hij : i ≠ j)
    (y : schemeInProof_2.functionField) :
    (∀ x ∈ opensInProof_2 i, RegAt x y) ↔
      y ∈ @Algebra.adjoin ℚ _ _ _ schemeFunctionField {awayMvPolynomial i (awayMvPolynomial_2 i j)} := by
  let := schemeFunctionField
  have := onePosXNeZero i
  rw [← rangeIffRegAt
    (Proj.isAffineOpen_basicOpen submoduleMvPolynomial_5 (X i) (mvPolynomialMembership_5 i) one_pos),
    haveIInProof_10]
  constructor
  · rintro ⟨x, rfl⟩
    exact adjoinMembership_21 i j hij x
  · intro hy
    let T : Subalgebra ℚ schemeInProof_2.functionField :=
      { (awayMvPolynomial i).range with
        algebraMap_mem' := fun q ↦ by
          refine ⟨algebraMap (submoduleMvPolynomial_5 0) (Away submoduleMvPolynomial_5 (X i))
            (algebraMap ℚ (submoduleMvPolynomial_5 0) q), ?_⟩
          have h := eq_ratCast ((awayMvPolynomial i).comp ((algebraMap (submoduleMvPolynomial_5 0)
            (Away submoduleMvPolynomial_5 (X i))).comp (algebraMap ℚ (submoduleMvPolynomial_5 0)))) q
          simp only [RingHom.coe_comp, Function.comp_apply] at h
          rw [h, eq_ratCast] }
    have hle : Algebra.adjoin ℚ {awayMvPolynomial i (awayMvPolynomial_2 i j)} ≤ T :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨awayMvPolynomial_2 i j, rfl⟩)
    exact hle hy

private lemma functionFieldIdentity [IsIntegral schemeInProof_2] [Nonempty (opensInProof_2 0)] :
    functionFieldInProof_2 = awayMvPolynomial 0 (awayMvPolynomial_2 0 1) := rfl

private lemma projBasicOpen : Nonempty (Proj.basicOpen submoduleMvPolynomial_5 (X 0 * X 1)) :=
  projBasicOpen_2 (SetLike.mul_mem_graded (mvPolynomialMembership_5 0) (mvPolynomialMembership_5 1))
    (by norm_num) (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))

private lemma haveIInProof_6 [IsIntegral schemeInProof_2] (i : Fin 2)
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

private lemma functionFieldIdentity_2 [IsIntegral schemeInProof_2] [Nonempty (opensInProof_2 0)] :
    functionFieldInProof_2⁻¹ = awayMvPolynomial 1 (awayMvPolynomial_2 1 0) := by
  have := projBasicOpen
  rw [functionFieldIdentity]
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [haveIInProof_6 0 (mvPolynomialMembership_5 1) rfl,
    haveIInProof_6 1 (mvPolynomialMembership_5 0) (mul_comm _ _), ← map_mul, ← map_mul,
    awayMapInProof, map_one, map_one]

theorem arithmeticSchemeSetting_5 : IsIntegralSchemeCondition_4 := by
  intro _ _ y
  rw [functionFieldIdentity_2, functionFieldIdentity]
  exact ⟨opensIffAdjoin 0 1 (by decide) y, opensIffAdjoin 1 0 (by decide) y⟩

end Arithmetic.V.SchemeSetting
