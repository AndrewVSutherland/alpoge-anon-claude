module
public import P.VarietiesOverNumberFields.ProjBasicOpens.NumberFieldAbcStatementCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

attribute [-instance] SchemeToBaseSpecToBaseData.instCharZeroAdjoinRoot
attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable abbrev mvPolynomialInProof_947 : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0)

private lemma mvPolynomialMembership_73 : mvPolynomialInProof_947 ∈ submoduleMvPolynomial_5 (3 • 1) := by
  have h0 := mvPolynomialMembership_5 0
  have h1 := mvPolynomialMembership_5 1
  have := SetLike.mul_mem_graded (SetLike.mul_mem_graded h0 h1) (Submodule.sub_mem _ h1 h0)
  simpa using this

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

private lemma projBasicOpen_2 {f : MvPolynomial (Fin 2) ℚ} {m : ℕ} (hf : f ∈ submoduleMvPolynomial_5 m)
    (hm : 0 < m) (rEqZero : f ≠ 0) : Nonempty (Proj.basicOpen submoduleMvPolynomial_5 f) := by
  have := instNontrivialHomogeneous rEqZero
  have hU := Proj.isAffineOpen_basicOpen submoduleMvPolynomial_5 f hf hm
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (Away submoduleMvPolynomial_5 f)) := inferInstance
  exact ⟨⟨_, fromSpecMemU hU
    (PrimeSpectrum.comap (Proj.basicOpenIsoAway submoduleMvPolynomial_5 f hf hm).inv.hom q)⟩⟩

private noncomputable def awayMvPolynomial (i : Fin 2) :
    Away submoduleMvPolynomial_5 (MvPolynomial.X i) →+* schemeInProof_2.functionField :=
  haveI : Nonempty (opensInProof_2 i) := specCommRingCat_3 i
  (schemeInProof_2.germToFunctionField (opensInProof_2 i)).hom.comp
    (Proj.awayToSection submoduleMvPolynomial_5 (MvPolynomial.X i)).hom

private noncomputable def awayMvPolynomial_2 (i j : Fin 2) : Away submoduleMvPolynomial_5 (MvPolynomial.X i) :=
  Away.mk submoduleMvPolynomial_5 (mvPolynomialMembership_5 i) 1 (MvPolynomial.X j)
    (by simpa using mvPolynomialMembership_5 j)

private noncomputable def awayMvPolynomial_3 (i : Fin 2) : Away submoduleMvPolynomial_5 (MvPolynomial.X i) :=
  Away.mk submoduleMvPolynomial_5 (mvPolynomialMembership_5 i) 3 mvPolynomialInProof_947 mvPolynomialMembership_73

private lemma functionFieldIdentity : functionFieldInProof_2 = awayMvPolynomial 0 (awayMvPolynomial_2 0 1) := rfl

private lemma oneIdentity_305 (i : Fin 2) : awayMvPolynomial_2 i i = 1 := by
  apply val_injective
  rw [awayMvPolynomial_2, Away.val_mk, val_one, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp⟩

private lemma addEqMul_72 (i : Fin 2) :
    awayMvPolynomial_3 i + awayMvPolynomial_2 i 0 * awayMvPolynomial_2 i 1 * awayMvPolynomial_2 i 0 =
      awayMvPolynomial_2 i 0 * awayMvPolynomial_2 i 1 * awayMvPolynomial_2 i 1 := by
  apply val_injective
  simp only [val_add, val_mul, awayMvPolynomial_3, awayMvPolynomial_2, Away.val_mk, Localization.mk_mul,
    Localization.add_mk]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private lemma projBasicOpen :
    Nonempty (Proj.basicOpen submoduleMvPolynomial_5 (MvPolynomial.X 0 * MvPolynomial.X 1)) :=
  projBasicOpen_2 (SetLike.mul_mem_graded (mvPolynomialMembership_5 0) (mvPolynomialMembership_5 1))
    (by norm_num) (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))

private lemma haveIInProof_6 (i : Fin 2) {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ submoduleMvPolynomial_5 1)
    (hx : MvPolynomial.X 0 * MvPolynomial.X 1 = MvPolynomial.X i * g)
    (a : Away submoduleMvPolynomial_5 (MvPolynomial.X i)) :
    haveI := projBasicOpen
    awayMvPolynomial i a = schemeInProof_2.germToFunctionField
      (Proj.basicOpen submoduleMvPolynomial_5 (MvPolynomial.X 0 * MvPolynomial.X 1))
      (Proj.awayToSection submoduleMvPolynomial_5 (MvPolynomial.X 0 * MvPolynomial.X 1)
        (awayMap submoduleMvPolynomial_5 hg hx a)) := by
  have h := congrArg (fun φ ↦ φ.hom a) (Proj.awayMap_awayToSection submoduleMvPolynomial_5 hg hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at h
  simp only [awayMvPolynomial, RingHom.coe_comp, Function.comp_apply]
  rw [h]
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

private lemma awayMapInProof :
    awayMap submoduleMvPolynomial_5 (mvPolynomialMembership_5 1) (x := MvPolynomial.X 0 * MvPolynomial.X 1) rfl
        (awayMvPolynomial_2 0 1) *
      awayMap submoduleMvPolynomial_5 (mvPolynomialMembership_5 0) (x := MvPolynomial.X 0 * MvPolynomial.X 1)
        (mul_comm _ _) (awayMvPolynomial_2 1 0) = 1 := by
  apply val_injective
  rw [val_mul, awayMvPolynomial_2, awayMvPolynomial_2, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, val_one,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private lemma mulEqOne_82 :
    awayMvPolynomial 0 (awayMvPolynomial_2 0 1) * awayMvPolynomial 1 (awayMvPolynomial_2 1 0) = 1 := by
  have := projBasicOpen
  rw [haveIInProof_6 0 (mvPolynomialMembership_5 1) rfl,
    haveIInProof_6 1 (mvPolynomialMembership_5 0) (mul_comm _ _), ← map_mul, ← map_mul,
    awayMapInProof, map_one, map_one]

private lemma functionFieldIdentity_2 : functionFieldInProof_2⁻¹ = awayMvPolynomial 1 (awayMvPolynomial_2 1 0) := by
  rw [functionFieldIdentity]
  exact (eq_inv_of_mul_eq_one_right mulEqOne_82).symm

private lemma mvPolynomialEqMul_13 (f : Fin 2 → schemeInProof_2.functionField) :
    @MvPolynomial.aeval ℚ schemeInProof_2.functionField (Fin 2) _ _ schemeFunctionField f
        (mvPolynomialInProof_163.map (algebraMap (NumberField.RingOfIntegers ℚ) ℚ)) =
      f 0 * f 1 * (f 1 - f 0) := by
  let _ : Algebra ℚ schemeInProof_2.functionField := schemeFunctionField
  simp [mvPolynomialInProof_163]

private lemma functionFieldInProof_7 :
    @Eq schemeInProof_2.functionField (aevalCoord 0) (functionFieldInProof_2 * (functionFieldInProof_2 - 1)) := by
  refine (mvPolynomialEqMul_13
    (fun i ↦ functionFieldInProof_5 i / functionFieldInProof_5 0)).trans ?_
  simp [functionFieldInProof_5]

private lemma functionFieldAevalCoord :
    @Eq schemeInProof_2.functionField (aevalCoord 1) (functionFieldInProof_2⁻¹ * (1 - functionFieldInProof_2⁻¹)) := by
  have ht : (functionFieldInProof_2 : schemeInProof_2.functionField) ≠ 0 := unfoldFunctionField
  refine (mvPolynomialEqMul_13
    (fun i ↦ functionFieldInProof_5 i / functionFieldInProof_5 1)).trans ?_
  simp [functionFieldInProof_5, div_self ht]

private lemma aevalCoordIdentity_3 :
    awayMvPolynomial 0 (awayMvPolynomial_3 0) = aevalCoord 0 := by
  refine Eq.trans ?_ functionFieldInProof_7.symm
  have h := congrArg (awayMvPolynomial 0) (addEqMul_72 0)
  simp only [map_add, map_mul, oneIdentity_305, map_one, ← functionFieldIdentity] at h
  rw [eq_sub_of_add_eq h]
  ring

private lemma aevalCoordIdentity_2 :
    awayMvPolynomial 1 (awayMvPolynomial_3 1) = aevalCoord 1 := by
  refine Eq.trans ?_ functionFieldAevalCoord.symm
  have h := congrArg (awayMvPolynomial 1) (addEqMul_72 1)
  simp only [map_add, map_mul, oneIdentity_305, map_one, ← functionFieldIdentity_2] at h
  rw [eq_sub_of_add_eq h]
  ring

private lemma aevalCoordIdentity (b : Fin 2) :
    awayMvPolynomial b (awayMvPolynomial_3 b) = aevalCoord b := by
  fin_cases b
  exacts [aevalCoordIdentity_3, aevalCoordIdentity_2]

private lemma algebraMapIdentity_521 (i : Fin 2) (x : schemeInProof_2)
    (hx : x ∈ opensInProof_2 i) (a : Away submoduleMvPolynomial_5 (MvPolynomial.X i)) :
    algebraMap (schemeInProof_2.presheaf.stalk x) schemeInProof_2.functionField
      (schemeInProof_2.presheaf.germ (opensInProof_2 i) x hx
        (Proj.awayToSection submoduleMvPolynomial_5 (MvPolynomial.X i) a)) = awayMvPolynomial i a := by
  have : Nonempty (opensInProof_2 i) := specCommRingCat_3 i
  exact Scheme.algebraMap_germ_eq_germToFunctionField (X := schemeInProof_2) hx _

private def projectiveSpectrum_2 (x : schemeInProof_2) : ProjectiveSpectrum submoduleMvPolynomial_5 := x

private instance instAsHomogeneousIdealToIdeal (x : ProjectiveSpectrum submoduleMvPolynomial_5) :
    x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

private lemma isUnitIffProjectiveSpectrum (i : Fin 2) (x : schemeInProof_2) (hx : x ∈ opensInProof_2 i) {n : ℕ}
    {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ submoduleMvPolynomial_5 (n • 1)) :
    IsUnit (schemeInProof_2.presheaf.germ (opensInProof_2 i) x hx
      (Proj.awayToSection submoduleMvPolynomial_5 (MvPolynomial.X i)
        (Away.mk submoduleMvPolynomial_5 (mvPolynomialMembership_5 i) n g hg))) ↔
      g ∉ (projectiveSpectrum_2 x).asHomogeneousIdeal := by
  have hxi : MvPolynomial.X i ∈ (projectiveSpectrum_2 x).asHomogeneousIdeal.toIdeal.primeCompl := hx
  have hs : Proj.stalkIso' submoduleMvPolynomial_5 (projectiveSpectrum_2 x)
      (schemeInProof_2.presheaf.germ (opensInProof_2 i) x hx
        (Proj.awayToSection submoduleMvPolynomial_5 (MvPolynomial.X i)
          (Away.mk submoduleMvPolynomial_5 (mvPolynomialMembership_5 i) n g hg))) =
      mapId submoduleMvPolynomial_5 (Submonoid.powers_le.mpr hxi)
        (Away.mk submoduleMvPolynomial_5 (mvPolynomialMembership_5 i) n g hg) :=
    Proj.stalkIso'_germ submoduleMvPolynomial_5 _ (projectiveSpectrum_2 x) hx _
  have h2 : (mapId submoduleMvPolynomial_5 (Submonoid.powers_le.mpr hxi)
        (Away.mk submoduleMvPolynomial_5 (mvPolynomialMembership_5 i) n g hg)).val =
      IsLocalization.mk' (Localization.AtPrime (projectiveSpectrum_2 x).asHomogeneousIdeal.toIdeal) g
        (⟨MvPolynomial.X i ^ n, Submonoid.pow_mem _ hxi n⟩ :
          (projectiveSpectrum_2 x).asHomogeneousIdeal.toIdeal.primeCompl) := by
    rw [← Localization.mk_eq_mk']
    rfl
  have hvImpl : IsUnit (mapId submoduleMvPolynomial_5 (Submonoid.powers_le.mpr hxi)
        (Away.mk submoduleMvPolynomial_5 (mvPolynomialMembership_5 i) n g hg)) ↔
      g ∉ (projectiveSpectrum_2 x).asHomogeneousIdeal := by
    rw [← isUnit_iff_isUnit_val, h2, IsLocalization.AtPrime.isUnit_mk'_iff]
    exact Iff.rfl
  refine (MulEquiv.isUnit_map (Proj.stalkIso' submoduleMvPolynomial_5 (projectiveSpectrum_2 x))).symm.trans ?_
  convert hvImpl using 2

private lemma mvPolynomialIff_39 (x : schemeInProof_2) :
    x ∈ (topologicalSpaceCloseds : Set schemeInProof_2) ↔ mvPolynomialInProof_947 ∈ (projectiveSpectrum_2 x).asHomogeneousIdeal :=
  (ProjectiveSpectrum.mem_zeroLocus submoduleMvPolynomial_5 (projectiveSpectrum_2 x) {mvPolynomialInProof_947}).trans
    Set.singleton_subset_iff

private lemma affineOpensEqPrimeSpectrum (b : Fin 2) (h : Γ(schemeInProof_2, opensInProof_2 b))
    (hradImpl : (Ideal.span {h}).IsRadical)
    (hvalImpl : ∀ (x : schemeInProof_2) (hx : x ∈ opensInProof_2 b),
      algebraMap _ schemeInProof_2.functionField
          (schemeInProof_2.presheaf.germ (opensInProof_2 b) x hx h) =
        aevalCoord b) :
    (affineOpensInProof b).2.fromSpec ⁻¹' (topologicalSpaceCloseds : Set schemeInProof_2) =
        PrimeSpectrum.zeroLocus {h} ∧
      (Ideal.span {h}).IsRadical ∧
      ∀ (x : schemeInProof_2) (hx : x ∈ opensInProof_2 b),
        algebraMap _ schemeInProof_2.functionField
            (schemeInProof_2.presheaf.germ (opensInProof_2 b) x hx h) =
          aevalCoord b := by
  refine ⟨?_, hradImpl, hvalImpl⟩
  ext q
  have hU : IsAffineOpen (opensInProof_2 b) := (affineOpensInProof b).2
  have hx : hU.fromSpec q ∈ opensInProof_2 b := fromSpecMemU hU q
  have hgerm : schemeInProof_2.presheaf.germ (opensInProof_2 b) _ hx h =
      schemeInProof_2.presheaf.germ (opensInProof_2 b) _ hx
        (Proj.awayToSection submoduleMvPolynomial_5 (MvPolynomial.X b) (awayMvPolynomial_3 b)) := by
    apply IsFractionRing.injective (schemeInProof_2.presheaf.stalk _) schemeInProof_2.functionField
    rw [hvalImpl, algebraMapIdentity_521]
    exact (aevalCoordIdentity b).symm
  have hb : hU.fromSpec q ∈ schemeInProof_2.basicOpen h ↔ h ∉ q.asIdeal := by
    have e := congrArg (fun V : (Spec Γ(schemeInProof_2, opensInProof_2 b)).Opens ↦ q ∈ V)
      (hU.fromSpec_preimage_basicOpen h)
    exact (iff_of_eq e).trans (PrimeSpectrum.mem_basicOpen _ _)
  have hA := (isUnitIffProjectiveSpectrum b _ hx mvPolynomialMembership_73).not_left.symm
  have hG := (iff_of_eq (congrArg (fun z ↦ ¬ IsUnit z) hgerm)).symm
  have hT : hU.fromSpec q ∈ (topologicalSpaceCloseds : Set schemeInProof_2) ↔ h ∈ q.asIdeal :=
    (mvPolynomialIff_39 _).trans (hA.trans (hG.trans
      ((Scheme.mem_basicOpen _ _ _ hx).not.symm.trans (hb.not.trans not_not))))
  exact hT.trans ((PrimeSpectrum.mem_zeroLocus _ _).trans Set.singleton_subset_iff).symm

private lemma idealSpan_45 :
    (Ideal.span {(Polynomial.X * (Polynomial.X - 1) : Polynomial ℚ)}).IsRadical := by
  refine isRadical_iff_span_singleton.mp (Polynomial.Separable.squarefree ?_).isRadical
  refine Polynomial.separable_X.mul (by simpa using Polynomial.separable_X_sub_C (x := (1 : ℚ)))
    ?_
  simpa using Polynomial.isCoprime_X_sub_C_of_isUnit_sub (R := ℚ) (a := 0) (b := 1)
    (isUnit_iff_ne_zero.mpr (by norm_num))

private lemma idealSpan_46 {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {p : S}
    (hp : (Ideal.span {p}).IsRadical) : (Ideal.span {e.symm p}).IsRadical := by
  have h1 := Ideal.IsRadical.comap (f := e) hp
  rwa [← Ideal.map_symm, Ideal.map_span, Set.image_singleton] at h1

theorem forallFinTwoPolynomial : ArithmeticSchemeSettingCondition_13 := by
  intro aevalEqEvalEval
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · obtain ⟨e, he⟩ := aevalEqEvalEval 0
    refine ⟨e.symm (Polynomial.X * (Polynomial.X - 1)), affineOpensEqPrimeSpectrum 0 _
      (idealSpan_46 e idealSpan_45) fun x hx ↦ ?_⟩
    refine Eq.trans ?_ functionFieldInProof_7.symm
    have hX := he x hx
    simp only [map_mul, map_sub, map_one, hX]
    simp [functionFieldInProof_5]
  · obtain ⟨e, he⟩ := aevalEqEvalEval 1
    refine ⟨e.symm (Polynomial.X * (1 - Polynomial.X)), affineOpensEqPrimeSpectrum 1 _
      (idealSpan_46 e ?_) fun x hx ↦ ?_⟩
    · rw [show (Polynomial.X * (1 - Polynomial.X) : Polynomial ℚ) =
          -(Polynomial.X * (Polynomial.X - 1)) by ring, Ideal.span_singleton_neg]
      exact idealSpan_45
    refine Eq.trans ?_ functionFieldAevalCoord.symm
    have hX := he x hx
    simp only [map_mul, map_sub, map_one, hX]
    simp [functionFieldInProof_5]

end Arithmetic.V.SchemeSetting
