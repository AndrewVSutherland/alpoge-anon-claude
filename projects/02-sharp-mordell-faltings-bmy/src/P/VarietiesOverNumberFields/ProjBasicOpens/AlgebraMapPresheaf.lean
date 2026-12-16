module
public import P.VarietiesOverNumberFields.ProjBasicOpens.ProjMemBasicOpen

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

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

private lemma onePosXNeZero (i : Fin 2) : Nonempty (opensInProof_2 i) :=
  projBasicOpen_2 (mvPolynomialMembership_5 i) one_pos (X_ne_zero i)

private noncomputable def awayMvPolynomial [IsIntegral schemeInProof_2] (i : Fin 2) :
    Away submoduleMvPolynomial_5 (X i) →+* schemeInProof_2.functionField :=
  haveI := onePosXNeZero i
  (schemeInProof_2.germToFunctionField (opensInProof_2 i)).hom.comp
    (Proj.awayToSection submoduleMvPolynomial_5 (X i)).hom

private noncomputable def awayMvPolynomial_2 (i j : Fin 2) : Away submoduleMvPolynomial_5 (X i) :=
  Away.mk submoduleMvPolynomial_5 (mvPolynomialMembership_5 i) 1 (X j) (by simpa using mvPolynomialMembership_5 j)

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

private instance instAsHomogeneousIdealToIdeal (x : schemeInProof_2) : x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

private lemma projEqMapId (i j : Fin 2) (x : schemeInProof_2) (hx : x ∈ opensInProof_2 i) :
    Proj.stalkIso' submoduleMvPolynomial_5 x (schemeInProof_2.presheaf.germ (opensInProof_2 i) x hx
      (Proj.awayToSection submoduleMvPolynomial_5 (X i) (awayMvPolynomial_2 i j))) =
      mapId submoduleMvPolynomial_5 (Submonoid.powers_le.mpr
        (show X i ∈ x.asHomogeneousIdeal.toIdeal.primeCompl from hx)) (awayMvPolynomial_2 i j) :=
  Proj.stalkIso'_germ submoduleMvPolynomial_5 _ x hx _

private lemma asHomogeneousIdealNotMem (i j : Fin 2) (x : schemeInProof_2) (hx : x ∈ opensInProof_2 i)
    (h : IsUnit (schemeInProof_2.presheaf.germ (opensInProof_2 i) x hx
      (Proj.awayToSection submoduleMvPolynomial_5 (X i) (awayMvPolynomial_2 i j)))) :
    X j ∉ x.asHomogeneousIdeal := by
  have h1 : IsUnit (mapId submoduleMvPolynomial_5 (Submonoid.powers_le.mpr
        (show X i ∈ x.asHomogeneousIdeal.toIdeal.primeCompl from hx)) (awayMvPolynomial_2 i j)) := by
    convert h.map (Proj.stalkIso' submoduleMvPolynomial_5 x) using 1
    exact (projEqMapId i j x hx).symm
  replace h1 :=
    (isUnit_iff_isUnit_val (𝒜 := submoduleMvPolynomial_5) (𝔭 := x.asHomogeneousIdeal.toIdeal) _).2 h1
  have h2 : (mapId submoduleMvPolynomial_5 (Submonoid.powers_le.mpr
        (show X i ∈ x.asHomogeneousIdeal.toIdeal.primeCompl from hx)) (awayMvPolynomial_2 i j)).val =
      IsLocalization.mk' (Localization.AtPrime x.asHomogeneousIdeal.toIdeal) (X j)
        (⟨X i ^ 1, by simpa using hx⟩ : x.asHomogeneousIdeal.toIdeal.primeCompl) := by
    rw [← Localization.mk_eq_mk']
    rfl
  rw [h2, IsLocalization.AtPrime.isUnit_mk'_iff] at h1
  exact h1

private lemma mulEqOne_82 [IsIntegral schemeInProof_2] :
    awayMvPolynomial 0 (awayMvPolynomial_2 0 1) * awayMvPolynomial 1 (awayMvPolynomial_2 1 0) = 1 := by
  have := projBasicOpen
  rw [haveIInProof_6 0 (mvPolynomialMembership_5 1) rfl,
    haveIInProof_6 1 (mvPolynomialMembership_5 0) (mul_comm _ _), ← map_mul, ← map_mul,
    awayMapInProof, map_one, map_one]

private lemma functionFieldIdentity_2 [IsIntegral schemeInProof_2] [Nonempty (opensInProof_2 0)] :
    functionFieldInProof_2⁻¹ = awayMvPolynomial 1 (awayMvPolynomial_2 1 0) := by
  rw [functionFieldIdentity]
  exact (eq_inv_of_mul_eq_one_right mulEqOne_82).symm

theorem algebraMapPresheaf : IsIntegralSchemeCondition_3 := by
  intro _ _ x
  have hreg : ∀ (i j : Fin 2) (hx : x ∈ opensInProof_2 i),
      algebraMap (schemeInProof_2.presheaf.stalk x) schemeInProof_2.functionField
        (schemeInProof_2.presheaf.germ (opensInProof_2 i) x hx
          (Proj.awayToSection submoduleMvPolynomial_5 (X i) (awayMvPolynomial_2 i j))) =
        awayMvPolynomial i (awayMvPolynomial_2 i j) := by
    intro i j hx
    have := onePosXNeZero i
    exact Scheme.algebraMap_germ_eq_germToFunctionField (X := schemeInProof_2) hx _
  have key : ∀ (i j : Fin 2) (hx : x ∈ opensInProof_2 i) (a : schemeInProof_2.presheaf.stalk x),
      algebraMap (schemeInProof_2.presheaf.stalk x) schemeInProof_2.functionField a *
        awayMvPolynomial i (awayMvPolynomial_2 i j) = 1 → X j ∉ x.asHomogeneousIdeal := by
    intro i j hx a ha
    apply asHomogeneousIdealNotMem i j x hx
    refine isUnit_iff_exists_inv.2 ⟨a, ?_⟩
    apply IsFractionRing.injective (schemeInProof_2.presheaf.stalk x) schemeInProof_2.functionField
    rw [map_mul, hreg, map_one, mul_comm, ha]
  rw [functionFieldIdentity_2, functionFieldIdentity]
  refine ⟨⟨fun hx => ⟨_, hreg 0 1 hx⟩, ?_⟩, ⟨fun hx => ⟨_, hreg 1 0 hx⟩, ?_⟩⟩
  · rintro ⟨a, ha⟩
    by_contra hx0
    have hx1 := (projMemBasicOpen x).resolve_left hx0
    exact hx0 (key 1 0 hx1 a (by rw [ha]; exact mulEqOne_82))
  · rintro ⟨a, ha⟩
    by_contra hx1
    have hx0 := (projMemBasicOpen x).resolve_right hx1
    exact hx1 (key 0 1 hx0 a (by rw [ha, mul_comm]; exact mulEqOne_82))

end Arithmetic.V.SchemeSetting
