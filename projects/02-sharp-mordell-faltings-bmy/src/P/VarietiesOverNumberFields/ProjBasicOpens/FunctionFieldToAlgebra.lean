module
public import P.VarietiesOverNumberFields.ProjBasicOpens.OpensConditionCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private def FractionRingMvPolynomialCarrier_7 : Type := FractionRing (MvPolynomial (Fin 2) ℚ)

private noncomputable instance : Field FractionRingMvPolynomialCarrier_7 :=
  inferInstanceAs (Field (FractionRing _))

private noncomputable instance : Algebra (MvPolynomial (Fin 2) ℚ) FractionRingMvPolynomialCarrier_7 :=
  inferInstanceAs (Algebra _ (FractionRing _))

private instance : IsFractionRing (MvPolynomial (Fin 2) ℚ) FractionRingMvPolynomialCarrier_7 :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

private instance : CharZero FractionRingMvPolynomialCarrier_7 :=
  charZero_of_injective_algebraMap
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) FractionRingMvPolynomialCarrier_7)

private instance : IsScalarTower ℚ (MvPolynomial (Fin 2) ℚ) FractionRingMvPolynomialCarrier_7 :=
  IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ FractionRingMvPolynomialCarrier_7), ← RingHom.comp_apply, eq_ratCast]

private instance : Algebra.FormallyEtale (MvPolynomial (Fin 2) ℚ) FractionRingMvPolynomialCarrier_7 :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)

private theorem kaehlerDifferentialNeZero_4 :
    KaehlerDifferential.D ℚ FractionRingMvPolynomialCarrier_7
      (algebraMap (MvPolynomial (Fin 2) ℚ) FractionRingMvPolynomialCarrier_7 (X 1) /
        algebraMap (MvPolynomial (Fin 2) ℚ) FractionRingMvPolynomialCarrier_7 (X 0)) ≠ 0 := by
  set S := MvPolynomial (Fin 2) ℚ
  set L := FractionRingMvPolynomialCarrier_7
  let b := (KaehlerDifferential.isBaseChange_of_formallyEtale ℚ S L).basis
    (KaehlerDifferential.mvPolynomialBasis ℚ (Fin 2))
  have hb : ∀ i, b i = KaehlerDifferential.D ℚ L (algebraMap S L (X i)) := fun i => by
    rw [IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.map_D]
  have h0 : algebraMap S L (X 0) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective S L)]
    exact X_ne_zero 0
  intro hD
  have h1 : algebraMap S L (X 1) =
      (algebraMap S L (X 1) / algebraMap S L (X 0)) * algebraMap S L (X 0) :=
    (div_mul_cancel₀ _ h0).symm
  have key : b 1 = (algebraMap S L (X 1) / algebraMap S L (X 0)) • b 0 := by
    rw [hb 1, hb 0, h1, Derivation.leibniz, ← h1, hD, smul_zero, add_zero]
  have := congr_arg (fun v => b.repr v 1) key
  simp at this

private theorem injectiveEqAlgebraMap_2 :
    ∃ ψ : HomogeneousLocalization.Away submoduleMvPolynomial_5 (X 0) →+* FractionRingMvPolynomialCarrier_7,
      Function.Injective ψ ∧
      ψ (HomogeneousLocalization.Away.mk submoduleMvPolynomial_5 (mvPolynomialMembership_5 0) 1 (X 1)
          (by simpa using mvPolynomialMembership_5 1)) =
        algebraMap (MvPolynomial (Fin 2) ℚ) FractionRingMvPolynomialCarrier_7 (X 1) /
          algebraMap (MvPolynomial (Fin 2) ℚ) FractionRingMvPolynomialCarrier_7 (X 0) := by
  set S := MvPolynomial (Fin 2) ℚ
  set L := FractionRingMvPolynomialCarrier_7
  have hinj : Function.Injective (algebraMap S L) := IsFractionRing.injective S L
  have h0 : algebraMap S L (X 0) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]
    exact X_ne_zero 0
  have hunit : ∀ s : Submonoid.powers (X 0 : S), IsUnit (algebraMap S L s) := by
    rintro ⟨_, n, rfl⟩
    rw [isUnit_iff_ne_zero, map_pow]
    exact pow_ne_zero _ h0
  let φ : Localization.Away (X 0 : S) →+* L :=
    IsLocalization.lift (S := Localization.Away (X 0 : S)) hunit
  have hφ : Function.Injective φ := by
    refine (IsLocalization.lift_injective_iff (M := Submonoid.powers (X 0 : S))
      (S := Localization.Away (X 0 : S)) (hg := hunit)).mpr fun x y => ?_
    constructor
    · intro h
      rw [← IsLocalization.lift_eq (S := Localization.Away (X 0 : S)) hunit x, h,
        IsLocalization.lift_eq (S := Localization.Away (X 0 : S)) hunit y]
    · intro h
      rw [hinj h]
  refine ⟨φ.comp (algebraMap (HomogeneousLocalization.Away submoduleMvPolynomial_5 (X 0))
    (Localization.Away (X 0 : S))), fun a c h => HomogeneousLocalization.val_injective _ (hφ h), ?_⟩
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  simp only [pow_one]
  rw [mul_div_cancel₀ _ h0]

private theorem functionFieldEqAlgebraMap_2 [IsIntegral schemeInProof_2]
    [Nonempty (opensInProof_2 0)] :
    ∃ ι : schemeInProof_2.functionField →+* FractionRingMvPolynomialCarrier_7,
      ι functionFieldInProof_2 =
        algebraMap (MvPolynomial (Fin 2) ℚ) FractionRingMvPolynomialCarrier_7 (X 1) /
          algebraMap (MvPolynomial (Fin 2) ℚ) FractionRingMvPolynomialCarrier_7 (X 0) := by
  obtain ⟨ψ, hψ, hAddEqSubmodule⟩ := injectiveEqAlgebraMap_2
  have hU : IsAffineOpen (opensInProof_2 0) :=
    Proj.isAffineOpen_basicOpen submoduleMvPolynomial_5 (X 0) (mvPolynomialMembership_5 0) one_pos
  let _ := functionField_isFractionRing_of_isAffineOpen schemeInProof_2 (opensInProof_2 0) hU
  let e := (Proj.basicOpenIsoAway submoduleMvPolynomial_5 (X 0) (mvPolynomialMembership_5 0)
    one_pos).commRingCatIsoToRingEquiv
  refine ⟨IsFractionRing.lift (A := Γ(schemeInProof_2, opensInProof_2 0))
    (g := ψ.comp e.symm.toRingHom) (hψ.comp e.symm.injective), ?_⟩
  rw [← hAddEqSubmodule]
  change IsFractionRing.lift _ (algebraMap Γ(schemeInProof_2, opensInProof_2 0)
    schemeInProof_2.functionField (e (HomogeneousLocalization.Away.mk submoduleMvPolynomial_5
      (mvPolynomialMembership_5 0) 1 (X 1) (by simpa using mvPolynomialMembership_5 1)))) = _
  rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply]
  exact congr_arg ψ (e.symm_apply_apply _)

theorem functionFieldToAlgebra : IsIntegralSchemeCondition_2 := by
  intro _ _
  let := schemeFunctionField
  obtain ⟨ι, hι⟩ := functionFieldEqAlgebraMap_2
  let : Algebra schemeInProof_2.functionField FractionRingMvPolynomialCarrier_7 := ι.toAlgebra
  have : IsScalarTower ℚ schemeInProof_2.functionField FractionRingMvPolynomialCarrier_7 :=
    IsScalarTower.of_algebraMap_eq fun q => DFunLike.congr_fun (RingHom.ext_rat _
      ((algebraMap schemeInProof_2.functionField FractionRingMvPolynomialCarrier_7).comp
        (algebraMap ℚ schemeInProof_2.functionField))) q
  intro hD
  apply kaehlerDifferentialNeZero_4
  rw [← hι]
  have := KaehlerDifferential.map_D ℚ ℚ schemeInProof_2.functionField FractionRingMvPolynomialCarrier_7
    functionFieldInProof_2
  rw [hD, map_zero] at this
  exact this.symm

end Arithmetic.V.SchemeSetting
