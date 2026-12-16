module
public import P.VarietiesOverNumberFields.ProjBasicOpens.NumberFieldAbcStatementCondition
public import P.VarietiesOverNumberFields.ProjBasicOpens.AlgebraMapPresheaf
public import P.VarietiesOverNumberFields.ProjBasicOpens.ProjMemBasicOpen
public import P.VarietiesOverNumberFields.ProjBasicOpens.UnfoldFunctionField
public import P.VarietiesOverNumberFields.ProjBasicOpens.FunctionFieldToAlgebra

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry SchemeToBaseSpecToBaseData

attribute [-instance] SchemeToBaseSpecToBaseData.instCharZeroAdjoinRoot

private lemma exteriorPowerIdentity_19 {k K : Type} [Field k] [Field K] [Algebra k K] (c : K)
    (v : Ω[K⁄k]) :
    c • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => v) =
      exteriorPower.ιMulti K 1 (fun _ : Fin 1 => c • v) := by
  apply (exteriorPower.oneEquiv K Ω[K⁄k]).injective
  rw [map_smul, exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti]

private lemma exteriorPowerIdentity_17 {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (ht : t ≠ 0) (ht1Impl : t - 1 ≠ 0) :
    (t * (t - 1)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t * (t - 1))⁻¹ • KaehlerDifferential.D k K t) =
      (1 : K) • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t) := by
  rw [exteriorPowerIdentity_19, exteriorPowerIdentity_19, smul_smul, mul_inv_cancel₀ (mul_ne_zero ht ht1Impl)]

private lemma exteriorPowerIdentity_10 {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (ht1Impl : t - 1 ≠ 0) :
    (t * (t - 1)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t - 1)⁻¹ • KaehlerDifferential.D k K t) =
      t • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t) := by
  rw [exteriorPowerIdentity_19, exteriorPowerIdentity_19, smul_smul, mul_assoc, mul_inv_cancel₀ ht1Impl, mul_one]

private lemma exteriorPowerIdentity_4 {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (ht : t ≠ 0) (ht1Impl : t - 1 ≠ 0) :
    (t⁻¹ * (1 - t⁻¹)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t * (t - 1))⁻¹ • KaehlerDifferential.D k K t) =
      (-t⁻¹) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => KaehlerDifferential.D k K t⁻¹) := by
  rw [exteriorPowerIdentity_19, exteriorPowerIdentity_19, Derivation.leibniz_inv, smul_smul, smul_smul]
  congr 2
  funext
  congr 1
  field_simp

private lemma exteriorPowerIdentity_12 {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (ht : t ≠ 0) (ht1Impl : t - 1 ≠ 0) :
    (t⁻¹ * (1 - t⁻¹)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t - 1)⁻¹ • KaehlerDifferential.D k K t) =
      (-1 : K) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => KaehlerDifferential.D k K t⁻¹) := by
  rw [exteriorPowerIdentity_19, exteriorPowerIdentity_19, Derivation.leibniz_inv, smul_smul, smul_smul]
  congr 2
  funext
  congr 1
  field_simp

private lemma coordNeZero_4 : coordInProof_5 - 1 ≠ 0 := by
  intro h
  have h1 : coordInProof_5 = 1 := sub_eq_zero.mp h
  apply functionFieldToAlgebra
  change KaehlerDifferential.D ℚ toBaseDim.K coordInProof_5 = 0
  rw [h1]
  exact Derivation.map_one_eq_zero _

private lemma mvPolynomialEqMul_13 {A : Type} [CommRing A] [Algebra ℚ A] (f : Fin 2 → A) :
    MvPolynomial.aeval f
        (mvPolynomialInProof_163.map (algebraMap (NumberField.RingOfIntegers ℚ) ℚ)) =
      f 0 * f 1 * (f 1 - f 0) := by
  simp [mvPolynomialInProof_163]

private lemma functionFieldInProof_7 :
    aevalCoord 0 = coordInProof_5 * (coordInProof_5 - 1) := by
  refine (mvPolynomialEqMul_13 (A := toBaseDim.K)
    (fun i => functionFieldInProof_5 i / functionFieldInProof_5 0)).trans ?_
  change (1 : toBaseDim.K) / 1 * (coordInProof_5 / 1) * (coordInProof_5 / 1 - 1 / 1) = _
  ring

private lemma functionFieldAevalCoord :
    aevalCoord 1 = coordInProof_5⁻¹ * (1 - coordInProof_5⁻¹) := by
  have ht : coordInProof_5 ≠ 0 := unfoldFunctionField
  refine (mvPolynomialEqMul_13 (A := toBaseDim.K)
    (fun i => functionFieldInProof_5 i / functionFieldInProof_5 1)).trans ?_
  change (1 : toBaseDim.K) / coordInProof_5 * (coordInProof_5 / coordInProof_5) *
    (coordInProof_5 / coordInProof_5 - 1 / coordInProof_5) = _
  rw [div_self ht, one_div, mul_one]

theorem coordRegAt : DimCondition_6 := by
  intro heq i x
  have ht : coordInProof_5 ≠ 0 := unfoldFunctionField
  have ht1Impl : coordInProof_5 - 1 ≠ 0 := coordNeZero_4
  rcases projMemBasicOpen x with hx | hx
  · obtain ⟨h, hI, hg⟩ := heq 0
    obtain ⟨s, hs⟩ : RegAt (X := schemeInProof_2) x functionFieldInProof_2 :=
      (algebraMapPresheaf x).1.1 hx
    have hs' : algebraMap (toBaseDim.X.presheaf.stalk x) toBaseDim.K s =
        coordInProof_5 := hs
    refine ⟨0, hx, affineOpensInProof 0, hx, h, hI, ?_⟩
    have hg' : algebraMap (toBaseDim.X.presheaf.stalk x) toBaseDim.K
        (toBaseDim.X.presheaf.germ (affineOpensInProof 0).1 x hx h) =
        coordInProof_5 * (coordInProof_5 - 1) := (hg x hx).trans functionFieldInProof_7
    rw [hg', pow_zero, mul_one]
    fin_cases i
    · refine ⟨1, fun _ => 1, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, map_one, hs']
      exact exteriorPowerIdentity_17 (k := ℚ) coordInProof_5 ht ht1Impl
    · refine ⟨1, fun _ => s, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, hs']
      exact exteriorPowerIdentity_10 (k := ℚ) coordInProof_5 ht1Impl
  · obtain ⟨h, hI, hg⟩ := heq 1
    obtain ⟨s, hs⟩ : RegAt (X := schemeInProof_2) x functionFieldInProof_2⁻¹ :=
      (algebraMapPresheaf x).2.1 hx
    have hs' : algebraMap (toBaseDim.X.presheaf.stalk x) toBaseDim.K s =
        coordInProof_5⁻¹ := hs
    refine ⟨1, hx, affineOpensInProof 1, hx, h, hI, ?_⟩
    have hg' : algebraMap (toBaseDim.X.presheaf.stalk x) toBaseDim.K
        (toBaseDim.X.presheaf.germ (affineOpensInProof 1).1 x hx h) =
        coordInProof_5⁻¹ * (1 - coordInProof_5⁻¹) := (hg x hx).trans functionFieldAevalCoord
    rw [hg', pow_zero, mul_one]
    have hns : algebraMap (toBaseDim.X.presheaf.stalk x) toBaseDim.K (-s) =
        -coordInProof_5⁻¹ :=
      ((algebraMap (toBaseDim.X.presheaf.stalk x) toBaseDim.K).map_neg
        s).trans (congrArg Neg.neg hs')
    fin_cases i
    · refine ⟨1, fun _ => -s, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, hns, hs']
      exact exteriorPowerIdentity_4 (k := ℚ) coordInProof_5 ht ht1Impl
    · refine ⟨1, fun _ => -1, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, map_neg, map_one, hs']
      exact exteriorPowerIdentity_12 (k := ℚ) coordInProof_5 ht ht1Impl

end Arithmetic.V.SchemeSetting
