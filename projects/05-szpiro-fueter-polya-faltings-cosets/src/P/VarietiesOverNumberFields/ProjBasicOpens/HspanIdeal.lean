module
public import P.VarietiesOverNumberFields.ProjBasicOpens.NumberFieldAbcStatementCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry NumberField

attribute [-instance] SchemeToBaseSpecToBaseData.instCharZeroAdjoinRoot

private lemma mvPolynomialIsHomogeneous_73 :
    mvPolynomialInProof_163.IsHomogeneous 3 :=
  ((MvPolynomial.isHomogeneous_X (𝓞 ℚ) (0 : Fin 2)).mul
    (MvPolynomial.isHomogeneous_X (𝓞 ℚ) (1 : Fin 2))).mul
    ((MvPolynomial.isHomogeneous_X (𝓞 ℚ) (1 : Fin 2)).sub
      (MvPolynomial.isHomogeneous_X (𝓞 ℚ) (0 : Fin 2)))

private lemma presheafMemIsLocalRing_2 {X : Scheme} (D : X.IdealSheafData) {x : X}
    (hxD : x ∈ D.support) {U : X.affineOpens} (hxU : x ∈ U.1) {f : Γ(X, U.1)}
    (hf : f ∈ D.ideal U) :
    X.presheaf.germ U.1 x hxU f ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Scheme.mem_basicOpen X f x hxU]
  exact (Scheme.mem_zeroLocus_iff X _ x).1 ((D.mem_support_iff_of_mem hxU).1 hxD) f hf

theorem hspanIdeal_3 : ArithmeticSchemeSettingCondition_10 := by
  intro hEqImpl
  refine ⟨⟨3, mvPolynomialIsHomogeneous_73⟩, ?_⟩
  intro x hx b hb
  obtain ⟨h, hspanImpl, hvalImpl⟩ := hEqImpl b
  have hmem : h ∈ idealSheafData_2.ideal (affineOpensInProof b) :=
    hspanImpl ▸ Ideal.subset_span rfl
  exact ⟨_, presheafMemIsLocalRing_2 idealSheafData_2 hx hb hmem, hvalImpl x hb⟩

end Arithmetic.V.SchemeSetting
