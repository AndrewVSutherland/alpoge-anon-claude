import P.ArithmeticMiyaokaYau.SmoothCurveCharts.Chart5
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting.reduceSpecIdentity
open CategoryTheory AlgebraicGeometry

theorem stalkMapFormallySmooth_2 {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] (x : X) :
    (f.stalkMap x).hom.FormallySmooth := by
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (x := f x) (U := ⊤) trivial
  have hxf : x ∈ f ⁻¹ᵁ V := hxV
  obtain ⟨W, hW, hxW, hBotDistinct_2⟩ := exists_isAffineOpen_mem_and_subset hxf
  have hWV : W ≤ f ⁻¹ᵁ V := hBotDistinct_2
  let formallySmoothInProof_10 : W := ⟨x, hxW⟩
  let formallySmoothInProof_11 : V := ⟨f x, hxV⟩
  let R := Γ(Y, V)
  let B := Γ(X, W)
  let S := X.presheaf.stalk (formallySmoothInProof_10 : X)
  let subsemiringMvPolynomial := Y.presheaf.stalk (formallySmoothInProof_11 : Y)
  letI : Algebra R B := (f.appLE V W hWV).hom.toAlgebra
  letI : Algebra B S := (X.presheaf.germ W x hxW).hom.toAlgebra
  letI : Algebra R subsemiringMvPolynomial := (Y.presheaf.germ V (f x) hxV).hom.toAlgebra
  have : IsLocalization.AtPrime S (hW.primeIdealOf formallySmoothInProof_10).asIdeal := hW.isLocalization_stalk formallySmoothInProof_10
  have : IsLocalization.AtPrime subsemiringMvPolynomial (hV.primeIdealOf formallySmoothInProof_11).asIdeal := hV.isLocalization_stalk formallySmoothInProof_11
  letI : Algebra subsemiringMvPolynomial S := (f.stalkMap x).hom.toAlgebra
  letI : Algebra R S := ((algebraMap B S).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R subsemiringMvPolynomial S := IsScalarTower.of_algebraMap_eq (fun r => by
    change (X.presheaf.germ W x hxW).hom ((f.appLE V W hWV).hom r) =
      (f.stalkMap x).hom ((Y.presheaf.germ V (f x) hxV).hom r)
    rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply,
      TopCat.Presheaf.germ_res_apply])
  have : Algebra.FormallySmooth R B := (Smooth.smooth_appLE f hV hW hWV).formallySmooth
  have : Algebra.FormallySmooth B S := Algebra.FormallySmooth.of_isLocalization (hW.primeIdealOf formallySmoothInProof_10).asIdeal.primeCompl
  have : Algebra.FormallySmooth R S := Algebra.FormallySmooth.comp R B S
  exact Algebra.FormallySmooth.localization_base (hV.primeIdealOf formallySmoothInProof_11).asIdeal.primeCompl

end Arithmetic.Parshin.SchemeSetting.reduceSpecIdentity
