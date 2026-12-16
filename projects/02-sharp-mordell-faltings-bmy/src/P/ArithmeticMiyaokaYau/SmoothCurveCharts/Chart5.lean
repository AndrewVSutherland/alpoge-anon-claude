import P.ArithmeticMiyaokaYau.SmoothCurveCharts.SMemEval
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting.reduceSpecIdentity
open CategoryTheory AlgebraicGeometry SmoothCurve

lemma basicOpenIffPrimeIdealOf_2 {X : Scheme} {U : X.Opens} (hU : IsAffineOpen U) (y : U) (a : Γ(X, U)) :
    (y : X) ∈ X.basicOpen a ↔ a ∉ (hU.primeIdealOf y).asIdeal := by
  let p : Spec Γ(X, U) := hU.primeIdealOf y
  have hp : hU.fromSpec p = y := hU.fromSpec_primeIdealOf y
  rw [← hp]
  change p ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen a ↔ _
  rw [hU.fromSpec_preimage_basicOpen]
  exact PrimeSpectrum.mem_basicOpen _ _

lemma genericPointMemU {X : Scheme} [IsIntegral X] (W : X.Opens) (y : X) (hy : y ∈ W) : genericPoint X ∈ W :=
  ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr ⟨y, trivial, hy⟩

lemma algebraMapEqPresheaf_2 {X : Scheme} [IsIntegral X] (W : X.Opens) (y : X) (hy : y ∈ W) (g : Γ(X, W)) :
    algebraMap (X.presheaf.stalk y) X.functionField ((X.presheaf.germ W y hy).hom g) =
      (X.presheaf.germ W (genericPoint X) (genericPointMemU W y hy)).hom g :=
  TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hy ((genericPoint_spec X).specializes trivial) g

theorem chartImpl (evalEqPow : CMFieldPropertiesCentreSmoothCurve_2) {E A : Type} [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
    [IsFractionRing A E] (C : SmoothCurve E) [Algebra A C.field] [IsScalarTower A E C.field] {𝒳 : Scheme.{0}}
    [IsIntegral 𝒳] (f : 𝒳 ⟶ Spec (.of A)) (e : 𝒳.functionField ≃+* C.field)
    (he : ∀ a, e (constants f a) = algebraMap A C.field a) (U : 𝒳.Opens) (δ : Γ(𝒳, U) → Γ(𝒳, U))
    (hc : IsChart f U δ) (y : 𝒳) (hy : y ∈ U) :
    (f.stalkMap y).hom.FormallySmooth ↔ ∃ a, y ∈ 𝒳.basicOpen (δ a) := by
  obtain ⟨V, h, hU, hV, d, hNatDegreeBound_3, hd, -⟩ := hc
  let unitGt : U := ⟨y, hy⟩
  have hfy : f y ∈ V := h hy
  let specInProof_18 : V := ⟨f y, hfy⟩
  let R := Γ(Spec (.of A), V)
  let B := Γ(𝒳, U)
  let S := 𝒳.presheaf.stalk (unitGt : 𝒳)
  let subsemiringMvPolynomial := (Spec (.of A)).presheaf.stalk (specInProof_18 : Spec (.of A))
  let RelativeInequalityAt := Γ(Spec (.of A), ⊤)
  letI : Algebra R B := (f.appLE V U h).hom.toAlgebra
  letI : Algebra B S := (𝒳.presheaf.germ U y hy).hom.toAlgebra
  letI : Algebra R subsemiringMvPolynomial := ((Spec (.of A)).presheaf.germ V (f y) hfy).hom.toAlgebra
  have : IsLocalization.AtPrime S (hU.primeIdealOf unitGt).asIdeal := hU.isLocalization_stalk unitGt
  have : IsLocalization.AtPrime subsemiringMvPolynomial (hV.primeIdealOf specInProof_18).asIdeal := hV.isLocalization_stalk specInProof_18
  letI : Algebra subsemiringMvPolynomial S := (f.stalkMap y).hom.toAlgebra
  letI : Algebra R S := ((algebraMap B S).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R subsemiringMvPolynomial S := IsScalarTower.of_algebraMap_eq (fun r => by
    change (𝒳.presheaf.germ U y hy).hom ((f.appLE V U h).hom r) =
      (f.stalkMap y).hom (((Spec (.of A)).presheaf.germ V (f y) hfy).hom r)
    rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply,
      TopCat.Presheaf.germ_res_apply])
  letI : Algebra S C.field := (e.toRingHom.comp (algebraMap S 𝒳.functionField)).toAlgebra
  have : IsFractionRing S C.field :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors S) (AlgEquiv.ofRingEquiv (f := e) (fun _ => rfl))
  letI : Algebra subsemiringMvPolynomial C.field := ((algebraMap S C.field).comp (algebraMap subsemiringMvPolynomial S)).toAlgebra
  have : IsScalarTower subsemiringMvPolynomial S C.field := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A RelativeInequalityAt := (Scheme.ΓSpecIso (.of A)).inv.hom.toAlgebra
  letI : Algebra RelativeInequalityAt subsemiringMvPolynomial := ((Spec (.of A)).presheaf.germ ⊤ (f y) trivial).hom.toAlgebra
  letI : Algebra A subsemiringMvPolynomial := ((algebraMap RelativeInequalityAt subsemiringMvPolynomial).comp (algebraMap A RelativeInequalityAt)).toAlgebra
  have : IsScalarTower A RelativeInequalityAt subsemiringMvPolynomial := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FormallyUnramified A RelativeInequalityAt := Algebra.FormallyUnramified.of_surjective (Algebra.ofId A RelativeInequalityAt)
    (fun x => ⟨(Scheme.ΓSpecIso (.of A)).hom x, by
      change (Scheme.ΓSpecIso (.of A)).inv.hom ((Scheme.ΓSpecIso (.of A)).hom.hom x) = x
      simp⟩)
  have : IsLocalization.AtPrime subsemiringMvPolynomial ((isAffineOpen_top (Spec (.of A))).primeIdealOf ⟨f y, trivial⟩).asIdeal :=
    (isAffineOpen_top (Spec (.of A))).isLocalization_stalk ⟨f y, trivial⟩
  have : Algebra.FormallyEtale RelativeInequalityAt subsemiringMvPolynomial := Algebra.FormallyEtale.of_isLocalization
    ((isAffineOpen_top (Spec (.of A))).primeIdealOf ⟨f y, trivial⟩).asIdeal.primeCompl
  have : Algebra.FormallyUnramified A subsemiringMvPolynomial := Algebra.FormallyUnramified.comp A RelativeInequalityAt subsemiringMvPolynomial
  have : IsScalarTower A subsemiringMvPolynomial C.field := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [← he a]
    change e _ = e (algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField ((f.stalkMap y).hom
      (((Spec (.of A)).presheaf.germ ⊤ (f y) trivial).hom ((Scheme.ΓSpecIso (.of A)).inv.hom a))))
    have h1 := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a)) (Scheme.Hom.germ_stalkMap f ⊤ y trivial)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
    rw [h1]
    exact congrArg e (algebraMapEqPresheaf_2 (X := 𝒳) (f ⁻¹ᵁ ⊤) y trivial _).symm)
  have hE : Module.finrank C.field Ω[C.field⁄E] = 1 := by
    obtain ⟨-, ⟨t, ht⟩, hbij⟩ := evalEqPow.mvPolynomialInProof_17 E C.field (evalEqPow.fieldInProof_4 E C).1
    exact finrankEqOne E C.field t (hbij t ht)
  have key := sMemEval A R subsemiringMvPolynomial B S C.field E (hV.primeIdealOf specInProof_18).asIdeal.primeCompl (hU.primeIdealOf unitGt).asIdeal hE
    evalEqPow.rank evalEqPow.integralInProof_18 d hd
  refine key.trans ?_
  simp only [← hNatDegreeBound_3]
  exact exists_congr fun a => (basicOpenIffPrimeIdealOf_2 hU unitGt (d a)).symm

end Arithmetic.Parshin.SchemeSetting.reduceSpecIdentity
