import P.ArithmeticHyperbolicity.StalksLocalRings.StalkIdeal
import P.ArithmeticHyperbolicity.StalksLocalRings.ResolutionDenseSmoothLocusOf

noncomputable section

open CategoryTheory AlgebraicGeometry Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.Log.StalkMapStalkTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem specCommRingCat_7 (A : Subalgebra k K) (q : PrimeSpectrum A) :
    (Spec.map (CommRingCat.ofHom A.val.toRingHom)).base (specCommRingCat K) ⤳ q := by
  refine (PrimeSpectrum.le_iff_specializes (R := A) _ q).mp ?_
  intro a ha
  have ha' : A.val.toRingHom a ∈ IsLocalRing.maximalIdeal K := ha
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not] at ha'
  have : a = 0 := Subtype.ext ha'
  rw [this]
  exact q.asIdeal.zero_mem

theorem baseConditionSpec (A : Subalgebra k K) :
    BaseCondition_2 (Spec.map (CommRingCat.ofHom A.val.toRingHom)) :=
  fun q => specCommRingCat_7 A q

theorem injectivePresheaf {X : Scheme.{0}} [IsIntegral X] {x y : X} (h : y ⤳ x) :
    Function.Injective (X.presheaf.stalkSpecializes h).hom := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  obtain ⟨U, hxU, a, rfl⟩ := X.presheaf.exists_germ_eq s
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes] at hs
  have ha : a = 0 :=
    germ_injective_of_isIntegral X y (h.mem_open U.isOpen hxU) (by rw [hs, map_zero])
  rw [ha, map_zero]

theorem closureEqUniv_2 {X : Scheme.{0}} {η : Spec (CommRingCat.of K) ⟶ X}
    (hη : BaseCondition_2 η) : closure {η.base (specCommRingCat K)} = (Set.univ : Set X) :=
  Set.eq_univ_of_forall fun x => specializes_iff_mem_closure.mp (hη x)

theorem algebraMapEqY_6 (y : K) :
    localizationAtPrime_4 (algebraMap K (Localization.AtPrime (specCommRingCat K).asIdeal) y) = y :=
  IsLocalization.lift_eq _ _

theorem specEqPresheafStalk (A : Subalgebra k K) (q : PrimeSpectrum A)
    (s : (Spec (CommRingCat.of A)).presheaf.stalk q) :
    localizationAtPrime A q ((Spec.stalkIso (CommRingCat.of A) q).hom s) =
      presheafStalk_2 (Spec.map (CommRingCat.ofHom A.val.toRingHom)) (baseConditionSpec A) q s := by
  suffices H : localizationAtPrime A q = (presheafStalk_2 (Spec.map (CommRingCat.ofHom A.val.toRingHom))
      (baseConditionSpec A) q).comp (Spec.stalkIso (CommRingCat.of A) q).inv.hom by
    rw [H, RingHom.comp_apply, ← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
  refine IsLocalization.ringHom_ext q.asIdeal.primeCompl (RingHom.ext fun a => ?_)
  rw [RingHom.comp_apply, algebraMapEqA_2, RingHom.comp_apply, RingHom.comp_apply]
  set φ := CommRingCat.ofHom A.val.toRingHom
  set u := (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a
  have h1 : (Spec.stalkIso (CommRingCat.of A) q).inv.hom (algebraMap A _ a) =
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial).hom u :=
    congrArg (fun g => g.hom a) (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of A) (x := q))
  have h2 : ((Spec (CommRingCat.of A)).presheaf.stalkSpecializes (baseConditionSpec A q)).hom
      (((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial).hom u) =
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ ((Spec.map φ).base (specCommRingCat K)) trivial).hom u :=
    congrArg (fun g => g.hom u)
      (TopCat.Presheaf.germ_stalkSpecializes (Spec (CommRingCat.of A)).presheaf (U := ⊤)
        (show q ∈ (⊤ : (Spec (CommRingCat.of A)).Opens) from trivial) (baseConditionSpec A q))
  have h3 := Scheme.localRingHom_comp_stalkIso_apply φ (specCommRingCat K)
    (((Spec (CommRingCat.of A)).presheaf.germ ⊤ ((Spec.map φ).base (specCommRingCat K)) trivial).hom u)
  have h4 : (Spec.stalkIso (CommRingCat.of A) (PrimeSpectrum.comap φ.hom (specCommRingCat K))).hom
      (((Spec (CommRingCat.of A)).presheaf.germ ⊤ ((Spec.map φ).base (specCommRingCat K)) trivial).hom u) =
      algebraMap A _ ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom u) :=
    congrArg (fun g => g.hom u) (Spec.germ_stalkMapIso_hom (R := CommRingCat.of A)
      (x := PrimeSpectrum.comap φ.hom (specCommRingCat K)))
  have h5 : (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom u = a :=
    congrArg (fun g => g.hom a) (Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id
  change (a : K) = localizationAtPrime_4 ((Spec.stalkIso (CommRingCat.of K) (specCommRingCat K)).hom.hom
    (((Spec.map φ).stalkMap (specCommRingCat K)).hom
      (((Spec (CommRingCat.of A)).presheaf.stalkSpecializes (baseConditionSpec A q)).hom
        ((Spec.stalkIso (CommRingCat.of A) q).inv.hom (algebraMap A _ a)))))
  erw [h1, h2, ← h3, Iso.inv_hom_id_apply, h4, h5, Localization.localRingHom_to_map]
  exact (algebraMapEqY_6 _).symm

theorem baseCondition_5 {Y : Model k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X}
    (hι : IsOpenImmersionSpecCondition Y f η ι) : BaseCondition_2 η := by
  obtain ⟨hb, hcov, -⟩ := hι
  intro x
  obtain ⟨b, q, rfl⟩ := hcov x
  rw [← (hb b).2.2, Scheme.Hom.comp_apply]
  exact (ι b).base.hom.map_specializes (specCommRingCat_7 (Y.chartImpl b) q)

theorem isIntegralInProof_88 {Y : Model k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    {ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X} (hι : IsOpenImmersionSpecCondition Y f η ι) : IsIntegral X := by
  have hgen := baseCondition_5 hι
  obtain ⟨-, -, hred, -⟩ := CompactSpaceResolutionTheory.locallyOfFiniteTypeQuasiCompact (Y := Y) (f := f) ⟨ι, η, hι⟩
  have : IrreducibleSpace X := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← closureEqUniv_2 hgen]
    exact isIrreducible_singleton.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced X

theorem injectivePresheafStalk {X : Scheme.{0}} [IsIntegral X] (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : BaseCondition_2 η) (x : X) : Function.Injective (presheafStalk_2 η hη x) := by
  have hfieldImpl : IsField (X.presheaf.stalk (η.base (specCommRingCat K))) :=
    isField_stalk_of_closure_mem_irreducibleComponents X _ (by
      simp [closureEqUniv_2 hη, irreducibleComponents_eq_singleton])
  let _ := hfieldImpl.toField
  have h1 : Function.Injective
      (localizationAtPrime_4.comp (η.stalkMap (specCommRingCat K) ≫ (Spec.stalkIso _ _).hom).hom) :=
    RingHom.injective _
  exact h1.comp (injectivePresheaf (hη x))

theorem presheafStalkIdentity {X X' : Scheme.{0}} (π : X' ⟶ X) {η : Spec (CommRingCat.of K) ⟶ X}
    {η' : Spec (CommRingCat.of K) ⟶ X'} (hη : BaseCondition_2 η) (existsCongr : BaseCondition_2 η') (h : η' ≫ π = η)
    (x' : X') (r : X.presheaf.stalk (π.base x')) :
    presheafStalk_2 η' existsCongr x' ((π.stalkMap x').hom r) = presheafStalk_2 η hη (π.base x') r := by
  subst h
  have key : X.presheaf.stalkSpecializes (hη (π.base x')) ≫ (η' ≫ π).stalkMap (specCommRingCat K) =
      π.stalkMap x' ≫ X'.presheaf.stalkSpecializes (existsCongr x') ≫ η'.stalkMap (specCommRingCat K) := by
    rw [Scheme.Hom.stalkMap_comp, ← Category.assoc]
    exact (congrArg (· ≫ η'.stalkMap (specCommRingCat K))
      (Scheme.Hom.stalkSpecializes_stalkMap π _ _ (existsCongr x'))).trans (Category.assoc _ _ _)
  change localizationAtPrime_4 ((π.stalkMap x' ≫ X'.presheaf.stalkSpecializes (existsCongr x') ≫
      η'.stalkMap (specCommRingCat K) ≫ (Spec.stalkIso _ _).hom).hom r) =
    localizationAtPrime_4 ((X.presheaf.stalkSpecializes (hη (π.base x')) ≫ (η' ≫ π).stalkMap (specCommRingCat K) ≫
      (Spec.stalkIso _ _).hom).hom r)
  rw [← Category.assoc (X.presheaf.stalkSpecializes _), key]
  simp only [Category.assoc]

theorem chartEqPresheafStalk {Y : Model k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X}
    (hι : IsOpenImmersionSpecCondition Y f η ι) (hη : BaseCondition_2 η) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.chartImpl b))
    (x : X) (hx : (ι b).base q = x) : ∃ e : X.presheaf.stalk x ≃+* Localization.AtPrime q.asIdeal,
      ∀ r, localizationAtPrime (Y.chartImpl b) q (e r) = presheafStalk_2 η hη x r := by
  subst hx
  obtain ⟨hb, -, -⟩ := hι
  have := (hb b).1
  have : IsIso ((ι b).stalkMap q) :=
    (fun y => (inferInstance : IsIso ((ι b).stalkMap y))) q
  refine ⟨(asIso ((ι b).stalkMap q) ≪≫
    Spec.stalkIso (CommRingCat.of (Y.chartImpl b)) q).commRingCatIsoToRingEquiv, fun r => ?_⟩
  rw [← presheafStalkIdentity (ι b) hη (baseConditionSpec (Y.chartImpl b)) (hb b).2.2 q r]
  exact specEqPresheafStalk (Y.chartImpl b) q _

end Arithmetic.Hyperbolic.Log.StalkMapStalkTheory
