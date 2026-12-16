import P.ArithmeticHyperbolicity.LogGeneralType.BirationalData

noncomputable section

open CategoryTheory AlgebraicGeometry Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.Log.StalkMapStalkTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def IsOpenImmersionSpecCondition (Y : Model k K) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k))
    (η : Spec (CommRingCat.of K) ⟶ X) (ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X) : Prop :=
  (∀ b, IsOpenImmersion (ι b) ∧ ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.chartImpl b))) ∧
    Spec.map (CommRingCat.ofHom (Y.chartImpl b).val.toRingHom) ≫ ι b = η) ∧
  (∀ x : X, ∃ b q, (ι b).base q = x) ∧
  ∀ b c (q : PrimeSpectrum (Y.chartImpl b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
    (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.chartImpl b) ∉ q.asIdeal

theorem iffIff_25 {Y : Model k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} : SpecCommRingCatCondition_2 Y f η ↔ ∃ ι, IsOpenImmersionSpecCondition Y f η ι := Iff.rfl

variable (K) in
abbrev specCommRingCat : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K

def BaseCondition_2 {X : Scheme.{0}} (η : Spec (CommRingCat.of K) ⟶ X) : Prop :=
  ∀ x : X, η.base (specCommRingCat K) ⤳ x

theorem isUnitToRingHom {A : Subalgebra k K} (q : PrimeSpectrum A) (s : q.asIdeal.primeCompl) :
    IsUnit (A.val.toRingHom s) := by
  refine isUnit_iff_ne_zero.mpr fun h => s.2 ?_
  have : (s : A) = 0 := Subtype.ext h
  rw [this]
  exact q.asIdeal.zero_mem

def localizationAtPrime (A : Subalgebra k K) (q : PrimeSpectrum A) : Localization.AtPrime q.asIdeal →+* K :=
  IsLocalization.lift (M := q.asIdeal.primeCompl) (g := A.val.toRingHom) (isUnitToRingHom q)

def localizationAtPrime_4 : Localization.AtPrime (specCommRingCat K).asIdeal →+* K :=
  IsLocalization.lift (M := (specCommRingCat K).asIdeal.primeCompl) (g := RingHom.id K) fun s =>
    isUnit_iff_ne_zero.mpr fun h => s.2 (by
      have h' : (s : K) = 0 := h
      simp only [h']
      exact Ideal.zero_mem _)

def presheafStalk_2 {X : Scheme.{0}} (η : Spec (CommRingCat.of K) ⟶ X) (hη : BaseCondition_2 η) (x : X) :
    X.presheaf.stalk x →+* K :=
  localizationAtPrime_4.comp ((X.presheaf.stalkSpecializes (hη x)) ≫ η.stalkMap (specCommRingCat K) ≫
    (Spec.stalkIso _ _).hom).hom

def stalkIdeal {X : Scheme.{0}} (I : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  Ideal.span {r | ∃ (U : X.affineOpens) (hx : x ∈ U.1) (a : Γ(X, U.1)), a ∈ I.ideal U ∧
    (X.presheaf.germ U.1 x hx).hom a = r}

theorem algebraMapEqA_2 (A : Subalgebra k K) (q : PrimeSpectrum A) (a : A) :
    localizationAtPrime A q (algebraMap A _ a) = a :=
  IsLocalization.lift_eq _ _

end Arithmetic.Hyperbolic.Log.StalkMapStalkTheory
