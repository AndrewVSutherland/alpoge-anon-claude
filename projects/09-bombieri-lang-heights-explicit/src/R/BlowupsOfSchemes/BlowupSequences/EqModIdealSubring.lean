import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.AffineBlowup
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.BlowupsOfSchemes.BlowupSequences.AffineBlowupCartier
import R.BlowupsOfSchemes.BlowupSequences.AffineBlowupChartPreimages
import R.BlowupsOfSchemes.BlowupSequences.ReesGrading
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace FunctorialResolution

universe u

section opensFunctorInProof

variable {B A : Type u} [CommRing B] [CommRing A]

def eqModIdealSet (f g : B →+* A) (J : Ideal A) : Set B := {b | f b - g b ∈ J}

theorem eqModIdealSetIffSub (f g : B →+* A) (J : Ideal A) (b : B) :
    b ∈ eqModIdealSet f g J ↔ f b - g b ∈ J := Iff.rfl

private theorem one_mem_eqModIdealSet (f g : B →+* A) (J : Ideal A) :
    (1 : B) ∈ eqModIdealSet f g J := by
  show f 1 - g 1 ∈ J
  rw [map_one, map_one, sub_self]
  exact J.zero_mem

private theorem zero_mem_eqModIdealSet (f g : B →+* A) (J : Ideal A) :
    (0 : B) ∈ eqModIdealSet f g J := by
  show f 0 - g 0 ∈ J
  rw [map_zero, map_zero, sub_self]
  exact J.zero_mem

private theorem add_mem_eqModIdealSet (f g : B →+* A) (J : Ideal A) {x y : B}
    (hx : x ∈ eqModIdealSet f g J) (hy : y ∈ eqModIdealSet f g J) : x + y ∈ eqModIdealSet f g J := by
  show f (x + y) - g (x + y) ∈ J
  rw [map_add, map_add]
  have hrw : f x + f y - (g x + g y) = (f x - g x) + (f y - g y) := by ring
  rw [hrw]
  exact J.add_mem hx hy

private theorem neg_mem_eqModIdealSet (f g : B →+* A) (J : Ideal A) {x : B}
    (hx : x ∈ eqModIdealSet f g J) : -x ∈ eqModIdealSet f g J := by
  show f (-x) - g (-x) ∈ J
  rw [map_neg, map_neg]
  have hrw : -f x - -g x = -(f x - g x) := by ring
  rw [hrw]
  exact J.neg_mem hx

private theorem mul_mem_eqModIdealSet (f g : B →+* A) (J : Ideal A) {x y : B}
    (hx : x ∈ eqModIdealSet f g J) (hy : y ∈ eqModIdealSet f g J) : x * y ∈ eqModIdealSet f g J := by
  show f (x * y) - g (x * y) ∈ J
  rw [map_mul, map_mul]
  have hrw : f x * f y - g x * g y = f x * (f y - g y) + (f x - g x) * g y := by ring
  rw [hrw]
  exact J.add_mem (J.mul_mem_left _ hy) (J.mul_mem_right _ hx)

def eqModIdealSubring (f g : B →+* A) (J : Ideal A) : Subring B where
  carrier := eqModIdealSet f g J
  one_mem' := one_mem_eqModIdealSet f g J
  zero_mem' := zero_mem_eqModIdealSet f g J
  add_mem' := add_mem_eqModIdealSet f g J
  neg_mem' := neg_mem_eqModIdealSet f g J
  mul_mem' := mul_mem_eqModIdealSet f g J

theorem sub_mem_ideal_of_subring_closure_eq_top (f g : B →+* A) (J : Ideal A) (S : Set B)
    (hS : Subring.closure S = ⊤) (hmem : ∀ b ∈ S, f b - g b ∈ J) (b : B) :
    f b - g b ∈ J := by
  have hsub : Subring.closure S ≤ eqModIdealSubring f g J :=
    Subring.closure_le.mpr (fun x hx => hmem x hx)
  rw [hS] at hsub
  exact hsub (Subring.mem_top b)

end opensFunctorInProof

private theorem eq_mul_pow_zero {M : Type u} [CommRing M] (x c : M) : x = x * c ^ 0 := by ring

private theorem mul_add_mul_eq_add_mul {M : Type u} [CommRing M] (x y c : M) :
    x * c + y * c = (x + y) * c := by ring

private theorem self_sub_self_eq_zero {M : Type u} [CommRing M] (x : M) : x - x = 0 := by ring

private theorem localization_mk_eq_mk_one_of_eq_mul {M : Type u} [CommMonoid M] {S : Submonoid M}
    (x y d : M) (hd : d ∈ S) (h : x = d * y) :
    Localization.mk x ⟨d, hd⟩ = Localization.mk y (1 : ↥S) := by
  rw [Localization.mk_eq_mk_iff]
  refine Localization.r_of_eq ?_
  simp [h]

section UnivAlgebraMapCondition

variable {R : Type u} [CommRing R]

private theorem val_chartRingHom (I : Ideal R) (a : I) (t : R) :
    HomogeneousLocalization.val (homogeneousLocalizationAway I a t)
      = Localization.mk (↑(reesDegreeZeroEquiv I t) : ↥(reesAlgebra I))
          (1 : ↥(Submonoid.powers (reesGenerator I a))) := by
  rw [chartRingHom_apply]
  rfl

private theorem exceptionalDivisorEqComap (I : Ideal R) (a : I)
    (z : HomogeneousLocalization.Away (reesGrading I) (reesGenerator I a)) :
    ∃ (n : ℕ) (r : R), r ∈ I ^ n ∧
      z * homogeneousLocalizationAway I a (a : R) ^ n = homogeneousLocalizationAway I a r := by
  obtain ⟨m, hm⟩ := HomogeneousLocalization.den_mem z
  have hden : HomogeneousLocalization.den z = reesGenerator I a ^ m := hm.symm
  have hdencoe : ((HomogeneousLocalization.den z : ↥(reesAlgebra I)) : Polynomial R)
      = Polynomial.monomial m ((a : R) ^ m) := by
    rw [hden, SubmonoidClass.coe_pow, reesGenerator_coe, Polynomial.monomial_pow, one_mul]
  have hpowImpl : (homogeneousLocalizationAway I a) ((a : R) ^ m) = (homogeneousLocalizationAway I a) (a : R) ^ m :=
    map_pow (homogeneousLocalizationAway I a) (a : R) m
  by_cases hdegImpl : HomogeneousLocalization.deg z = m
  · have hnum : HomogeneousLocalization.num z ∈ reesGrading I m := by
      rw [← hdegImpl]
      exact HomogeneousLocalization.num_mem_deg z
    obtain ⟨s, hs, hseq⟩ :=
      (mem_reesGrading_iff_monomial I m (HomogeneousLocalization.num z)).mp hnum
    refine ⟨m, s, hs, ?_⟩
    have key : (HomogeneousLocalization.num z)
          * (↑(reesDegreeZeroEquiv I ((a : R) ^ m)) : ↥(reesAlgebra I))
        = (HomogeneousLocalization.den z) * (↑(reesDegreeZeroEquiv I s) : ↥(reesAlgebra I)) := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, hseq, hdencoe, reesDegreeZeroEquiv_coe_coe]
      rw [mul_comm (Polynomial.monomial m s) (Polynomial.C ((a : R) ^ m)),
        Polynomial.C_mul_monomial,
        mul_comm (Polynomial.monomial m ((a : R) ^ m)) (Polynomial.C s),
        Polynomial.C_mul_monomial, mul_comm ((a : R) ^ m) s]
    rw [← hpowImpl]
    apply HomogeneousLocalization.val_injective (Submonoid.powers (reesGenerator I a))
    rw [HomogeneousLocalization.val_mul, val_chartRingHom, val_chartRingHom,
      HomogeneousLocalization.eq_num_div_den z, Localization.mk_mul, mul_one]
    exact localization_mk_eq_mk_one_of_eq_mul _ _ _ _ key
  · have hzeroImpl : (a : R) ^ m = 0 := by
      have h1 := (mem_reesGrading_iff_coeff I (HomogeneousLocalization.deg z)
        (HomogeneousLocalization.den z)).mp (HomogeneousLocalization.den_mem_deg z) m
        (fun h => hdegImpl h.symm)
      rw [hdencoe] at h1
      simpa using h1
    refine ⟨m, 0, Ideal.zero_mem _, ?_⟩
    rw [← hpowImpl, hzeroImpl, map_zero]
    exact mul_zero z

private theorem exists_mem_closure_chartRingHom_eq_mul_pow (I : Ideal R) (a : I) (n : ℕ) :
    ∀ r ∈ I ^ n, ∃ w ∈ Subring.closure
        (Set.range ⇑(homogeneousLocalizationAway I a) ∪ Set.range (chartFraction I a)),
      homogeneousLocalizationAway I a r = w * homogeneousLocalizationAway I a (a : R) ^ n := by
  induction n with
  | zero =>
    intro r _
    refine ⟨homogeneousLocalizationAway I a r, Subring.subset_closure (Or.inl ⟨r, rfl⟩), ?_⟩
    exact eq_mul_pow_zero (M := HomogeneousLocalization.Away (reesGrading I) (reesGenerator I a)) _ _
  | succ n ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro s hs b hb
      obtain ⟨w, hw, hweqImpl⟩ := ih s hs
      have hbbImpl : homogeneousLocalizationAway I a b
          = chartFraction I a ⟨b, hb⟩ * homogeneousLocalizationAway I a (a : R) :=
        chartRingHom_coe_eq_chartFraction_mul I a ⟨b, hb⟩
      refine ⟨w * chartFraction I a ⟨b, hb⟩,
        Subring.mul_mem _ hw (Subring.subset_closure (Or.inr ⟨⟨b, hb⟩, rfl⟩)), ?_⟩
      rw [map_mul, hweqImpl, hbbImpl]
      ring
    · rintro x y ⟨wxImpl, hwx, hx⟩ ⟨wyImpl, hwy, hy⟩
      refine ⟨wxImpl + wyImpl, Subring.add_mem _ hwx hwy, ?_⟩
      rw [map_add, hx, hy]
      exact mul_add_mul_eq_add_mul wxImpl wyImpl _

theorem closure_chartRingHom_union_chartFraction_eq_top (I : Ideal R) (a : I) :
    Subring.closure
        (Set.range ⇑(homogeneousLocalizationAway I a) ∪ Set.range (chartFraction I a)) = ⊤ := by
  rw [Subring.eq_top_iff']
  intro z
  obtain ⟨n, r, hr, hz⟩ := exceptionalDivisorEqComap I a z
  obtain ⟨w, hw, hweqImpl⟩ := exists_mem_closure_chartRingHom_eq_mul_pow I a n r hr
  have e1 : (z - w) * homogeneousLocalizationAway I a (a : R) ^ n
      = z * homogeneousLocalizationAway I a (a : R) ^ n - w * homogeneousLocalizationAway I a (a : R) ^ n :=
    sub_mul z w _
  have h0 : (z - w) * homogeneousLocalizationAway I a (a : R) ^ n = 0 := by
    rw [e1, hz, ← hweqImpl]
    exact self_sub_self_eq_zero
      (M := HomogeneousLocalization.Away (reesGrading I) (reesGenerator I a)) _
  have hnzd : homogeneousLocalizationAway I a (a : R) ^ n
      ∈ nonZeroDivisors (HomogeneousLocalization.Away (reesGrading I) (reesGenerator I a)) :=
    pow_mem (chartRingHom_mem_nonZeroDivisors I a) n
  have hzw : z - w = 0 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
  have hzeq : z = w := sub_eq_zero.mp hzw
  rw [hzeq]
  exact hw

theorem chartFraction_sub_mem_of_congr {A : Type u} [CommRing A] (I : Ideal R) (a : I)
    (φ φ' : HomogeneousLocalization.Away (reesGrading I) (reesGenerator I a) →+* A)
    (σ σ' : R →+* A) (𝔟 : Ideal A)
    (hφ : ∀ r : R, φ (homogeneousLocalizationAway I a r) = σ r)
    (hφ' : ∀ r : R, φ' (homogeneousLocalizationAway I a r) = σ' r)
    (hcongrImpl : ∀ r : R, σ r - σ' r ∈ Ideal.span {σ (a : R)} * 𝔟)
    (hnzd : σ (a : R) ∈ nonZeroDivisors A)
    (u : A) (hu : σ' (a : R) = u * σ (a : R)) (b : I) :
    φ (chartFraction I a b) - φ' (chartFraction I a b) ∈ 𝔟 := by
  obtain ⟨c, hc, hcEq⟩ := Ideal.mem_span_singleton_mul.mp (hcongrImpl (a : R))
  obtain ⟨d, hd, hdEq⟩ := Ideal.mem_span_singleton_mul.mp (hcongrImpl (b : R))
  have honeImpl : (1 : A) - u ∈ 𝔟 := by
    have h1 : σ (a : R) - σ' (a : R) = σ (a : R) * c := hcEq.symm
    rw [hu] at h1
    have h0 : ((1 : A) - u - c) * σ (a : R) = 0 := by linear_combination h1
    have h2 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
    have h3 : (1 : A) - u = c := by linear_combination h2
    rw [h3]
    exact hc
  have hb1 : σ (b : R) = φ (chartFraction I a b) * σ (a : R) := by
    rw [← hφ (b : R), ← hφ (a : R), ← map_mul, chartRingHom_coe_eq_chartFraction_mul I a b]
  have hb2 : σ' (b : R) = φ' (chartFraction I a b) * σ' (a : R) := by
    rw [← hφ' (b : R), ← hφ' (a : R), ← map_mul, chartRingHom_coe_eq_chartFraction_mul I a b]
  have h2 : σ (b : R) - σ' (b : R) = σ (a : R) * d := hdEq.symm
  rw [hb1, hb2, hu] at h2
  have h0 : (φ (chartFraction I a b) - u * φ' (chartFraction I a b) - d) * σ (a : R) = 0 := by
    linear_combination h2
  have h3 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
  have hfin : φ (chartFraction I a b) - φ' (chartFraction I a b)
      = d - (1 - u) * φ' (chartFraction I a b) := by linear_combination h3
  rw [hfin]
  exact 𝔟.sub_mem hd (𝔟.mul_mem_right _ honeImpl)

end UnivAlgebraMapCondition

section Geometry

variable {R : Type u} [CommRing R]

private theorem sectionsRingHom_comp {A : Type u} [CommRing A] {Z W : Scheme.{u}} (p : Z ⟶ W)
    (ρ : W ⟶ Spec (CommRingCat.of A)) (V : W.Opens) (V' : Z.Opens)
    (hle : V' ≤ (Opens.map p.base).obj V) (r : A) :
    sectionsRingHom (p ≫ ρ) V' r
      = (CommRingCat.Hom.hom (Scheme.Hom.appLE p V V' hle)) (sectionsRingHom ρ V r) := by
  rw [sectionsRingHom_apply, sectionsRingHom_apply]
  conv_rhs => rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

private theorem xMemIdeal_6 {W : Scheme.{u}} (𝔞 : W.IdealSheafData) (V : W.affineOpens)
    (x : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (hx : (CommRingCat.Hom.hom (Scheme.Hom.app 𝔞.subschemeι (V : W.Opens))) x = 0) :
    x ∈ 𝔞.ideal V := by
  rw [Scheme.IdealSheafData.subschemeι_app 𝔞 V, CommRingCat.comp_apply] at hx
  have h2 := congrArg (CommRingCat.Hom.hom (𝔞.subschemeObjIso V).hom) hx
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id] at h2
  simpa [Ideal.Quotient.eq_zero_iff_mem] using h2

private theorem commRingCatEqZero_2 {W : Scheme.{u}} (𝔞 : W.IdealSheafData)
    (V : W.affineOpens) {x : ↥(W.presheaf.obj (Opposite.op (V : W.Opens)))}
    (hx : x ∈ 𝔞.ideal V) :
    (CommRingCat.Hom.hom (Scheme.Hom.app 𝔞.subschemeι (V : W.Opens))) x = 0 := by
  rw [Scheme.IdealSheafData.subschemeι_app 𝔞 V, CommRingCat.comp_apply]
  simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx]

private theorem appLEEqScheme {X Y : Scheme.{u}} (f : X ⟶ Y)
    (e : (⊤ : X.Opens) ≤ (Opens.map f.base).obj ⊤) :
    Scheme.Hom.appLE f ⊤ ⊤ e = Scheme.Hom.appTop f :=
  Scheme.Hom.appLE_eq_app (f := f)

private theorem appLE_congr_hom {X Y : Scheme.{u}} {f g : X ⟶ Y} (hfg : f = g)
    (U : Y.Opens) (V : X.Opens) (e : V ≤ (Opens.map f.base).obj U)
    (e' : V ≤ (Opens.map g.base).obj U) :
    Scheme.Hom.appLE f U V e = Scheme.Hom.appLE g U V e' := by
  subst hfg
  rfl

theorem sectionsRingHom_sub_mem_ideal {A : Type u} [CommRing A] {W : Scheme.{u}}
    (ρ ρ' : W ⟶ Spec (CommRingCat.of A)) (𝔞 : W.IdealSheafData)
    (hagreeImpl : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (V : W.affineOpens) (r : A) :
    sectionsRingHom ρ (V : W.Opens) r - sectionsRingHom ρ' (V : W.Opens) r ∈ 𝔞.ideal V := by
  apply xMemIdeal_6
  have h1 : sectionsRingHom (𝔞.subschemeι ≫ ρ)
        ((Opens.map 𝔞.subschemeι.base).obj (V : W.Opens)) r
      = sectionsRingHom (𝔞.subschemeι ≫ ρ')
        ((Opens.map 𝔞.subschemeι.base).obj (V : W.Opens)) r := by
    rw [hagreeImpl]
  rw [sectionsRingHom_comp 𝔞.subschemeι ρ (V : W.Opens) _ le_rfl r,
    sectionsRingHom_comp 𝔞.subschemeι ρ' (V : W.Opens) _ le_rfl r] at h1
  rw [Scheme.Hom.app_eq_appLE, map_sub, h1]
  exact sub_self _

private theorem appTop_lift_affineBlowupChart_apply (I : Ideal R) {W : Scheme.{u}} (k : W ⟶ affineBlowup I) (a : I)
    {T : Scheme.{u}} (p : T ⟶ W) (V : W.Opens)
    (hk : V ≤ (Opens.map k.base).obj
      ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤))
    (hψ : (⊤ : T.Opens) ≤ (Opens.map p.base).obj V)
    (hrange : Set.range ⇑(p ≫ k).base ⊆ Set.range ⇑(affineBlowupChart I a).base)
    (z : HomogeneousLocalization.Away (reesGrading I) (reesGenerator I a)) :
    (CommRingCat.Hom.hom (Scheme.Hom.appTop
        (IsOpenImmersion.lift (affineBlowupChart I a) (p ≫ k) hrange)))
      ((CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (HomogeneousLocalization.Away (reesGrading I) (reesGenerator I a)))).inv) z)
      = (CommRingCat.Hom.hom (Scheme.Hom.appLE p V ⊤ hψ))
          (chartSectionsRingHom I k a V hk z) := by
  have hchartle : (⊤ : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (reesGrading I) (reesGenerator I a)))).Opens)
      ≤ (Opens.map (affineBlowupChart I a).base).obj
        ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤) :=
    fun x _ => ⟨x, trivial, rfl⟩
  have hsecImpl : (CommRingCat.Hom.hom (Scheme.Hom.appLE (affineBlowupChart I a)
        ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤) ⊤ hchartle))
        ((CommRingCat.Hom.hom (chartSectionsIso I a).hom) z)
      = (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (reesGrading I) (reesGenerator I a)))).inv) z := by
    rw [chartSectionsIso_hom_apply, ← CommRingCat.comp_apply,
      show Scheme.Hom.appLE (affineBlowupChart I a)
          ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤) ⊤ hchartle
        = (Scheme.Hom.appIso (affineBlowupChart I a) ⊤).hom from
          (Scheme.Hom.appIso_hom' (affineBlowupChart I a) ⊤).symm,
      Iso.inv_hom_id, CommRingCat.id_apply]
  have hlift := IsOpenImmersion.lift_fac (affineBlowupChart I a) (p ≫ k) hrange
  have etop : (⊤ : T.Opens)
      ≤ (Opens.map (IsOpenImmersion.lift (affineBlowupChart I a) (p ≫ k) hrange).base).obj ⊤ := by
    simp
  have hmainImpl : Scheme.Hom.appLE (affineBlowupChart I a)
        ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤) ⊤ hchartle
        ≫ Scheme.Hom.appLE (IsOpenImmersion.lift (affineBlowupChart I a) (p ≫ k) hrange) ⊤ ⊤ etop
      = Scheme.Hom.appLE k ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤) V hk
        ≫ Scheme.Hom.appLE p V ⊤ hψ := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_congr_hom hlift _ _ _ _
  rw [appLEEqScheme _ etop] at hmainImpl
  have happ := congrArg (fun m : _ ⟶ _ =>
      (CommRingCat.Hom.hom m) ((CommRingCat.Hom.hom (chartSectionsIso I a).hom) z)) hmainImpl
  simp only [CommRingCat.comp_apply] at happ
  rw [hsecImpl, ← chartSectionsRingHom_apply] at happ
  exact happ

theorem comp_eq_of_chartSectionsRingHom_sub_mem (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ affineBlowup I) (a : I) (𝔟 : W.IdealSheafData) (V : W.affineOpens)
    (hV : (V : W.Opens) ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤))
    (hV' : (V : W.Opens) ≤ (Opens.map h'.base).obj
      ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤))
    (hcongrImpl : ∀ z : HomogeneousLocalization.Away (reesGrading I) (reesGenerator I a),
      chartSectionsRingHom I h a (V : W.Opens) hV z - chartSectionsRingHom I h' a (V : W.Opens) hV' z
        ∈ 𝔟.ideal V) :
    Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι ≫ h
      = Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι ≫ h' := by
  rw [← Category.assoc, ← Category.assoc]
  have hψ : (⊤ : (Scheme.Opens.toScheme
        ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))).Opens)
      ≤ (Opens.map (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
            ≫ 𝔟.subschemeι).base).obj (V : W.Opens) := by
    intro x _
    simp
  have hι : (⊤ : (Scheme.Opens.toScheme
        ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))).Opens)
      ≤ (Opens.map (Scheme.Opens.ι
          ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))).base).obj
        ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) := by
    intro x _
    simp
  have hrange : ∀ (k : W ⟶ affineBlowup I),
      (V : W.Opens) ≤ (Opens.map k.base).obj
        ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤) →
      Set.range ⇑((Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
          ≫ 𝔟.subschemeι) ≫ k).base ⊆ Set.range ⇑(affineBlowupChart I a).base := by
    intro k hk
    rintro y ⟨x, rfl⟩
    have h3 : k.base (𝔟.subschemeι.base x.1)
        ∈ Scheme.Hom.opensRange (affineBlowupChart I a) := by
      rw [← Scheme.Hom.image_top_eq_opensRange]
      exact hk x.2
    obtain ⟨q, hq⟩ := h3
    exact ⟨q, hq⟩
  have hkill : ∀ x ∈ 𝔟.ideal V,
      (CommRingCat.Hom.hom (Scheme.Hom.appLE
        (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι)
        (V : W.Opens) ⊤ hψ)) x = 0 := by
    intro x hx
    have hcomp : Scheme.Hom.appLE 𝔟.subschemeι (V : W.Opens)
          ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) le_rfl
        ≫ Scheme.Hom.appLE (Scheme.Opens.ι
            ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)))
            ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ⊤ hι
        = Scheme.Hom.appLE (Scheme.Opens.ι
            ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι)
            (V : W.Opens) ⊤ hψ := by
      rw [Scheme.Hom.appLE_comp_appLE]
    have h2 := congrArg (fun m : _ ⟶ _ => (CommRingCat.Hom.hom m) x) hcomp
    simp only [CommRingCat.comp_apply] at h2
    rw [Scheme.Hom.appLE_eq_app, commRingCatEqZero_2 𝔟 V hx, map_zero] at h2
    exact h2.symm
  have happ : Scheme.Hom.appTop (IsOpenImmersion.lift (affineBlowupChart I a) _ (hrange h hV))
      = Scheme.Hom.appTop (IsOpenImmersion.lift (affineBlowupChart I a) _ (hrange h' hV')) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    have hy : (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (reesGrading I) (reesGenerator I a)))).inv)
        ((CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (reesGrading I) (reesGenerator I a)))).hom) y) = y := by
      rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
    obtain ⟨z, rfl⟩ : ∃ z, (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
        (HomogeneousLocalization.Away (reesGrading I) (reesGenerator I a)))).inv) z = y :=
      ⟨_, hy⟩
    rw [appTop_lift_affineBlowupChart_apply I h a (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
        ≫ 𝔟.subschemeι) (V : W.Opens) hV hψ (hrange h hV) z,
      appTop_lift_affineBlowupChart_apply I h' a (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
        ≫ 𝔟.subschemeι) (V : W.Opens) hV' hψ (hrange h' hV') z]
    have hz := hkill _ (hcongrImpl z)
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  have hfin : IsOpenImmersion.lift (affineBlowupChart I a) _ (hrange h hV)
      = IsOpenImmersion.lift (affineBlowupChart I a) _ (hrange h' hV') := by
    have hcomp : IsOpenImmersion.lift (affineBlowupChart I a) _ (hrange h hV)
          ≫ (Spec (CommRingCat.of
              (HomogeneousLocalization.Away (reesGrading I) (reesGenerator I a)))).toSpecΓ
        = IsOpenImmersion.lift (affineBlowupChart I a) _ (hrange h' hV')
          ≫ (Spec (CommRingCat.of
              (HomogeneousLocalization.Away (reesGrading I) (reesGenerator I a)))).toSpecΓ := by
      rw [Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality, happ]
    exact (cancel_mono _).mp hcomp
  rw [← IsOpenImmersion.lift_fac (affineBlowupChart I a) _ (hrange h hV),
    ← IsOpenImmersion.lift_fac (affineBlowupChart I a) _ (hrange h' hV'), hfin]

private theorem sectionsRingHom_sub_mem_span_mul_of_agree (I : Ideal R) {W : Scheme.{u}}
    (ρ ρ' : W ⟶ Spec (CommRingCat.of R)) (𝔞 idealSheafData_10 : W.IdealSheafData) (V : W.affineOpens)
    (hagreeImpl : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (hfac : (specIdealSheaf I).comap ρ * idealSheafData_10 = 𝔞)
    (s : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (hspanImpl : ((specIdealSheaf I).comap ρ).ideal V = Ideal.span {s})
    (r : R) :
    sectionsRingHom ρ (V : W.Opens) r - sectionsRingHom ρ' (V : W.Opens) r
      ∈ Ideal.span {s} * idealSheafData_10.ideal V := by
  have h1 := sectionsRingHom_sub_mem_ideal ρ ρ' 𝔞 hagreeImpl V r
  rw [← hfac] at h1
  rw [← hspanImpl]
  exact h1

private theorem chartSectionsRingHom_sub_mem (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ affineBlowup I) (idealSheafData_10 : W.IdealSheafData) (a : I) (V : W.affineOpens)
    (hV : (V : W.Opens) ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤))
    (hV' : (V : W.Opens) ≤ (Opens.map h'.base).obj
      ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤))
    (hnzd : sectionsRingHom (h ≫ AffineBlowup.toSpecImpl I) (V : W.Opens) (a : R)
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (u : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (hu : sectionsRingHom (h' ≫ AffineBlowup.toSpecImpl I) (V : W.Opens) (a : R)
      = u * sectionsRingHom (h ≫ AffineBlowup.toSpecImpl I) (V : W.Opens) (a : R))
    (hcongrImpl : ∀ r : R, sectionsRingHom (h ≫ AffineBlowup.toSpecImpl I) (V : W.Opens) r
        - sectionsRingHom (h' ≫ AffineBlowup.toSpecImpl I) (V : W.Opens) r
      ∈ Ideal.span {sectionsRingHom (h ≫ AffineBlowup.toSpecImpl I) (V : W.Opens) (a : R)}
          * idealSheafData_10.ideal V)
    (z : HomogeneousLocalization.Away (reesGrading I) (reesGenerator I a)) :
    chartSectionsRingHom I h a (V : W.Opens) hV z - chartSectionsRingHom I h' a (V : W.Opens) hV' z
      ∈ idealSheafData_10.ideal V := by
  refine sub_mem_ideal_of_subring_closure_eq_top (chartSectionsRingHom I h a (V : W.Opens) hV)
    (chartSectionsRingHom I h' a (V : W.Opens) hV') (idealSheafData_10.ideal V)
    (Set.range ⇑(homogeneousLocalizationAway I a) ∪ Set.range (chartFraction I a))
    (closure_chartRingHom_union_chartFraction_eq_top I a) ?_ z
  rintro b (⟨r, rfl⟩ | ⟨b0Impl, rfl⟩)
  · rw [chartSectionsRingHom_chartRingHom, chartSectionsRingHom_chartRingHom]
    exact (Ideal.mem_inf.mp (Ideal.mul_le_inf (hcongrImpl r))).2
  · exact chartFraction_sub_mem_of_congr I a (chartSectionsRingHom I h a (V : W.Opens) hV)
      (chartSectionsRingHom I h' a (V : W.Opens) hV')
      (sectionsRingHom (h ≫ AffineBlowup.toSpecImpl I) (V : W.Opens))
      (sectionsRingHom (h' ≫ AffineBlowup.toSpecImpl I) (V : W.Opens)) (idealSheafData_10.ideal V)
      (chartSectionsRingHom_chartRingHom I h a (V : W.Opens) hV)
      (chartSectionsRingHom_chartRingHom I h' a (V : W.Opens) hV')
      hcongrImpl hnzd u hu b0Impl

theorem comp_eq_on_chart_of_mul_eq_of_agree (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ affineBlowup I) (𝔞 idealSheafData_10 : W.IdealSheafData) (a : I) (V : W.affineOpens)
    (hagreeImpl : 𝔞.subschemeι ≫ (h ≫ AffineBlowup.toSpecImpl I)
      = 𝔞.subschemeι ≫ (h' ≫ AffineBlowup.toSpecImpl I))
    (hpullImpl : (specIdealSheaf I).comap (h ≫ AffineBlowup.toSpecImpl I)
      = (specIdealSheaf I).comap (h' ≫ AffineBlowup.toSpecImpl I))
    (hfac : (specIdealSheaf I).comap (h ≫ AffineBlowup.toSpecImpl I) * idealSheafData_10 = 𝔞)
    (hV : (V : W.Opens) ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤))
    (hV' : (V : W.Opens) ≤ (Opens.map h'.base).obj
      ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤))
    (hnzd : sectionsRingHom (h ≫ AffineBlowup.toSpecImpl I) (V : W.Opens) (a : R)
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (hspanImpl : ((specIdealSheaf I).comap (h ≫ AffineBlowup.toSpecImpl I)).ideal V
      = Ideal.span {sectionsRingHom (h ≫ AffineBlowup.toSpecImpl I) (V : W.Opens) (a : R)}) :
    Scheme.Opens.ι ((Opens.map idealSheafData_10.subschemeι.base).obj (V : W.Opens)) ≫ idealSheafData_10.subschemeι ≫ h
      = Scheme.Opens.ι ((Opens.map idealSheafData_10.subschemeι.base).obj (V : W.Opens)) ≫ idealSheafData_10.subschemeι ≫ h' := by
  have hmem : sectionsRingHom (h' ≫ AffineBlowup.toSpecImpl I) (V : W.Opens) (a : R)
      ∈ Ideal.span {sectionsRingHom (h ≫ AffineBlowup.toSpecImpl I) (V : W.Opens) (a : R)} := by
    rw [← hspanImpl, hpullImpl, comap_specIdealSheaf_ideal_eq_span I h' a V hV']
    exact Ideal.mem_span_singleton_self _
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hmem
  refine comp_eq_of_chartSectionsRingHom_sub_mem I h h' a idealSheafData_10 V hV hV' (fun z => ?_)
  refine chartSectionsRingHom_sub_mem I h h' idealSheafData_10 a V hV hV' hnzd u hu.symm (fun r => ?_) z
  exact sectionsRingHom_sub_mem_span_mul_of_agree I (h ≫ AffineBlowup.toSpecImpl I) (h' ≫ AffineBlowup.toSpecImpl I) 𝔞 idealSheafData_10 V
    hagreeImpl hfac (sectionsRingHom (h ≫ AffineBlowup.toSpecImpl I) (V : W.Opens) (a : R)) hspanImpl r

theorem exists_common_chart_affineOpen (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ affineBlowup I) (𝔞 idealSheafData_10 : W.IdealSheafData)
    (hagreeImpl : 𝔞.subschemeι ≫ (h ≫ AffineBlowup.toSpecImpl I)
      = 𝔞.subschemeι ≫ (h' ≫ AffineBlowup.toSpecImpl I))
    (hpullImpl : (specIdealSheaf I).comap (h ≫ AffineBlowup.toSpecImpl I)
      = (specIdealSheaf I).comap (h' ≫ AffineBlowup.toSpecImpl I))
    (hcart : IsLocallyGeneratedByNonZeroDivisor ((specIdealSheaf I).comap (h ≫ AffineBlowup.toSpecImpl I)))
    (hfac : (specIdealSheaf I).comap (h ≫ AffineBlowup.toSpecImpl I) * idealSheafData_10 = 𝔞)
    (w : ↥W) :
    ∃ (a : I) (V V' : W.affineOpens),
      w ∈ (V : W.Opens) ∧
      (Opens.map idealSheafData_10.subschemeι.base).obj (V' : W.Opens)
        = (Opens.map idealSheafData_10.subschemeι.base).obj (V : W.Opens) ∧
      (V' : W.Opens) ≤ (Opens.map h.base).obj
        ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤) ∧
      (V' : W.Opens) ≤ (Opens.map h'.base).obj
        ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤) ∧
      sectionsRingHom (h ≫ AffineBlowup.toSpecImpl I) (V' : W.Opens) (a : R)
        ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (V' : W.Opens))) ∧
      ((specIdealSheaf I).comap (h ≫ AffineBlowup.toSpecImpl I)).ideal V'
        = Ideal.span {sectionsRingHom (h ≫ AffineBlowup.toSpecImpl I) (V' : W.Opens) (a : R)} := by
  obtain ⟨a, V, hwV, hHnzdVExistsChartAffineOpenMemNon, hnzdV⟩ := exists_chart_affineOpen_mem_nonZeroDivisors I h hcart w
  have hspanV : ((specIdealSheaf I).comap (h ≫ AffineBlowup.toSpecImpl I)).ideal V
      = Ideal.span {sectionsRingHom (h ≫ AffineBlowup.toSpecImpl I) (V : W.Opens) (a : R)} :=
    comap_specIdealSheaf_ideal_eq_span I h a V hHnzdVExistsChartAffineOpenMemNon
  have hsub := sectionsRingHom_sub_mem_ideal (h ≫ AffineBlowup.toSpecImpl I)
    (h' ≫ AffineBlowup.toSpecImpl I) 𝔞 hagreeImpl V (a : R)
  have hmul : ((specIdealSheaf I).comap (h ≫ AffineBlowup.toSpecImpl I) * idealSheafData_10).ideal V
      = ((specIdealSheaf I).comap (h ≫ AffineBlowup.toSpecImpl I)).ideal V * idealSheafData_10.ideal V := rfl
  rw [← hfac, hmul, hspanV] at hsub
  obtain ⟨c, hc, hceq⟩ := Ideal.mem_span_singleton_mul.mp hsub
  set f : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))) := 1 - c with hfdefImpl
  have hf'' : sectionsRingHom (h' ≫ AffineBlowup.toSpecImpl I) (V : W.Opens) (a : R)
      = sectionsRingHom (h ≫ AffineBlowup.toSpecImpl I) (V : W.Opens) (a : R) * f := by
    rw [hfdefImpl]
    linear_combination hceq
  have hle : W.basicOpen f ≤ (V : W.Opens) := W.basicOpen_le f
  have haff : IsAffineOpen (W.basicOpen f) := V.2.basicOpen f
  have hlechart : W.basicOpen f ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤) := le_trans hle hHnzdVExistsChartAffineOpenMemNon
  have hspImpl : ((specIdealSheaf I).comap (h ≫ AffineBlowup.toSpecImpl I)).ideal
        ⟨W.basicOpen f, haff⟩
      = Ideal.span {sectionsRingHom (h ≫ AffineBlowup.toSpecImpl I) (W.basicOpen f) (a : R)} :=
    comap_specIdealSheaf_ideal_eq_span I h a ⟨W.basicOpen f, haff⟩ hlechart
  have hSectionsRingHomAffineBlowup : sectionsRingHom (h ≫ AffineBlowup.toSpecImpl I) (W.basicOpen f) (a : R)
      = (CommRingCat.Hom.hom (W.presheaf.map (homOfLE hle).op))
          (sectionsRingHom (h ≫ AffineBlowup.toSpecImpl I) (V : W.Opens) (a : R)) :=
    sectionsRingHom_restrict (h ≫ AffineBlowup.toSpecImpl I) hle (a : R)
  have hSectionsRingHomAffineBlowup_2 : sectionsRingHom (h' ≫ AffineBlowup.toSpecImpl I) (W.basicOpen f) (a : R)
      = (CommRingCat.Hom.hom (W.presheaf.map (homOfLE hle).op))
          (sectionsRingHom (h' ≫ AffineBlowup.toSpecImpl I) (V : W.Opens) (a : R)) :=
    sectionsRingHom_restrict (h' ≫ AffineBlowup.toSpecImpl I) hle (a : R)
  have hloc : IsLocalization.Away f ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))) :=
    V.2.isLocalization_basicOpen f
  have hunit : IsUnit ((CommRingCat.Hom.hom (W.presheaf.map (homOfLE hle).op)) f) :=
    IsLocalization.map_units
      (S := ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))))
      (M := Submonoid.powers f) ⟨f, Submonoid.mem_powers f⟩
  have hnzdres : algebraMap ↥(W.presheaf.obj (Opposite.op (V : W.Opens)))
        ↥(W.presheaf.obj (Opposite.op (W.basicOpen f)))
        (sectionsRingHom (h ≫ AffineBlowup.toSpecImpl I) (V : W.Opens) (a : R))
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))) := by
    have hcomap := IsLocalization.nonZeroDivisors_le_comap (M := Submonoid.powers f)
      (S := ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))))
    exact hcomap hnzdV
  have hnzdfinal : sectionsRingHom (h ≫ AffineBlowup.toSpecImpl I) (W.basicOpen f) (a : R)
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))) := by
    rw [hSectionsRingHomAffineBlowup]
    exact hnzdres
  have hIsLocallyGeneratedByNonZero : IsLocallyGeneratedByNonZeroDivisor
      ((specIdealSheaf I).comap (h' ≫ AffineBlowup.toSpecImpl I)) := by
    rw [← hpullImpl]
    exact hcart
  have hspanbo' : ((specIdealSheaf I).comap (h' ≫ AffineBlowup.toSpecImpl I)).ideal
        ⟨W.basicOpen f, haff⟩
      = Ideal.span {sectionsRingHom (h' ≫ AffineBlowup.toSpecImpl I) (W.basicOpen f) (a : R)} := by
    rw [← hpullImpl, hspImpl, hSectionsRingHomAffineBlowup, hSectionsRingHomAffineBlowup_2, hf'', map_mul]
    exact (Ideal.span_singleton_mul_right_unit hunit _).symm
  have hpre : (Opens.map idealSheafData_10.subschemeι.base).obj (W.basicOpen f)
      = (Opens.map idealSheafData_10.subschemeι.base).obj (V : W.Opens) := by
    rw [Scheme.preimage_basicOpen]
    have happ : (CategoryTheory.ConcreteCategory.hom
        (Scheme.Hom.app idealSheafData_10.subschemeι (V : W.Opens))) f = 1 := by
      show (CommRingCat.Hom.hom (Scheme.Hom.app idealSheafData_10.subschemeι (V : W.Opens))) f = 1
      rw [hfdefImpl, map_sub, map_one, commRingCatEqZero_2 idealSheafData_10 V hc, sub_zero]
    rw [happ, Scheme.basicOpen_one]
  refine ⟨a, V, ⟨W.basicOpen f, haff⟩, hwV, hpre, hlechart, ?_, hnzdfinal, hspImpl⟩
  intro x hx
  have hmemrange := mem_opensRange_affineBlowupChart_of_ideal_eq_span I h' hIsLocallyGeneratedByNonZero x a
    ⟨⟨W.basicOpen f, haff⟩, hx, hspanbo'⟩
  rw [← Scheme.Hom.image_top_eq_opensRange] at hmemrange
  exact hmemrange

theorem subschemeIdentity (I : Ideal R) {W : Scheme.{u}}
    (ρ ρ' : W ⟶ Spec (CommRingCat.of R)) (𝔞 idealSheafData_10 : W.IdealSheafData)
    (h h' : W ⟶ affineBlowup I)
    (hagreeImpl : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (hpullImpl : (specIdealSheaf I).comap ρ = (specIdealSheaf I).comap ρ')
    (hcart : IsLocallyGeneratedByNonZeroDivisor ((specIdealSheaf I).comap ρ))
    (hfac : (specIdealSheaf I).comap ρ * idealSheafData_10 = 𝔞)
    (hh : h ≫ AffineBlowup.toSpecImpl I = ρ)
    (hh' : h' ≫ AffineBlowup.toSpecImpl I = ρ') :
    idealSheafData_10.subschemeι ≫ h = idealSheafData_10.subschemeι ≫ h' := by
  subst hh
  subst hh'
  choose a V V' hw hpre hVh hVh' hn hs using
    exists_common_chart_affineOpen I h h' 𝔞 idealSheafData_10 hagreeImpl hpullImpl hcart hfac
  have hcov : ∀ z : ↥(idealSheafData_10.subscheme), ∃ (w : ↥W)
      (y : ↥((Opens.map idealSheafData_10.subschemeι.base).obj ((V w : W.Opens)))),
      (Scheme.Opens.ι ((Opens.map idealSheafData_10.subschemeι.base).obj ((V w : W.Opens)))).base y = z := by
    intro z
    exact ⟨idealSheafData_10.subschemeι.base z, ⟨z, hw (idealSheafData_10.subschemeι.base z)⟩, rfl⟩
  refine Scheme.Cover.hom_ext
    (Scheme.Cover.mkOfCovers (↥W)
      (fun w => Scheme.Opens.toScheme
        ((Opens.map idealSheafData_10.subschemeι.base).obj ((V w : W.Opens))))
      (fun w => Scheme.Opens.ι
        ((Opens.map idealSheafData_10.subschemeι.base).obj ((V w : W.Opens)))) hcov) _ _ ?_
  intro w
  show Scheme.Opens.ι ((Opens.map idealSheafData_10.subschemeι.base).obj ((V w : W.Opens)))
        ≫ (idealSheafData_10.subschemeι ≫ h)
      = Scheme.Opens.ι ((Opens.map idealSheafData_10.subschemeι.base).obj ((V w : W.Opens)))
        ≫ (idealSheafData_10.subschemeι ≫ h')
  rw [← hpre w]
  exact comp_eq_on_chart_of_mul_eq_of_agree I h h' 𝔞 idealSheafData_10 (a w) (V' w) hagreeImpl hpullImpl hfac
    (hVh w) (hVh' w) (hn w) (hs w)

end Geometry

end FunctorialResolution
