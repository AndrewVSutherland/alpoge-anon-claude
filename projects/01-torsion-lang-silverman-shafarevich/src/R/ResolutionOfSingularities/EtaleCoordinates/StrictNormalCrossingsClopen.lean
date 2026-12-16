import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.EtaleCoordinates.CoordinateDivisorRadical
import R.ResolutionOfSingularities.EtaleCoordinates.CoordinateDivisorSmoothness
import R.ResolutionOfSingularities.EtaleCoordinates.GermRegularParameters
import R.ResolutionOfSingularities.EtaleCoordinates.CoordinatePolynomialRing
import R.ResolutionOfSingularities.EtaleCoordinates.ChartRing
import R.ResolutionOfSingularities.EtaleCoordinates.CoordinateSubscheme
import R.ResolutionOfSingularities.LogDerivativeIdeals.EtaleCoordinates
import R.ResolutionOfSingularities.EtaleCoordinates.EtaleChartExistence
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossingsChartNormalization
import R.ResolutionOfSingularities.EtaleCoordinates.IsClopenIrreducibleComponentOfSmooth
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.ResolutionOfSingularities.EtaleCoordinates.SchemeMorphismProperties
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace FunctorialResolution

private theorem ideal_topImpl {X : Scheme.{u}} (U : X.affineOpens) :
    (⊤ : X.IdealSheafData).ideal U = ⊤ := by simp

private theorem ideal_comap_mul {X Y : Scheme.{u}} (g : X ⟶ Y) (U : Y.affineOpens)
    (V : X.affineOpens) (e : (V : X.Opens) ≤ g ⁻¹ᵁ (U : Y.Opens)) (I J : Y.IdealSheafData) :
    ((I * J).comap g).ideal V = (I.comap g).ideal V * (J.comap g).ideal V := by
  rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE (I * J) g U V e,
    Scheme.IdealSheafData.comap_ideal_eq_map_appLE I g U V e,
    Scheme.IdealSheafData.comap_ideal_eq_map_appLE J g U V e,
    Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Ideal.map_mul]

private theorem toSchemeLeOpens {Y : Scheme.{u}} (V : Y.Opens) :
    (⊤ : V.toScheme.Opens) ≤ (Opens.map V.ι.base).obj V := by
  intro x _
  exact x.2

private theorem appLEEqTopIso {Y : Scheme.{u}} (V : Y.Opens) :
    V.ι.appLE V ⊤ (toSchemeLeOpens V) = V.topIso.inv := by
  simp
  rfl

private theorem injectiveCommRingCat_2 {Y : Scheme.{u}} (V : Y.Opens) :
    Function.Injective (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (toSchemeLeOpens V))) ∧
      Function.Surjective (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (toSchemeLeOpens V))) := by
  rw [appLEEqTopIso]
  exact V.topIso.commRingCatIsoToRingEquiv.symm.bijective

private theorem idealEqTop_2 {Y : Scheme.{u}} (D : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (htop : restrictIdeal D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have key := Scheme.IdealSheafData.comap_ideal_eq_map_appLE D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ (toSchemeLeOpens V)
  rw [← restrictIdealEqComap, htop] at key
  have h0 : ((⊤ : V.toScheme.IdealSheafData).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩) = ⊤ := by
    simp
  rw [h0] at key
  have key2Impl : Ideal.map (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (toSchemeLeOpens V)))
      (D.ideal ⟨V, hV⟩) = ⊤ := key.symm
  have hbij := injectiveCommRingCat_2 V
  have hcomap : Ideal.comap (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (toSchemeLeOpens V)))
      (Ideal.map (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (toSchemeLeOpens V)))
        (D.ideal ⟨V, hV⟩)) = D.ideal ⟨V, hV⟩ := by
    apply Ideal.comap_map_of_bijective
    exact hbij
  rw [key2Impl, Ideal.comap_top] at hcomap
  exact hcomap.symm

private theorem etaleChartCoord_eq_coord {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {V : X.Opens} {m : ℕ} (c : EtaleChart p V m) (j : Fin m) :
    @etaleChartCoord k _ m Γ(X, V) _ c.algebra j = c.coordImpl j := by
  rw [etaleChartCoord_def, c.algebraMap_eq_coordRingHom, c.coordRingHom_X]

private theorem schemeEqTopIso {X : Scheme.{u}} {V V' : X.Opens} (h : V' ≤ V) :
    Scheme.Hom.appTop (X.homOfLE h) ≫ V'.topIso.hom =
      V.topIso.hom ≫ X.presheaf.map (homOfLE h).op := by
  simp
  exact (X.presheaf.map_comp _ _).symm.trans
    ((AlgebraicGeometry.Scheme.presheaf_map_eq_of_parallel _ _ _).trans (X.presheaf.map_comp _ _))

private theorem presheaf_map_mem_primeIdealOf {X : Scheme.{u}} {V V' : X.Opens}
    (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (hle : V' ≤ V) (x : ↥X)
    (hxV : x ∈ V) (hxVImpl : x ∈ V') (s : Γ(X, V))
    (hs : s ∈ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal) :
    (X.presheaf.map (homOfLE hle).op).hom s ∈ (hV'.primeIdealOf ⟨x, hxVImpl⟩).asIdeal := by
  have hres : X.presheaf.map (homOfLE hle).op ≫ X.presheaf.germ V' x hxVImpl
      = X.presheaf.germ V x hxV := X.presheaf.germ_res (homOfLE hle) x hxVImpl
  have hgerm := congrArg
    (fun φ : Γ(X, V) ⟶ X.presheaf.stalk x => CommRingCat.Hom.hom φ s) hres
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hgerm
  have h1 : X.presheaf.germ V x hxV s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (germ_mem_maximalIdeal_iff hV x hxV s).mpr hs
  refine (germ_mem_maximalIdeal_iff hV' x hxVImpl _).mp ?_
  show (X.presheaf.germ V' x hxVImpl).hom ((X.presheaf.map (homOfLE hle).op).hom s) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)
  rw [hgerm]
  exact h1

private theorem exists_finset_comap_prod_ideal_eq_span_prod_coord {Y W : Scheme.{u}} {k : Type u}
    [Field k] {pYImpl : Y ⟶ Spec (CommRingCat.of k)} (g : Y ⟶ W) (U : W.affineOpens) {V : Y.Opens}
    (hV : IsAffineOpen V) (e : V ≤ g ⁻¹ᵁ (U : W.Opens)) {n : ℕ} (c : EtaleChart pYImpl V n) :
    ∀ (F : List W.IdealSheafData) (γ : ℕ → Option (Fin n)),
      (∀ i, ∀ h : i < F.length, γ i = none → restrictIdeal ((F[i]'h).comap g) V = ⊤) →
      (∀ i, ∀ h : i < F.length, ∀ j, γ i = some j →
        restrictIdeal ((F[i]'h).comap g) V = c.coordIdeal {j}) →
      (∀ i i', i < F.length → i' < F.length → ∀ j, γ i = some j → γ i' = some j → i = i') →
      ∃ J : Finset (Fin n),
        (∀ j ∈ J, ∃ i, ∃ _ : i < F.length, γ i = some j) ∧
        (F.prod.comap g).ideal ⟨V, hV⟩ = Ideal.span {∏ j ∈ J, c.coordImpl j} := by
  intro F
  induction F with
  | nil =>
      intro γ _ _ _
      refine ⟨∅, by simp, ?_⟩
      have h1 : (([] : List W.IdealSheafData).prod).comap g = (⊤ : Y.IdealSheafData) := by
        rw [idealSheafData_prod_nil]
        simp
      rw [h1, Finset.prod_empty, Ideal.span_singleton_one]
      exact ideal_topImpl _
  | cons D F ih =>
      intro γ hnone hsome hinj
      have hlen : ∀ i, i < F.length → i + 1 < (D :: F).length := by
        intro i hi
        simp only [List.length_cons]
        omega
      have hD0 : (0 : ℕ) < (D :: F).length := by
        simp only [List.length_cons]
        omega
      obtain ⟨J', hHJ_3, hJ'⟩ := ih (fun i => γ (i + 1))
        (fun i h hg => hnone (i + 1) (hlen i h) hg)
        (fun i h j hg => hsome (i + 1) (hlen i h) j hg)
        (fun i i' hi hi' j h1 h2 => by
          have h3 := hinj (i + 1) (i' + 1) (hlen i hi) (hlen i' hi') j h1 h2
          omega)
      have hprodImpl : ((D :: F).prod.comap g).ideal ⟨V, hV⟩
          = (D.comap g).ideal ⟨V, hV⟩ * ((F.prod).comap g).ideal ⟨V, hV⟩ := by
        rw [idealSheafData_prod_cons]
        exact ideal_comap_mul g U ⟨V, hV⟩ e D F.prod
      cases hValueNonneg_24 : γ 0 with
      | none =>
          have hD : (D.comap g).ideal ⟨V, hV⟩ = ⊤ :=
            idealEqTop_2 _ hV (hnone 0 hD0 hValueNonneg_24)
          refine ⟨J', ?_, ?_⟩
          · intro j hj
            obtain ⟨i, hi, hIsLtIdentity⟩ := hHJ_3 j hj
            exact ⟨i + 1, hlen i hi, hIsLtIdentity⟩
          · rw [hprodImpl, hD, hJ', Ideal.top_mul]
      | some j0Impl =>
          have hD : (D.comap g).ideal ⟨V, hV⟩ = Ideal.span {c.coordImpl j0Impl} := by
            have h2 := EtaleChart.ideal_eq_span_coord c hV (D.comap g) {j0Impl}
              (hsome 0 hD0 j0Impl hValueNonneg_24)
            rw [Finset.coe_singleton, Set.image_singleton] at h2
            exact h2
          have hj0 : j0Impl ∉ J' := by
            intro hj0mem
            obtain ⟨i, hi, hIsLtIdentity⟩ := hHJ_3 j0Impl hj0mem
            have h3 := hinj 0 (i + 1) hD0 (hlen i hi) j0Impl hValueNonneg_24 hIsLtIdentity
            omega
          refine ⟨insert j0Impl J', ?_, ?_⟩
          · intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact ⟨0, hD0, hValueNonneg_24⟩
            · obtain ⟨i, hi, hIsLtIdentity⟩ := hHJ_3 j hj'
              exact ⟨i + 1, hlen i hi, hIsLtIdentity⟩
          · rw [hprodImpl, hD, hJ', Ideal.span_singleton_mul_span_singleton,
              Finset.prod_insert hj0]

theorem strictNormalCrossingsRestrictToClopen : StrictNormalCrossingsRestrictToClopen.{u} := by
  intro k _ W p _ E Z hE hZImpl T hTclosed hcomp y
  have hsmZ : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) :=
    smoothSubscheme Z E hZImpl
  have hsmT : AlgebraicGeometry.Smooth (T.ι ≫ (Z.subschemeι ≫ p)) := inferInstance
  obtain ⟨V, hV, hyV, n, c, γ, hγ, lenInProof_13, hmem⟩ :=
    exists_etaleChart_coord_mem_primeIdealOf_on_clopen p E hE Z hZImpl T hTclosed hcomp y
  obtain ⟨U, hyU, hU⟩ : ∃ U : W.Opens, (T.ι ≫ Z.subschemeι).base y ∈ U ∧ IsAffineOpen U := by
    obtain ⟨U, hUmemImpl, hxU, -⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens W)
        (show (T.ι ≫ Z.subschemeι).base y ∈ (⊤ : W.Opens) from trivial)
    exact ⟨U, hxU, hUmemImpl⟩
  have hyVU : y ∈ (V ⊓ (T.ι ≫ Z.subschemeι) ⁻¹ᵁ U : (T.toScheme).Opens) := ⟨hyV, hyU⟩
  obtain ⟨fs, hfleImpl, hyf⟩ := hV.exists_basicOpen_le ⟨y, hyVU⟩ hyV
  obtain ⟨V', hV', hVBound, hLeTransIdentity_59, hyV'⟩ :
      ∃ V' : (T.toScheme).Opens, IsAffineOpen V' ∧ V' ≤ V ∧
        V' ≤ (T.ι ≫ Z.subschemeι) ⁻¹ᵁ U ∧ y ∈ V' :=
    ⟨T.toScheme.basicOpen fs, hV.basicOpen fs, le_trans hfleImpl inf_le_left,
      le_trans hfleImpl inf_le_right, hyf⟩
  have hγ' : ∀ i, ∀ h : i < E.length,
      (γ i = none → restrictIdeal ((E[i]'h).comap (T.ι ≫ Z.subschemeι)) V' = ⊤) ∧
      (∀ j, γ i = some j →
        restrictIdeal ((E[i]'h).comap (T.ι ≫ Z.subschemeι)) V'
          = (c.restrictImpl hVBound).coordIdeal {j}) := by
    intro i h
    refine ⟨fun hg => restrictIdeal_eq_top_of_le _ hVBound ((hγ i h).1 hg), fun j hg => ?_⟩
    exact restrictIdeal_eq_restrict_coordIdeal_of_le hVBound c _ {j} ((hγ i h).2 j hg)
  obtain ⟨J₀, hToScheme_2, hJ₀⟩ :=
    exists_finset_comap_prod_ideal_eq_span_prod_coord (T.ι ≫ Z.subschemeι) ⟨U, hU⟩ hV' hLeTransIdentity_59
      (c.restrictImpl hVBound) E γ (fun i h => (hγ' i h).1) (fun i h => (hγ' i h).2) lenInProof_13
  have hToScheme : ∀ j ∈ J₀,
      (c.restrictImpl hVBound).coordImpl j ∈ (hV'.primeIdealOf ⟨y, hyV'⟩).asIdeal := by
    intro j hj
    obtain ⟨i, hi, hIsLtIdentity⟩ := hToScheme_2 j hj
    rw [FunctorialResolution.EtaleChart.coord_restrict c hVBound j]
    exact presheaf_map_mem_primeIdealOf hV hV' hVBound y hyV hyV' (c.coordImpl j) (hmem i hi j hIsLtIdentity)
  have hntr : Nontrivial ↥(T.toScheme.presheaf.obj (op V')) := by
    rcases subsingleton_or_nontrivial ↥(T.toScheme.presheaf.obj (op V')) with hs | hs
    · exfalso
      refine (hV'.primeIdealOf ⟨y, hyV'⟩).isPrime.ne_top ?_
      rw [Ideal.eq_top_iff_one]
      have h10Impl : (1 : ↥(T.toScheme.presheaf.obj (op V'))) = 0 := @Subsingleton.elim _ hs 1 0
      rw [h10Impl]
      exact Submodule.zero_mem _
    · exact hs
  have hcinj : Function.Injective (c.restrictImpl hVBound).coordImpl := by
    have h := @etaleChartCoord_injective k _ n ↥(T.toScheme.presheaf.obj (op V')) _
      (c.restrictImpl hVBound).algebra ((c.restrictImpl hVBound).algebra_etale hV') hntr
    intro a b hab
    refine h ?_
    simp only [etaleChartCoord_eq_coord]
    exact hab
  have hradImpl := @isRadical_span_singleton_prod_etaleChartCoord k _ n
    ↥(T.toScheme.presheaf.obj (op V')) _ (c.restrictImpl hVBound).algebra
    ((c.restrictImpl hVBound).algebra_etale hV') J₀
  simp only [etaleChartCoord_eq_coord] at hradImpl
  obtain ⟨N, f, hfcoord, hfreg⟩ :=
    exists_isRegularParameterSystem_with_coords_of_mem_prime hV' (c.restrictImpl hVBound) y hyV'
      J₀ hToScheme
  choose ι hι using hfcoord
  have hinj2 : ∀ a ∈ J₀.attach, ∀ b ∈ J₀.attach,
      (fun j : { x // x ∈ J₀ } => ι j.1 j.2) a = (fun j : { x // x ∈ J₀ } => ι j.1 j.2) b →
        a = b := by
    intro a _ b _ hab
    have h1 : (c.restrictImpl hVBound).coordImpl a.1 = (c.restrictImpl hVBound).coordImpl b.1 := by
      rw [← hι a.1 a.2, ← hι b.1 b.2]
      exact congrArg f hab
    exact Subtype.ext (hcinj h1)
  have hprodJ : (∏ i ∈ J₀.attach.image (fun j : { x // x ∈ J₀ } => ι j.1 j.2), f i)
      = ∏ j ∈ J₀, (c.restrictImpl hVBound).coordImpl j := by
    rw [Finset.prod_image hinj2, ← Finset.prod_attach J₀ (fun j => (c.restrictImpl hVBound).coordImpl j)]
    exact Finset.prod_congr rfl fun j _ => hι j.1 j.2
  refine ⟨isRegularLocalRing_stalk_of_smooth (T.ι ≫ (Z.subschemeι ≫ p)) y,
    ⟨V', hV'⟩, hyV', N, f, J₀.attach.image (fun j : { x // x ∈ J₀ } => ι j.1 j.2), hfreg, ?_⟩
  rw [Scheme.IdealSheafData.radical_ideal, hJ₀, hradImpl.radical, hprodJ]

end FunctorialResolution

end
