import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupExistence
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.MonomialPrincipalization.NoetherianBlowup
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.StrictTransforms.ControlledTransform
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.StrictTransforms.PowerContainmentAndOrderLocus
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.DerivativeIdeals.OrderAtMultiplicativity
import R.ResolutionOfSingularities.DerivativeIdeals.OrderPullback
import R.ResolutionOfSingularities.DerivativeIdeals.DerivativeIdealSheafOrderDecrease
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.BlowupsOfSchemes.EmbeddedResolution.GenericPointImage
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialCenter
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialGeometryHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.CenterInvariant
import R.ResolutionOfSingularities.MonomialPrincipalization.LexOrderEncoding
import R.ResolutionOfSingularities.MonomialPrincipalization.LocallyMonomial
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MonomialPrincipalization.IsNoetherian
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

def blowupTriple (T : MarkedIdealWithBoundary.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) : MarkedIdealWithBoundary.{u} where
  base := T.base
  instField := inferInstance
  scheme := X'
  objSpec := q
  ideal := I'
  mult := T.mult
  boundary := transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary

theorem blowupTriple_baseField (T : MarkedIdealWithBoundary.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (blowupTriple T π q I').base = T.base := rfl

@[simp] theorem blowupTriple_scheme (T : MarkedIdealWithBoundary.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (blowupTriple T π q I').scheme = X' := rfl

theorem blowupTriple_structureMorphism (T : MarkedIdealWithBoundary.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (blowupTriple T π q I').objSpec = q := rfl

@[simp] theorem blowupTriple_ideal (T : MarkedIdealWithBoundary.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (blowupTriple T π q I').ideal = I' := rfl

@[simp] theorem blowupTriple_mult (T : MarkedIdealWithBoundary.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (blowupTriple T π q I').mult = T.mult := rfl

@[simp] theorem blowupTriple_boundary (T : MarkedIdealWithBoundary.{u}) {X' : Scheme.{u}}
    (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (blowupTriple T π q I').boundary =
      transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary := rfl

theorem orderAt_transform_eq_of_not_mem_exceptional (hGeom : MonomialGeometryHypotheses.{u})
    {T : MarkedIdealWithBoundary.{u}} (hT : MonomialCenter.IsLocallyMonomialTriple T)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (hπ : IsBlowupAlongIdealSheaf π (monomialCenter T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (monomialCenter T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (x' : ↥X')
    (hx' : x' ∉ (idealSheafData π (monomialCenter T.ideal T.mult T.boundary)).support) :
    orderAt I' x' = orderAt T.ideal (π x') := by
  have hE : idealSheafData π (monomialCenter T.ideal T.mult T.boundary)
      = (monomialCenter T.ideal T.mult T.boundary).comap π := by
    rw [comapIdentity_3]
  have hx2 : x' ∉ ((monomialCenter T.ideal T.mult T.boundary).comap π).support := by
    rw [← hE]
    exact hx'
  have htop : stalkIdeal ((monomialCenter T.ideal T.mult T.boundary).comap π) x' = ⊤ := by
    by_contra hNeInProof
    exact hx2 ((mem_support_iff_stalkIdeal_ne_top _ _).2 hNeInProof)
  have hst : stalkIdeal (T.ideal.comap π) x' = stalkIdeal I' x' := by
    rw [← hI', stalkIdeal_mul, stalkIdeal_pow, htop, ← Ideal.one_eq_top, one_pow, one_mul]
  exact (orderAt_eq_of_stalkIdeal_eq hst).symm.trans
    (hGeom.orderAt_comap_off_exceptional T hT.valid X' π
      (monomialCenter T.ideal T.mult T.boundary) hπ x' hx' T.ideal)

theorem orderAlong_transform_eq_of_genericPoint_not_mem_exceptional (hGeom : MonomialGeometryHypotheses.{u})
    {T : MarkedIdealWithBoundary.{u}} (hT : MonomialCenter.IsLocallyMonomialTriple T)
    (_h : minIndexCard T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (hπ : IsBlowupAlongIdealSheaf π (monomialCenter T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (monomialCenter T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    {J : Finset (Fin T.boundary.length)} {C' : Set ↥X'}
    (hC' : C' ∈ intersectionComponents
      (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
      (J.image (strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary)))
    (hoff : (isIrreducible_of_mem_intersectionComponents hC').genericPoint ∉
      (idealSheafData π (monomialCenter T.ideal T.mult T.boundary)).support) :
    orderAlong I' C' = orderAlong T.ideal (⇑π '' C') := by
  have hgen : IsGenericPoint (isIrreducible_of_mem_intersectionComponents hC').genericPoint C' :=
    isGenericPoint_genericPoint_of_mem_intersectionComponents hC'
  have hSirr : IsIrreducible (⇑π '' C') :=
    (isIrreducible_of_mem_intersectionComponents hC').image _ π.continuous.continuousOn
  have hclim : closure (⇑π '' C')
      = closure ({π (isIrreducible_of_mem_intersectionComponents hC').genericPoint} : Set ↥T.scheme) :=
    closure_image_genericPoint (f := ⇑π) π.continuous hgen
  have h2 : orderAlong T.ideal (⇑π '' C')
      = orderAt T.ideal (π (isIrreducible_of_mem_intersectionComponents hC').genericPoint) := by
    rw [orderAlong_eq_orderAt_genericPoint T.ideal hSirr]
    have h3 : closure ({hSirr.genericPoint} : Set ↥T.scheme)
        = closure ({π (isIrreducible_of_mem_intersectionComponents hC').genericPoint} : Set ↥T.scheme) := by
      rw [← hclim]
      simp
    rw [(inseparable_iff_closure_eq.mpr h3).eq]
  rw [orderAlong_eq_orderAt_of_mem_intersectionComponents I' hC', h2]
  exact orderAt_transform_eq_of_not_mem_exceptional hGeom hT π hπ I' hI' _ hoff

private theorem get_transformedBoundary_strictTransformIndex {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (j : Fin L.length) :
    (transformedBoundary π Z L).get (strictTransformIndex π Z L j) = strictTransform π Z (L.get j) := by
  have hlt : ((strictTransformIndex π Z L j : Fin (transformedBoundary π Z L).length) : ℕ)
      < (L.map (strictTransform π Z)).length := by
    rw [strictTransformIndex_val]
    simp
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_left hlt]
  exact List.getElem_map _

private theorem get_transformedBoundary_exceptionalIndex {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) :
    (transformedBoundary π Z L).get (exceptionalIndex π Z L) = idealSheafData π Z := by
  have hgeImpl : (L.map (strictTransform π Z)).length
      ≤ ((exceptionalIndex π Z L : Fin (transformedBoundary π Z L).length) : ℕ) := by
    rw [exceptionalIndex_val]
    simp
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_right hgeImpl]
  simp [exceptionalIndex_val]

private theorem strictTransformIndex_injective {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : Function.Injective (strictTransformIndex π Z L) := by
  intro i j hij
  have hvImpl : ((strictTransformIndex π Z L i : Fin (transformedBoundary π Z L).length) : ℕ)
      = ((strictTransformIndex π Z L j : Fin (transformedBoundary π Z L).length) : ℕ) := by rw [hij]
  rw [strictTransformIndex_val, strictTransformIndex_val] at hvImpl
  exact Fin.val_injective hvImpl

private theorem eq_exceptionalIndex_or_exists_strictTransformIndex {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (i : Fin (transformedBoundary π Z L).length) :
    i = exceptionalIndex π Z L ∨ ∃ j : Fin L.length, strictTransformIndex π Z L j = i := by
  have hlen := transformedBoundary_length π Z L
  have hi : (i : ℕ) < (transformedBoundary π Z L).length := i.isLt
  have hlt : (i : ℕ) < L.length + 1 := by omega
  rcases Nat.lt_or_ge (i : ℕ) L.length with hj | hj
  · exact Or.inr ⟨⟨(i : ℕ), hj⟩, Fin.val_injective (by rw [strictTransformIndex_val])⟩
  · refine Or.inl (Fin.val_injective ?_)
    rw [exceptionalIndex_val]
    omega

private theorem imageEqErase {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J' : Finset (Fin (transformedBoundary π Z L).length))
    (hnew : exceptionalIndex π Z L ∉ J') :
    (preimageStrictTransformIndex π Z L J').image (strictTransformIndex π Z L) = J' := by
  classical
  ext i
  simp only [Finset.mem_image, mem_preimageStrictTransformIndex_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · intro hi
    rcases eq_exceptionalIndex_or_exists_strictTransformIndex π Z L i with rfl | ⟨j, rfl⟩
    · exact absurd hi hnew
    · exact ⟨j, hi, rfl⟩

private theorem card_preimageStrictTransformIndex_of_not_mem {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J' : Finset (Fin (transformedBoundary π Z L).length)) (hnew : exceptionalIndex π Z L ∉ J') :
    (preimageStrictTransformIndex π Z L J').card = J'.card := by
  classical
  have h1 := Finset.card_image_of_injective (preimageStrictTransformIndex π Z L J') (strictTransformIndex_injective π Z L)
  rw [imageEqErase π Z L J' hnew] at h1
  exact h1.symm

private theorem card_preimageStrictTransformIndex_add_one_of_mem {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J' : Finset (Fin (transformedBoundary π Z L).length)) (hnew : exceptionalIndex π Z L ∈ J') :
    (preimageStrictTransformIndex π Z L J').card + 1 = J'.card := by
  classical
  have himgImpl : (preimageStrictTransformIndex π Z L J').image (strictTransformIndex π Z L) = J'.erase (exceptionalIndex π Z L) := by
    ext i
    simp only [Finset.mem_image, mem_preimageStrictTransformIndex_iff, Finset.mem_erase]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, hj⟩
      intro hc
      have hvalImpl : ((strictTransformIndex π Z L j : Fin (transformedBoundary π Z L).length) : ℕ)
          = ((exceptionalIndex π Z L : Fin (transformedBoundary π Z L).length) : ℕ) := by rw [hc]
      rw [strictTransformIndex_val, exceptionalIndex_val] at hvalImpl
      exact absurd hvalImpl (Nat.ne_of_lt j.isLt)
    · rintro ⟨hNeInProof, hi⟩
      rcases eq_exceptionalIndex_or_exists_strictTransformIndex π Z L i with rfl | ⟨j, rfl⟩
      · exact absurd rfl hNeInProof
      · exact ⟨j, hi, rfl⟩
  have h1 := Finset.card_image_of_injective (preimageStrictTransformIndex π Z L J') (strictTransformIndex_injective π Z L)
  rw [himgImpl, Finset.card_erase_of_mem hnew] at h1
  have h2 : 1 ≤ J'.card := Finset.card_pos.2 ⟨_, hnew⟩
  omega

private theorem exists_orderAt_comap_eq_strictTransform_add_exceptional (hGeom : MonomialGeometryHypotheses.{u})
    {T : MarkedIdealWithBoundary.{u}} (hT : MonomialCenter.IsLocallyMonomialTriple T)
    (h : minIndexCard T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hq : AlgebraicGeometry.Smooth q)
    (hπ : IsBlowupAlongIdealSheaf π (monomialCenter T.ideal T.mult T.boundary))
    (i : Fin T.boundary.length) (x' : ↥X') :
    ∃ ε : ℕ, (ε = 0 ∨ ε = 1) ∧
      (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
        ((↑(monomialCenter T.ideal T.mult T.boundary).support : Set ↥T.scheme) ∩
            (V : Set ↥T.scheme)) ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme)) ∧
      orderAt ((T.boundary.get i).comap π) x'
        = orderAt (strictTransform π (monomialCenter T.ideal T.mult T.boundary)
            (T.boundary.get i)) x'
          + (ε : ℕ∞) *
            orderAt (idealSheafData π (monomialCenter T.ideal T.mult T.boundary)) x' := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hq
  have hmemL : T.boundary.get i ∈ T.boundary := by simp
  obtain ⟨U', ε, hHfact, monInProof_5, hMon_5, hfactImpl⟩ :=
    hGeom.blowup_total_transform T hT.valid (monomialCenter T.ideal T.mult T.boundary)
      (smooth_monomialCenter hGeom hT h) (hasStrictNormalCrossingsWith_monomialCenter hGeom hT h) X' π hπ
      (T.boundary.get i) hmemL x'
  refine ⟨ε, monInProof_5, hMon_5, ?_⟩
  have : AlgebraicGeometry.Smooth U'.ι := inferInstance
  have : AlgebraicGeometry.Smooth (U'.ι ≫ q) := inferInstance
  have e1 : orderAt (((T.boundary.get i).comap π).comap U'.ι) ⟨x', hHfact⟩
      = orderAt ((T.boundary.get i).comap π) x' :=
    orderAt_comap T.base q U'.ι ((T.boundary.get i).comap π) ⟨x', hHfact⟩
  have e2 : orderAt ((strictTransform π (monomialCenter T.ideal T.mult T.boundary)
        (T.boundary.get i)).comap U'.ι) ⟨x', hHfact⟩
      = orderAt (strictTransform π (monomialCenter T.ideal T.mult T.boundary)
          (T.boundary.get i)) x' :=
    orderAt_comap T.base q U'.ι
      (strictTransform π (monomialCenter T.ideal T.mult T.boundary) (T.boundary.get i))
      ⟨x', hHfact⟩
  have e3Impl : orderAt ((idealSheafData π (monomialCenter T.ideal T.mult T.boundary)).comap U'.ι)
        ⟨x', hHfact⟩
      = orderAt (idealSheafData π (monomialCenter T.ideal T.mult T.boundary)) x' :=
    orderAt_comap T.base q U'.ι
      (idealSheafData π (monomialCenter T.ideal T.mult T.boundary)) ⟨x', hHfact⟩
  have hmul := orderAt_mul T.base (U'.ι ≫ q)
      ((strictTransform π (monomialCenter T.ideal T.mult T.boundary)
        (T.boundary.get i)).comap U'.ι)
      (((idealSheafData π (monomialCenter T.ideal T.mult T.boundary)).comap U'.ι) ^ ε)
      ⟨x', hHfact⟩
  have hpowImpl := orderAt_pow T.base (U'.ι ≫ q)
      ((idealSheafData π (monomialCenter T.ideal T.mult T.boundary)).comap U'.ι) ε
      ⟨x', hHfact⟩
  have h4 : orderAt (((idealSheafData π (monomialCenter T.ideal T.mult T.boundary)).comap U'.ι)
        ^ ε) ⟨x', hHfact⟩
      = (ε : ℕ∞) *
        orderAt (idealSheafData π (monomialCenter T.ideal T.mult T.boundary)) x' :=
    hpowImpl.trans (congrArg (fun z : ℕ∞ => (ε : ℕ∞) * z) e3Impl)
  calc orderAt ((T.boundary.get i).comap π) x'
      = orderAt (((T.boundary.get i).comap π).comap U'.ι) ⟨x', hHfact⟩ := e1.symm
    _ = orderAt ((strictTransform π (monomialCenter T.ideal T.mult T.boundary)
            (T.boundary.get i)).comap U'.ι *
          ((idealSheafData π (monomialCenter T.ideal T.mult T.boundary)).comap U'.ι) ^ ε)
          ⟨x', hHfact⟩ := by rw [hfactImpl]
    _ = orderAt ((strictTransform π (monomialCenter T.ideal T.mult T.boundary)
            (T.boundary.get i)).comap U'.ι) ⟨x', hHfact⟩
        + orderAt (((idealSheafData π (monomialCenter T.ideal T.mult T.boundary)).comap U'.ι)
            ^ ε) ⟨x', hHfact⟩ := hmul
    _ = orderAt (strictTransform π (monomialCenter T.ideal T.mult T.boundary)
            (T.boundary.get i)) x'
        + (ε : ℕ∞) *
          orderAt (idealSheafData π (monomialCenter T.ideal T.mult T.boundary)) x' := by
        rw [e2, h4]

private theorem comap_foldr_mul {X Y : Scheme.{u}} (f : Y ⟶ X) (l : List X.IdealSheafData) :
    (l.foldr (· * ·) ⊤).comap f = (l.map (fun A => A.comap f)).foldr (· * ·) ⊤ := by
  induction l with
  | nil => simp
  | cons A l ih =>
    simp only [List.foldr_cons, List.map_cons,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, ih]

theorem orderAlong_transform_add_mult_of_exceptionalIndex_mem (hGeom : MonomialGeometryHypotheses.{u})
    {T : MarkedIdealWithBoundary.{u}} (hT : MonomialCenter.IsLocallyMonomialTriple T)
    (h : minIndexCard T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : IsBlowupAlongIdealSheaf π (monomialCenter T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (monomialCenter T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (hT' : MonomialCenter.IsLocallyMonomialTriple (blowupTriple T π q I'))
    {J' : Finset (Fin (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary)
      T.boundary).length)}
    (hJ' : exceptionalIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary ∈ J')
    {C' : Set ↥X'}
    (hC' : C' ∈ intersectionComponents
      (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary) J')
    (U : T.scheme.Opens)
    (hU : π (isIrreducible_of_mem_intersectionComponents hC').genericPoint ∈ U)
    (a : Fin T.boundary.length → ℕ)
    (hmonImpl : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤)
    {C₀ : Set ↥T.scheme}
    (hC₀ : C₀ ∈ centerComponents T.ideal T.mult T.boundary)
    (isIrreducibleOfMemIntersection : π (isIrreducible_of_mem_intersectionComponents hC').genericPoint ∈ C₀) :
    orderAlong I' C' + (T.mult : ℕ∞) =
      ((∑ i ∈ preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J', a i : ℕ) : ℕ∞)
        + orderAlong T.ideal C₀ := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hT'.valid.smooth
  have hC'' : C' ∈ intersectionComponents (blowupTriple T π q I').boundary J' := hC'
  have hmemiff : ∀ i : Fin (transformedBoundary π
      (monomialCenter T.ideal T.mult T.boundary) T.boundary).length,
      ((isIrreducible_of_mem_intersectionComponents hC').genericPoint ∈
        ((transformedBoundary π (monomialCenter T.ideal T.mult T.boundary)
          T.boundary).get i).support) ↔ i ∈ J' :=
    fun i => genericPoint_mem_support_iff_mem hGeom hT' hC'' i
  have hEmem : (isIrreducible_of_mem_intersectionComponents hC').genericPoint ∈
      (idealSheafData π (monomialCenter T.ideal T.mult T.boundary)).support := by
    have hx := (hmemiff (exceptionalIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary)).2 hJ'
    rwa [get_transformedBoundary_exceptionalIndex] at hx
  have hMonomialCenterIdeal : idealSheafData π (monomialCenter T.ideal T.mult T.boundary)
      ∈ (blowupTriple T π q I').boundary := by
    simp only [blowupTriple_boundary]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hEord : orderAt (idealSheafData π (monomialCenter T.ideal T.mult T.boundary))
      (isIrreducible_of_mem_intersectionComponents hC').genericPoint = 1 :=
    hGeom.orderAt_boundary_eq_one (blowupTriple T π q I') hT'.valid
      (idealSheafData π (monomialCenter T.ideal T.mult T.boundary)) hMonomialCenterIdeal
      (isIrreducible_of_mem_intersectionComponents hC').genericPoint hEmem
  have hZord_2 : orderAt ((monomialCenter T.ideal T.mult T.boundary).comap π)
      (isIrreducible_of_mem_intersectionComponents hC').genericPoint = 1 := by
    rw [← comapIdentity_3]
    exact hEord
  have h3 : orderAt (T.ideal.comap π) (isIrreducible_of_mem_intersectionComponents hC').genericPoint
      = (T.mult : ℕ∞) + orderAt I' (isIrreducible_of_mem_intersectionComponents hC').genericPoint := by
    rw [← hI', orderAt_mul T.base q, orderAt_pow T.base q, hZord_2, mul_one]
  have hmaxIdx : ∀ i ∈ lexMaxIndices T.ideal T.mult T.boundary,
      (↑(monomialCenter T.ideal T.mult T.boundary).support : Set ↥T.scheme)
        ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) := by
    intro i hi
    rw [support_monomialCenter hGeom hT h, monomialCenterSet_eq_sUnion_centerComponents]
    rintro y ⟨C, hCmem, hyCImpl⟩
    exact (subset_support_iff_mem_of_mem_intersectionComponents hGeom hT
      (centerComponents_subset_intersectionComponents T.ideal T.mult T.boundary hCmem) i).2 hi hyCImpl
  have hkeyc : ∀ (i : Fin T.boundary.length) (V : T.scheme.Opens),
      π (isIrreducible_of_mem_intersectionComponents hC').genericPoint ∈ V →
      ((↑(monomialCenter T.ideal T.mult T.boundary).support : Set ↥T.scheme)
          ∩ (V : Set ↥T.scheme)) ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) →
      i ∈ lexMaxIndices T.ideal T.mult T.boundary := by
    intro i V hVmemImpl hVsub
    have hIntersectionComponentsIdentity : C₀ ∈ intersectionComponents T.boundary (lexMaxIndices T.ideal T.mult T.boundary) :=
      centerComponents_subset_intersectionComponents T.ideal T.mult T.boundary hC₀
    have hirr0 : IsIrreducible C₀ := isIrreducible_of_mem_intersectionComponents hIntersectionComponentsIdentity
    have hMonomialCenterEqBy : C₀ ⊆ (↑(monomialCenter T.ideal T.mult T.boundary).support : Set ↥T.scheme) := by
      rw [support_monomialCenter hGeom hT h, monomialCenterSet_eq_sUnion_centerComponents]
      intro y hy
      exact ⟨C₀, hC₀, hy⟩
    have hclosed : IsClosed (↑(T.boundary.get i).support : Set ↥T.scheme) :=
      (T.boundary.get i).support.2
    have hclImpl : closure (C₀ ∩ (V : Set ↥T.scheme))
        ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) :=
      closure_minimal (fun z hz => hVsub ⟨hMonomialCenterEqBy hz.1, hz.2⟩) hclosed
    have hsub2 : C₀ ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) := by
      intro y hy
      refine hclImpl ?_
      rw [mem_closure_iff]
      intro W hW hyWImpl
      obtain ⟨z, hzC, hzWImpl, hzV⟩ :=
        hirr0.2 W (V : Set ↥T.scheme) hW V.isOpen ⟨y, hy, hyWImpl⟩
          ⟨π (isIrreducible_of_mem_intersectionComponents hC').genericPoint, isIrreducibleOfMemIntersection, hVmemImpl⟩
      exact ⟨z, hzWImpl, hzC, hzV⟩
    exact (subset_support_iff_mem_of_mem_intersectionComponents hGeom hT hIntersectionComponentsIdentity i).1 hsub2
  have hTopologicalSpaceIdentity : (isIrreducible_of_mem_intersectionComponents hC').genericPoint ∈ π ⁻¹ᵁ U := hU
  have hrestr : ∀ A : T.scheme.IdealSheafData,
      (A.comap U.ι).comap (π ∣_ U) = (A.comap π).comap (π ⁻¹ᵁ U).ι := by
    intro A
    have h1 : A.comap ((π ∣_ U) ≫ U.ι) = A.comap ((π ⁻¹ᵁ U).ι ≫ π) := by
      rw [morphismRestrict_ι]
    simpa only [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp] using h1
  have hmon' : (T.ideal.comap π).comap (π ⁻¹ᵁ U).ι
      = (List.ofFn fun i : Fin T.boundary.length =>
          ((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι ^ a i).foldr (· * ·) ⊤ := by
    rw [← hrestr T.ideal, hmonImpl, comap_foldr_mul]
    congr 1
    rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_apply]
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, hrestr]
  have : AlgebraicGeometry.Smooth (π ⁻¹ᵁ U).ι := inferInstance
  have : AlgebraicGeometry.Smooth ((π ⁻¹ᵁ U).ι ≫ q) := inferInstance
  have e0 : orderAt ((T.ideal.comap π).comap (π ⁻¹ᵁ U).ι)
      ⟨(isIrreducible_of_mem_intersectionComponents hC').genericPoint, hTopologicalSpaceIdentity⟩
      = orderAt (T.ideal.comap π) (isIrreducible_of_mem_intersectionComponents hC').genericPoint :=
    orderAt_comap T.base q (π ⁻¹ᵁ U).ι (T.ideal.comap π)
      ⟨(isIrreducible_of_mem_intersectionComponents hC').genericPoint, hTopologicalSpaceIdentity⟩
  have ecomap : ∀ i : Fin T.boundary.length,
      orderAt (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι)
          ⟨(isIrreducible_of_mem_intersectionComponents hC').genericPoint, hTopologicalSpaceIdentity⟩
        = orderAt ((T.boundary.get i).comap π)
            (isIrreducible_of_mem_intersectionComponents hC').genericPoint :=
    fun i => orderAt_comap T.base q (π ⁻¹ᵁ U).ι ((T.boundary.get i).comap π)
      ⟨(isIrreducible_of_mem_intersectionComponents hC').genericPoint, hTopologicalSpaceIdentity⟩
  have e2 : orderAt ((T.ideal.comap π).comap (π ⁻¹ᵁ U).ι)
      ⟨(isIrreducible_of_mem_intersectionComponents hC').genericPoint, hTopologicalSpaceIdentity⟩
      = ∑ i : Fin T.boundary.length,
          orderAt (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι ^ a i)
            ⟨(isIrreducible_of_mem_intersectionComponents hC').genericPoint, hTopologicalSpaceIdentity⟩ := by
    rw [hmon', orderAt_foldr_mul T.base ((π ⁻¹ᵁ U).ι ≫ q)
      ⟨(isIrreducible_of_mem_intersectionComponents hC').genericPoint, hTopologicalSpaceIdentity⟩]
    simp [List.map_ofFn, List.sum_ofFn]
  have e3Impl : ∀ i : Fin T.boundary.length,
      orderAt (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι ^ a i)
          ⟨(isIrreducible_of_mem_intersectionComponents hC').genericPoint, hTopologicalSpaceIdentity⟩
        = (a i : ℕ∞) * orderAt ((T.boundary.get i).comap π)
            (isIrreducible_of_mem_intersectionComponents hC').genericPoint := by
    intro i
    have hp := orderAt_pow T.base ((π ⁻¹ᵁ U).ι ≫ q)
      (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι) (a i)
      ⟨(isIrreducible_of_mem_intersectionComponents hC').genericPoint, hTopologicalSpaceIdentity⟩
    exact hp.trans (congrArg (fun z : ℕ∞ => (a i : ℕ∞) * z) (ecomap i))
  have h1 : orderAt (T.ideal.comap π) (isIrreducible_of_mem_intersectionComponents hC').genericPoint
      = ∑ i : Fin T.boundary.length, (a i : ℕ∞) *
          orderAt ((T.boundary.get i).comap π)
            (isIrreducible_of_mem_intersectionComponents hC').genericPoint := by
    rw [← e0, e2]
    exact Finset.sum_congr rfl fun i _ => e3Impl i
  have hoi : ∀ i : Fin T.boundary.length,
      orderAt ((T.boundary.get i).comap π)
          (isIrreducible_of_mem_intersectionComponents hC').genericPoint
        = (((if strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0)
            + (if i ∈ lexMaxIndices T.ideal T.mult T.boundary then 1 else 0) : ℕ) : ℕ∞) := by
    intro i
    obtain ⟨ε, monInProof_5, hMon_5, hfactImpl⟩ :=
      exists_orderAt_comap_eq_strictTransform_add_exceptional hGeom hT h π q hT'.valid.smooth hπ i
        (isIrreducible_of_mem_intersectionComponents hC').genericPoint
    have hstrictmem : strictTransform π (monomialCenter T.ideal T.mult T.boundary)
        (T.boundary.get i) ∈ (blowupTriple T π q I').boundary := by
      simp only [blowupTriple_boundary]
      exact List.mem_append_left _
        (List.mem_map_of_mem
          (f := strictTransform π (monomialCenter T.ideal T.mult T.boundary)) (by simp))
    have hstrict : orderAt (strictTransform π (monomialCenter T.ideal T.mult T.boundary)
          (T.boundary.get i)) (isIrreducible_of_mem_intersectionComponents hC').genericPoint
        = ((if strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary i ∈ J'
            then 1 else 0 : ℕ) : ℕ∞) := by
      by_cases hi : strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary i ∈ J'
      · have hmem := (hmemiff
          (strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary i)).2 hi
        rw [get_transformedBoundary_strictTransformIndex] at hmem
        have honeImpl : orderAt (strictTransform π (monomialCenter T.ideal T.mult T.boundary)
            (T.boundary.get i)) (isIrreducible_of_mem_intersectionComponents hC').genericPoint = 1 :=
          hGeom.orderAt_boundary_eq_one (blowupTriple T π q I') hT'.valid _ hstrictmem _ hmem
        rw [honeImpl]
        simp [hi]
      · have hnot : (isIrreducible_of_mem_intersectionComponents hC').genericPoint ∉
            (strictTransform π (monomialCenter T.ideal T.mult T.boundary)
              (T.boundary.get i)).support := by
          intro hc
          refine hi ((hmemiff
            (strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary i)).1 ?_)
          rw [get_transformedBoundary_strictTransformIndex]
          exact hc
        rw [(orderAt_eq_zero_iff_not_mem_support _ _).2 hnot]
        simp [hi]
    have hLexMaxIndicesIdentity : ε = (if i ∈ lexMaxIndices T.ideal T.mult T.boundary then 1 else 0) := by
      by_cases hi : i ∈ lexMaxIndices T.ideal T.mult T.boundary
      · rw [if_pos hi]
        exact hMon_5.2 ⟨⊤, trivial, fun y hy => hmaxIdx i hi hy.1⟩
      · rw [if_neg hi]
        rcases monInProof_5 with h0 | h1
        · exact h0
        · exfalso
          obtain ⟨V, hVmemImpl, hVsub⟩ := hMon_5.1 h1
          exact hi (hkeyc i V hVmemImpl hVsub)
    rw [hfactImpl, hstrict, hEord, mul_one, hLexMaxIndicesIdentity, Nat.cast_add]
  have hA : ∑ i : Fin T.boundary.length,
      a i * ((if strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary i ∈ J'
        then 1 else 0 : ℕ))
      = ∑ i ∈ preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J', a i := by
    simp [preimageStrictTransformIndex, mul_ite, mul_one, mul_zero, Finset.sum_filter]
  have hB : ∑ i : Fin T.boundary.length,
      a i * ((if i ∈ lexMaxIndices T.ideal T.mult T.boundary then 1 else 0 : ℕ))
      = ∑ j ∈ lexMaxIndices T.ideal T.mult T.boundary, a j := by
    simp [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem]
  have hnatImpl : ∑ i : Fin T.boundary.length,
      a i * ((if strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary i ∈ J'
          then 1 else 0)
        + (if i ∈ lexMaxIndices T.ideal T.mult T.boundary then 1 else 0))
      = (∑ i ∈ preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J', a i)
        + ∑ j ∈ lexMaxIndices T.ideal T.mult T.boundary, a j := by
    calc ∑ i : Fin T.boundary.length,
        a i * ((if strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary i ∈ J'
            then 1 else 0)
          + (if i ∈ lexMaxIndices T.ideal T.mult T.boundary then 1 else 0))
        = ∑ i : Fin T.boundary.length,
            (a i * (if strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0)
              + a i * (if i ∈ lexMaxIndices T.ideal T.mult T.boundary then 1 else 0)) :=
          Finset.sum_congr rfl fun i _ => mul_add _ _ _
      _ = (∑ i : Fin T.boundary.length,
            a i * (if strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0))
          + ∑ i : Fin T.boundary.length,
            a i * (if i ∈ lexMaxIndices T.ideal T.mult T.boundary then 1 else 0) :=
          Finset.sum_add_distrib
      _ = (∑ i ∈ preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J', a i)
          + ∑ j ∈ lexMaxIndices T.ideal T.mult T.boundary, a j := by rw [hA, hB]
  have hgoal1 : orderAlong T.ideal C₀
      = ((∑ j ∈ lexMaxIndices T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) :=
    orderAlong_eq_sum_of_monomial hGeom hT
      (centerComponents_subset_intersectionComponents T.ideal T.mult T.boundary hC₀) isIrreducibleOfMemIntersection U hU a hmonImpl
  have ekey : ∑ i : Fin T.boundary.length, (a i : ℕ∞) *
        orderAt ((T.boundary.get i).comap π)
          (isIrreducible_of_mem_intersectionComponents hC').genericPoint
      = ((∑ i : Fin T.boundary.length,
          a i * ((if strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0)
            + (if i ∈ lexMaxIndices T.ideal T.mult T.boundary then 1 else 0)) : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hoi i, Nat.cast_mul]
  have key : (T.mult : ℕ∞) + orderAt I' (isIrreducible_of_mem_intersectionComponents hC').genericPoint
      = ((∑ i ∈ preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J', a i : ℕ) : ℕ∞)
        + ((∑ j ∈ lexMaxIndices T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) := by
    rw [← h3, h1, ekey, hnatImpl, Nat.cast_add]
  rw [orderAlong_eq_orderAt_of_mem_intersectionComponents I' hC', hgoal1,
    add_comm (orderAt I' (isIrreducible_of_mem_intersectionComponents hC').genericPoint) ((T.mult : ℕ∞))]
  exact key

private theorem exceptionalIndex_not_mem_of_orderAlong_eq_maxCandidateOrder (hGeom : MonomialGeometryHypotheses.{u})
    {T : MarkedIdealWithBoundary.{u}} (hT : MonomialCenter.IsLocallyMonomialTriple T)
    (h : minIndexCard T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : IsBlowupAlongIdealSheaf π (monomialCenter T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (monomialCenter T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (hT' : MonomialCenter.IsLocallyMonomialTriple (blowupTriple T π q I'))
    (hr : minIndexCard I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
      = minIndexCard T.ideal T.mult T.boundary)
    (hvImpl : maxCandidateOrder I' T.mult
             (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
      = maxCandidateOrder T.ideal T.mult T.boundary)
    {J' : Finset (Fin (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary)
      T.boundary).length)}
    {C' : Set ↥X'}
    (hcand : IsCandidateComponent I' T.mult
      (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
      (minIndexCard I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)) J' C')
    (hordmax : orderAlong I' C'
      = maxCandidateOrder I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)) :
    exceptionalIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary ∉ J' := by
  classical
  intro hnew
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hT'.valid.smooth
  have hIsIrreducibleComponentOfSupportEq : C' ∈ intersectionComponents
      (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary) J' := by
    have hc := hcand
    unfold IsCandidateComponent at hc
    tauto
  have hC'' : C' ∈ intersectionComponents (blowupTriple T π q I').boundary J' := hIsIrreducibleComponentOfSupportEq
  have hmemiff : ∀ i : Fin (transformedBoundary π
      (monomialCenter T.ideal T.mult T.boundary) T.boundary).length,
      ((isIrreducible_of_mem_intersectionComponents hIsIrreducibleComponentOfSupportEq).genericPoint ∈
        ((transformedBoundary π (monomialCenter T.ideal T.mult T.boundary)
          T.boundary).get i).support) ↔ i ∈ J' :=
    fun i => genericPoint_mem_support_iff_mem hGeom hT' hC'' i
  have hEmem : (isIrreducible_of_mem_intersectionComponents hIsIrreducibleComponentOfSupportEq).genericPoint ∈
      (idealSheafData π (monomialCenter T.ideal T.mult T.boundary)).support := by
    have hx := (hmemiff (exceptionalIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary)).2 hnew
    rwa [get_transformedBoundary_exceptionalIndex] at hx
  have hZmem : (isIrreducible_of_mem_intersectionComponents hIsIrreducibleComponentOfSupportEq).genericPoint ∈
      ((monomialCenter T.ideal T.mult T.boundary).comap π).support := by
    rw [← comapIdentity_3]
    exact hEmem
  have hIsIrreducibleOfMemIntersection_3 : π (isIrreducible_of_mem_intersectionComponents hIsIrreducibleComponentOfSupportEq).genericPoint ∈
      (monomialCenter T.ideal T.mult T.boundary).support :=
    (AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap ..).mp hZmem
  have hIsIrreducibleOfMemIntersection_6 : π (isIrreducible_of_mem_intersectionComponents hIsIrreducibleComponentOfSupportEq).genericPoint ∈
      (↑(monomialCenter T.ideal T.mult T.boundary).support : Set ↥T.scheme) := hIsIrreducibleOfMemIntersection_3
  have hcos : π (isIrreducible_of_mem_intersectionComponents hIsIrreducibleComponentOfSupportEq).genericPoint ∈
      orderAtLeastLocus T.ideal T.mult := support_monomialCenter_subset_orderAtLeastLocus hGeom hT h hIsIrreducibleOfMemIntersection_6
  obtain ⟨U, hU, a, hmonImpl⟩ := hT.monomialNear _ hcos
  have hIsIrreducibleOfMemIntersection_5 : π (isIrreducible_of_mem_intersectionComponents hIsIrreducibleComponentOfSupportEq).genericPoint ∈
      monomialCenterSet T.ideal T.mult T.boundary := by
    rw [← support_monomialCenter hGeom hT h]
    exact hIsIrreducibleOfMemIntersection_6
  rw [monomialCenterSet_eq_sUnion_centerComponents] at hIsIrreducibleOfMemIntersection_5
  obtain ⟨C₀, hC₀, isIrreducibleOfMemIntersection⟩ := Set.mem_sUnion.1 hIsIrreducibleOfMemIntersection_5
  have hformula := orderAlong_transform_add_mult_of_exceptionalIndex_mem hGeom hT h π q hπ I' hI' hT'
    hnew hIsIrreducibleComponentOfSupportEq U hU a hmonImpl hC₀ isIrreducibleOfMemIntersection
  have hv0Impl : orderAlong T.ideal C₀ = maxCandidateOrder T.ideal T.mult T.boundary :=
    ((mem_centerComponents_iff T.ideal T.mult T.boundary C₀).1 hC₀).2
  have hvU : orderAlong I' C' = maxCandidateOrder T.ideal T.mult T.boundary := by rw [hordmax, hvImpl]
  rw [hvU, hv0Impl] at hformula
  have hvlt : maxCandidateOrder T.ideal T.mult T.boundary < ⊤ := (maxCandidateOrder_spec hGeom hT h).2.2.2
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt hvlt)
  rw [← hN] at hformula
  have hnateq : N + T.mult
      = (∑ i ∈ preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J', a i) + N := by
    exact_mod_cast hformula
  have hsumeq : (∑ i ∈ preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J', a i)
      = T.mult := by omega
  have hmpos : 1 ≤ T.mult := hT.valid.one_le_mult
  have hcardpos :
      1 ≤ (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J').card := by
    rcases Finset.eq_empty_or_nonempty
        (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J') with he | hNeInProof
    · exfalso
      rw [he, Finset.sum_empty] at hsumeq
      omega
    · exact Finset.card_pos.2 hNeInProof
  have hdivImpl : ∀ j ∈ preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J',
      π (isIrreducible_of_mem_intersectionComponents hIsIrreducibleComponentOfSupportEq).genericPoint ∈ (T.boundary.get j).support := by
    intro j hj
    have hj' : strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary j ∈ J' :=
      (mem_preimageStrictTransformIndex_iff π (monomialCenter T.ideal T.mult T.boundary) T.boundary J' j).1 hj
    have hmem := (hmemiff
      (strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary j)).2 hj'
    rw [get_transformedBoundary_strictTransformIndex] at hmem
    obtain ⟨ε, monInProof_5, hMon_5, hfactImpl⟩ :=
      exists_orderAt_comap_eq_strictTransform_add_exceptional hGeom hT h π q hT'.valid.smooth hπ j
        (isIrreducible_of_mem_intersectionComponents hIsIrreducibleComponentOfSupportEq).genericPoint
    have h1 : (1 : ℕ∞) ≤ orderAt (strictTransform π (monomialCenter T.ideal T.mult T.boundary)
        (T.boundary.get j)) (isIrreducible_of_mem_intersectionComponents hIsIrreducibleComponentOfSupportEq).genericPoint :=
      (one_le_orderAt_iff_mem_support _ _).2 hmem
    have h2 : (1 : ℕ∞) ≤ orderAt ((T.boundary.get j).comap π)
        (isIrreducible_of_mem_intersectionComponents hIsIrreducibleComponentOfSupportEq).genericPoint := by
      rw [hfactImpl]
      exact le_trans h1 le_self_add
    have h3 : (isIrreducible_of_mem_intersectionComponents hIsIrreducibleComponentOfSupportEq).genericPoint ∈
        ((T.boundary.get j).comap π).support :=
      (one_le_orderAt_iff_mem_support _ _).1 h2
    exact (AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap ..).mp h3
  have hsupp : π (isIrreducible_of_mem_intersectionComponents hIsIrreducibleComponentOfSupportEq).genericPoint ∈
      (intersectionIdeal T.boundary
        (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J')).support :=
    mem_support_intersectionIdeal T.boundary
      (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J') _ hdivImpl
  obtain ⟨C₁, hExistsIsIrreducibleComponentOfMem, hExistsIsIrreducibleComponentOfMem_2⟩ := exists_isIrreducibleComponentOf_mem
    (↑(intersectionIdeal T.boundary
      (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J')).support :
        Set ↥T.scheme) _ hsupp
  have hC₁ : C₁ ∈ intersectionComponents T.boundary
      (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J') :=
    (mem_intersectionComponents_iff _ _ _).2 hExistsIsIrreducibleComponentOfMem_2
  have hOrderAtLeMult_3 : orderAlong T.ideal C₁
      = ((∑ i ∈ preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J',
          a i : ℕ) : ℕ∞) :=
    orderAlong_eq_sum_of_monomial hGeom hT hC₁ hExistsIsIrreducibleComponentOfMem U hU a hmonImpl
  have hIsCandidateComponentIdeal : IsCandidateComponent T.ideal T.mult T.boundary
      (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J').card
      (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J') C₁ := by
    unfold IsCandidateComponent
    refine ⟨rfl, hC₁, ?_⟩
    rw [hOrderAtLeMult_3, hsumeq]
  have hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      IsCandidateComponent T.ideal T.mult T.boundary r J C :=
    ⟨_, hcardpos, _, _, hIsCandidateComponentIdeal⟩
  have hle := (minIndexCard_spec T.ideal T.mult T.boundary hex).2.2 _ hcardpos _ _ hIsCandidateComponentIdeal
  have hcardJ' : J'.card = minIndexCard I' T.mult
      (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary) := by
    have hc := hcand
    unfold IsCandidateComponent at hc
    exact hc.1
  have hcard2 : (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary J').card + 1
      = J'.card :=
    card_preimageStrictTransformIndex_add_one_of_mem π (monomialCenter T.ideal T.mult T.boundary) T.boundary J' hnew
  rw [hr] at hcardJ'
  omega

theorem maxOrderCandidatePairs_ncard_lt_of_blowup (hGeom : MonomialGeometryHypotheses.{u})
    {T : MarkedIdealWithBoundary.{u}} (hT : MonomialCenter.IsLocallyMonomialTriple T)
    (h : minIndexCard T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : IsBlowupAlongIdealSheaf π (monomialCenter T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (monomialCenter T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (hT' : MonomialCenter.IsLocallyMonomialTriple (blowupTriple T π q I'))
    (_h' : minIndexCard I' T.mult
      (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary) ≠ 0)
    (hr : minIndexCard I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
      = minIndexCard T.ideal T.mult T.boundary)
    (hvImpl : maxCandidateOrder I' T.mult
             (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
      = maxCandidateOrder T.ideal T.mult T.boundary) :
    (maxOrderCandidatePairs I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)).ncard
      < (maxOrderCandidatePairs T.ideal T.mult T.boundary).ncard := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hT'.valid.smooth
  have hfinD : (maxOrderCandidatePairs T.ideal T.mult T.boundary).Finite :=
    finite_maxOrderCandidatePairs hGeom hT
  have hbest := (lexMaxIndices_spec hGeom hT h).1
  unfold IsMaxOrderIndexSet at hbest
  obtain ⟨C₀, hIsCandidateComponentIdeal_2, hValuationIdentityIdentity_23⟩ := hbest
  have hCenterComponentsIdentity : C₀ ∈ centerComponents T.ideal T.mult T.boundary :=
    (mem_centerComponents_iff T.ideal T.mult T.boundary C₀).2 ⟨hIsCandidateComponentIdeal_2, hValuationIdentityIdentity_23⟩
  have hp₀ : (lexMaxIndices T.ideal T.mult T.boundary, C₀)
      ∈ maxOrderCandidatePairs T.ideal T.mult T.boundary :=
    (mem_maxOrderCandidatePairs_iff T.ideal T.mult T.boundary _).2 ⟨hIsCandidateComponentIdeal_2, hValuationIdentityIdentity_23⟩
  have hπ' : IsBlowupAlongIdealSheaf π (componentUnionIdeal T.boundary (lexMaxIndices T.ideal T.mult T.boundary)
      (centerComponents T.ideal T.mult T.boundary)
      (isOpen_preimage_sUnion_centerComponents hGeom hT)) := by
    rw [← monomialCenter_eq_componentUnionIdeal hGeom hT h]
    exact hπ
  have htc := hGeom.transformed_components T hT.valid
    (lexMaxIndices T.ideal T.mult T.boundary)
    (centerComponents T.ideal T.mult T.boundary)
    (centerComponents_subset_intersectionComponents T.ideal T.mult T.boundary)
    (isOpen_preimage_sUnion_centerComponents hGeom hT) X' π hπ'
  rw [← monomialCenter_eq_componentUnionIdeal hGeom hT h] at htc
  have hkeyImpl : ∀ p ∈ maxOrderCandidatePairs I' T.mult
      (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary),
      ((preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary p.1,
          closure (⇑π '' p.2)) ∈ maxOrderCandidatePairs T.ideal T.mult T.boundary) ∧
        closure (⇑π '' p.2) ∉ centerComponents T.ideal T.mult T.boundary ∧
        exceptionalIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary ∉ p.1 ∧
        p.2 = closure ((⇑π ⁻¹' closure (⇑π '' p.2)) \
          (↑(idealSheafData π (monomialCenter T.ideal T.mult T.boundary)).support :
            Set ↥X')) := by
    intro p hp
    obtain ⟨hcand, hordmax⟩ := (mem_maxOrderCandidatePairs_iff I' T.mult
      (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary) p).1 hp
    have hnew := exceptionalIndex_not_mem_of_orderAlong_eq_maxCandidateOrder hGeom hT h π q hπ I' hI' hT' hr hvImpl
      hcand hordmax
    have hIsIrreducibleComponentOfSupportEq : p.2 ∈ intersectionComponents
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary) p.1 := by
      have hc := hcand
      unfold IsCandidateComponent at hc
      tauto
    have hIntersectionComponentsMembership : p.2 ∈ intersectionComponents
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)
        ((preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary p.1).image
          (strictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary)) := by
      rw [imageEqErase π (monomialCenter T.ideal T.mult T.boundary) T.boundary p.1
        hnew]
      exact hIsIrreducibleComponentOfSupportEq
    have hgen : IsGenericPoint (isIrreducible_of_mem_intersectionComponents hIntersectionComponentsMembership).genericPoint p.2 :=
      isGenericPoint_genericPoint_of_mem_intersectionComponents hIntersectionComponentsMembership
    obtain ⟨hoff, C, hC, hCnot, hHCnotHlast, hlast⟩ :=
      htc (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary p.1) p.2 hIntersectionComponentsMembership _ hgen
    have hCirr : IsIrreducible C := isIrreducible_of_mem_intersectionComponents hC
    have hCcl : IsClosed C := isClosed_intersectionComponents_of_mem hC
    have hgpC : IsGenericPoint hCirr.genericPoint C :=
      isGenericPoint_genericPoint_of_mem_intersectionComponents hC
    have hIsIrreducibleOfMemIntersection_8 : π (isIrreducible_of_mem_intersectionComponents hIntersectionComponentsMembership).genericPoint = hCirr.genericPoint :=
      hlast _ hgpC
    have hclim : closure (⇑π '' p.2) = C := by
      rw [closure_image_genericPoint (f := ⇑π) π.continuous hgen, hIsIrreducibleOfMemIntersection_8, hgpC]
    have hSirr : IsIrreducible (⇑π '' p.2) :=
      (isIrreducible_of_mem_intersectionComponents hIntersectionComponentsMembership).image _ π.continuous.continuousOn
    have hcl2 : closure (⇑π '' p.2) = closure C := by
      rw [hclim, hCcl.closure_eq]
    have hordeq : orderAlong I' p.2 = orderAlong T.ideal C := by
      have h1 := orderAlong_transform_eq_of_genericPoint_not_mem_exceptional hGeom hT h π hπ I' hI' hIntersectionComponentsMembership hoff
      rw [h1]
      exact orderAlong_eq_of_closure_eq T.ideal hSirr hCirr hcl2
    have hordC : orderAlong T.ideal C = maxCandidateOrder T.ideal T.mult T.boundary := by
      rw [← hordeq, hordmax, hvImpl]
    refine ⟨?_, ?_, hnew, ?_⟩
    · refine (mem_maxOrderCandidatePairs_iff T.ideal T.mult T.boundary _).2 ⟨?_, ?_⟩
      · unfold IsCandidateComponent
        refine ⟨?_, ?_, ?_⟩
        · rw [card_preimageStrictTransformIndex_of_not_mem π (monomialCenter T.ideal T.mult T.boundary)
            T.boundary p.1 hnew]
          have hc := hcand
          unfold IsCandidateComponent at hc
          rw [hc.1]
          exact hr
        · rw [hclim]
          exact hC
        · rw [hclim, hordC]
          exact (maxCandidateOrder_spec hGeom hT h).2.2.1
      · rw [hclim, hordC]
    · rw [hclim]
      exact hCnot
    · rw [hclim]
      exact hHCnotHlast
  have hinj : Set.InjOn
      (fun p : Finset (Fin (transformedBoundary π
          (monomialCenter T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
        (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary p.1,
          closure (⇑π '' p.2)))
      (maxOrderCandidatePairs I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)) := by
    intro p hp p' hp' heq
    obtain ⟨-, -, hnew1, hrep1⟩ := hkeyImpl p hp
    obtain ⟨-, -, hnew2, hrep2⟩ := hkeyImpl p' hp'
    have hJImpl : preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary p.1
        = preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary p'.1 :=
      congrArg Prod.fst heq
    have hC : closure (⇑π '' p.2) = closure (⇑π '' p'.2) := congrArg Prod.snd heq
    have hfst : p.1 = p'.1 := by
      rw [← imageEqErase π (monomialCenter T.ideal T.mult T.boundary) T.boundary p.1
          hnew1,
        ← imageEqErase π (monomialCenter T.ideal T.mult T.boundary) T.boundary p'.1
          hnew2,
        hJImpl]
    have hsnd : p.2 = p'.2 := by
      rw [hrep1, hC]
      exact hrep2.symm
    exact Prod.ext hfst hsnd
  have himgImpl : (fun p : Finset (Fin (transformedBoundary π
        (monomialCenter T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
      (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary p.1,
        closure (⇑π '' p.2))) ''
      (maxOrderCandidatePairs I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary))
      ⊆ maxOrderCandidatePairs T.ideal T.mult T.boundary := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hkeyImpl p hp).1
  have hnotinImpl : (lexMaxIndices T.ideal T.mult T.boundary, C₀) ∉
      (fun p : Finset (Fin (transformedBoundary π
          (monomialCenter T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
        (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary p.1,
          closure (⇑π '' p.2))) ''
      (maxOrderCandidatePairs I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary)) := by
    rintro ⟨p, hp, heq⟩
    have hsnd : closure (⇑π '' p.2) = C₀ := congrArg Prod.snd heq
    refine (hkeyImpl p hp).2.1 ?_
    rw [hsnd]
    exact hCenterComponentsIdentity
  have hss : (fun p : Finset (Fin (transformedBoundary π
        (monomialCenter T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
      (preimageStrictTransformIndex π (monomialCenter T.ideal T.mult T.boundary) T.boundary p.1,
        closure (⇑π '' p.2))) ''
      (maxOrderCandidatePairs I' T.mult
        (transformedBoundary π (monomialCenter T.ideal T.mult T.boundary) T.boundary))
      ⊂ maxOrderCandidatePairs T.ideal T.mult T.boundary := by
    refine Set.ssubset_iff_subset_ne.2 ⟨himgImpl, ?_⟩
    intro hEqImpl
    apply hnotinImpl
    rw [hEqImpl]
    exact hp₀
  have hlt := Set.ncard_lt_ncard hss hfinD
  rwa [Set.InjOn.ncard_image hinj] at hlt

end FunctorialResolution

end
