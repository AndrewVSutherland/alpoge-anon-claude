import Mathlib
import R.ResolutionOfSingularities.StrictTransforms.CoordinateSubstitution
import R.ResolutionOfSingularities.StrictTransforms.ControlledTransform
import R.ResolutionOfSingularities.EtaleCoordinates.IrreducibleComponentsOfSupport
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.ResolutionOfSingularities.EtaleCoordinates.MonomialPartAlongDivisor
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialSplitting

open AlgebraicGeometry CategoryTheory

universe u

namespace FunctorialResolution

variable {X Y : Scheme.{u}}

private theorem comap_finset_prod_2 {ι : Type*} (s : Finset ι) (F : ι → X.IdealSheafData)
    (h : Y ⟶ X) : (∏ i ∈ s, F i).comap h = ∏ i ∈ s, (F i).comap h := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons, Scheme.IdealSheafData.comap_mul, ih]

theorem comapIdentity_51 (h : Y ⟶ X) (J : X.IdealSheafData) (U : X.Opens) :
    (J.comap h).comap (h ⁻¹ᵁ U).ι = (J.comap U.ι).comap (h ∣_ U) := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]

theorem support_comap_subset_biUnion (h : Y ⟶ X) (E : List X.IdealSheafData)
    (M : X.IdealSheafData) (hM : (M.support : Set X) ⊆ ⋃ D ∈ E, (D.support : Set X)) :
    ((M.comap h).support : Set Y) ⊆
      ⋃ D ∈ E.map (fun D : X.IdealSheafData => D.comap h), (D.support : Set Y) := by
  intro y hy
  have hy' : h.base y ∈ (M.support : Set X) := Scheme.IdealSheafData.mem_support_comap.mp hy
  obtain ⟨D, hD, hyDImpl⟩ := Set.mem_iUnion₂.mp (hM hy')
  refine Set.mem_iUnion₂.mpr ⟨D.comap h, List.mem_map.mpr ⟨D, hD, rfl⟩, ?_⟩
  exact Scheme.IdealSheafData.mem_support_comap.mpr hyDImpl

theorem IsMonomialIn.comapSubmodule {E : List X.IdealSheafData} {M : X.IdealSheafData}
    (hM : IsMonomialIn E M) (h : Y ⟶ X) :
    IsMonomialIn (E.map (fun D : X.IdealSheafData => D.comap h)) (M.comap h) := by
  intro y
  obtain ⟨U, hU, a, ha⟩ := hM (h.base y)
  have hlen : (E.map (fun D : X.IdealSheafData => D.comap h)).length = E.length := by simp
  refine ⟨h ⁻¹ᵁ U, hU, fun i => a (Fin.cast hlen i), ?_⟩
  have hgetImpl : ∀ i : Fin (E.map (fun D : X.IdealSheafData => D.comap h)).length,
      (E.map (fun D : X.IdealSheafData => D.comap h)).get i
        = (E.get (Fin.cast hlen i)).comap h := by
    intro i
    simp [List.get_eq_getElem]
  have htermImpl : ∀ i : Fin E.length,
      (((E.get i).comap U.ι) ^ a i).comap (h ∣_ U)
        = ((E.get i).comap h).comap (h ⁻¹ᵁ U).ι ^ a i := by
    intro i
    rw [Scheme.IdealSheafData.comap_pow, ← comapIdentity_51 h (E.get i) U]
  have hprodImpl : (∏ i : Fin E.length, (((E.get i).comap U.ι) ^ a i).comap (h ∣_ U))
      = ∏ i : Fin E.length, ((E.get i).comap h).comap (h ⁻¹ᵁ U).ι ^ a i :=
    Finset.prod_congr rfl (fun i _ => htermImpl i)
  rw [comapIdentity_51 h M U, ha, comap_finset_prod_2, hprodImpl,
    ← Fin.prod_congr'
      (fun j : Fin E.length => ((E.get j).comap h).comap (h ⁻¹ᵁ U).ι ^ a j) hlen]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [hgetImpl i]

theorem irreducibleComponents_not_subset_support_comap (h : Y ⟶ X) (hg : GeneralizingMap (fun y : Y => h.base y))
    (E : List X.IdealSheafData) (N : X.IdealSheafData)
    (hN : ∀ D ∈ E, ∀ C : Set X, IsIrreducible C → C ⊆ (D.support : Set X) →
      (∀ C' : Set X, IsIrreducible C' → C' ⊆ (D.support : Set X) → C ⊆ C' → C' ⊆ C) →
      ¬ C ⊆ (N.support : Set X)) :
    ∀ D ∈ E.map (fun D : X.IdealSheafData => D.comap h), ∀ C : Set Y, IsIrreducible C →
      C ⊆ (D.support : Set Y) →
      (∀ C' : Set Y, IsIrreducible C' → C' ⊆ (D.support : Set Y) → C ⊆ C' → C' ⊆ C) →
      ¬ C ⊆ ((N.comap h).support : Set Y) := by
  rintro D' hD' C hC hCsub hCmax hCNImpl
  obtain ⟨D, hD, hDD⟩ := List.mem_map.mp hD'
  have hDD' : D' = D.comap h := hDD.symm
  subst hDD'
  have hCclosed : IsClosed C := by
    rw [← closure_subset_iff_isClosed]
    exact hCmax (closure C) hC.closure
      (closure_minimal hCsub (D.comap h).support.isClosed) subset_closure
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC hCclosed
  have hClosureEqBy_2 : ξ ∈ C := by
    rw [← hξ]
    exact subset_closure (Set.mem_singleton ξ)
  have hxD : h.base ξ ∈ (D.support : Set X) :=
    Scheme.IdealSheafData.mem_support_comap.mp (hCsub hClosureEqBy_2)
  have hxNImpl : h.base ξ ∈ (N.support : Set X) :=
    Scheme.IdealSheafData.mem_support_comap.mp (hCNImpl hClosureEqBy_2)
  refine hN D hD (closure ({h.base ξ} : Set X)) isIrreducible_singleton.closure
    (closure_minimal (Set.singleton_subset_iff.mpr hxD) D.support.isClosed) ?_
    (closure_minimal (Set.singleton_subset_iff.mpr hxNImpl) N.support.isClosed)
  intro C'' hC'' cHC hsub
  obtain ⟨η, hη⟩ := QuasiSober.sober hC''.closure isClosed_closure
  have hClosureEqBy_3 : η ∈ closure C'' := by
    rw [← hη]
    exact subset_closure (Set.mem_singleton η)
  have derivationAlgebraicClosure : η ∈ (D.support : Set X) :=
    closure_minimal cHC D.support.isClosed hClosureEqBy_3
  have hBaseEqBy : η ⤳ h.base ξ := by
    refine specializes_iff_mem_closure.mpr ?_
    rw [hη]
    exact subset_closure (hsub (subset_closure (Set.mem_singleton _)))
  obtain ⟨finiteIndexInProof, hSmulApplyIdentity, hFiniteIndex_4⟩ := hg hBaseEqBy
  have hBaseIdentity_13 : h.base finiteIndexInProof = η := hFiniteIndex_4
  have hComapEqBy_6 : finiteIndexInProof ∈ ((D.comap h).support : Set Y) := by
    refine Scheme.IdealSheafData.mem_support_comap.mpr ?_
    rw [hBaseIdentity_13]
    exact derivationAlgebraicClosure
  have hclos : closure ({finiteIndexInProof} : Set Y) ⊆ ((D.comap h).support : Set Y) :=
    closure_minimal (Set.singleton_subset_iff.mpr hComapEqBy_6) (D.comap h).support.isClosed
  have hClosureEqBy_4 : C ⊆ closure ({finiteIndexInProof} : Set Y) := by
    rw [← hξ]
    exact closure_minimal
      (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hSmulApplyIdentity)) isClosed_closure
  have hfinalImpl : closure ({finiteIndexInProof} : Set Y) ⊆ C :=
    hCmax (closure ({finiteIndexInProof} : Set Y)) isIrreducible_singleton.closure hclos hClosureEqBy_4
  have hHfinalIdentity : finiteIndexInProof ∈ C := hfinalImpl (subset_closure (Set.mem_singleton _))
  have hspec : ξ ⤳ finiteIndexInProof := by
    refine specializes_iff_mem_closure.mpr ?_
    rw [hξ]
    exact hHfinalIdentity
  have hspec2 : h.base ξ ⤳ h.base finiteIndexInProof := hspec.map h.continuous
  have hClosureEqBy_8 : η ∈ closure ({h.base ξ} : Set X) := by
    rw [← hBaseIdentity_13]
    exact specializes_iff_mem_closure.mp hspec2
  intro z hz
  have hzcImpl : z ∈ closure C'' := subset_closure hz
  rw [← hη] at hzcImpl
  exact closure_minimal (Set.singleton_subset_iff.mpr hClosureEqBy_8) isClosed_closure hzcImpl

theorem isMonomialSplitting_comap_of_generalizingMap (h : Y ⟶ X)
    (hg : GeneralizingMap (fun y : Y => h.base y)) {E : List X.IdealSheafData}
    {I M N : X.IdealSheafData} (hs : IsMonomialSplitting E I M N) :
    IsMonomialSplitting (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) where
  eq_mul := by rw [hs.eq_mul, Scheme.IdealSheafData.comap_mul]
  monomial_support := support_comap_subset_biUnion h E M hs.monomial_support
  monomial := hs.monomial.comapSubmodule h
  transversalImpl := irreducibleComponents_not_subset_support_comap h hg E N hs.transversalImpl

theorem generalizingMap_base_of_flat (h : Y ⟶ X) [AlgebraicGeometry.Flat h] :
    GeneralizingMap (fun y : Y => h.base y) :=
  AlgebraicGeometry.Flat.generalizingMap h

theorem isMonomialSplitting_comap_of_flat (h : Y ⟶ X) [AlgebraicGeometry.Flat h]
    {E : List X.IdealSheafData} {I M N : X.IdealSheafData} (hs : IsMonomialSplitting E I M N) :
    IsMonomialSplitting (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) :=
  isMonomialSplitting_comap_of_generalizingMap h (generalizingMap_base_of_flat h) hs

theorem isMonomialSplitting_comap_of_smooth (h : Y ⟶ X) [AlgebraicGeometry.Smooth h]
    {E : List X.IdealSheafData} {I M N : X.IdealSheafData} (hs : IsMonomialSplitting E I M N) :
    IsMonomialSplitting (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) := by
  have : AlgebraicGeometry.Flat h := inferInstance
  exact isMonomialSplitting_comap_of_flat h hs

namespace IsMonomialSplitting

theorem isMonomialSplittingGtComap {E : List X.IdealSheafData} {I M N : X.IdealSheafData}
    (hs : IsMonomialSplitting E I M N) (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] :
    IsMonomialSplitting (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) :=
  isMonomialSplitting_comap_of_smooth h hs

end IsMonomialSplitting

end FunctorialResolution
