import Mathlib
import R.ResolutionOfSingularities.StrictTransforms.AwayCoordGenEquivMvPolynomial
import R.ResolutionOfSingularities.StrictTransforms.StrictTransformChart
import R.ResolutionOfSingularities.EtaleCoordinates.HasEtaleCoordCodim
import R.ResolutionOfSingularities.EtaleCoordinates.CoordinateSubscheme
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.BlowupsOfSchemes.BlowupSequences.MaximalContactCover
import R.BlowupsOfSchemes.BlowupSequences.DisjointUnionCover
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

private theorem comapEqBot_2 {W : Scheme.{u}} (J : W.IdealSheafData) :
    J.comap J.subschemeι = ⊥ := by
  simp [Scheme.IdealSheafData.comap]

theorem card_complEmbPreimage (m : ℕ) (S : Finset (Fin m)) (a : Fin m) (ha : a ∈ S) :
    (complEmbPreimage m S a).card = S.card - 1 := by
  classical
  rw [← Finset.card_erase_of_mem ha]
  refine Finset.card_bij (fun t _ => complOrderEmb m ({a} : Finset (Fin m)) t) ?_ ?_ ?_
  · intro t ht
    rw [mem_complEmbPreimage] at ht
    refine Finset.mem_erase.mpr ⟨?_, ht⟩
    intro hcontra
    exact (complOrderEmb_notMem m {a} t) (by rw [hcontra]; exact Finset.mem_singleton_self a)
  · intro t₁ _ t₂ _ hEqImpl
    exact (complOrderEmb m ({a} : Finset (Fin m))).injective hEqImpl
  · intro b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_erase.mp hb
    obtain ⟨t, ht⟩ := exists_complOrderEmb_eq m ({a} : Finset (Fin m)) (by simpa using hb1)
    exact ⟨t, mem_complEmbPreimage_of_complOrderEmb_eq m S a hb2 ht, ht⟩

namespace MaximalContactCover

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

theorem toCoverDataEqBot (C : MaximalContactCover p τ I c) :
    C.toCoverData.iInfImageIdeal.comap C.toCoverData.iInfImageIdeal.subschemeι = ⊥ :=
  comapEqBot_2 C.toCoverData.iInfImageIdeal

theorem ker_pullbackFiberToHypersurface (C : MaximalContactCover p τ I c) [IsClosedImmersion τ] :
    Scheme.Hom.ker C.pullbackFiberToHypersurface =
      (Scheme.Hom.ker C.pullbackFiberToTotal).comap C.toCoverData.iInfImageIdeal.subschemeι := by
  have h := Scheme.Hom.ker_comp C.pullbackFiberToHypersurface C.toCoverData.iInfImageIdeal.subschemeι
  rw [C.pullbackFiberToHypersurfaceEq] at h
  rw [h, comap_map_of_isClosedImmersion]

theorem hasEtaleCoordCodim_pullbackFiberToHypersurface (C : MaximalContactCover p τ I c) [IsClosedImmersion τ] :
    HasEtaleCoordCodim (C.toCoverData.iInfImageIdeal.subschemeι ≫ C.proj ≫ p) C.pullbackFiberToHypersurface
      (c - 1) := by
  intro x
  obtain ⟨i, y, hy⟩ :=
    MaxContactReduction.FiniteOpenCoverWithIdeals.baseEqX C.toCoverData (C.pullbackFiberToTotal.base x)
  have hmemU : C.pullbackFiberToTotal.base x ∈ C.toCoverData.summandOpen i := by
    rw [← hy]
    exact Set.mem_range_self y
  have hprojmem : C.toCoverData.disjointUnionMap.base (C.pullbackFiberToTotal.base x) ∈ C.toCoverData.opensImpl i := by
    rw [← hy]
    exact MaxContactReduction.FiniteOpenCoverWithIdeals.disjointUnionMapMemOpens C.toCoverData i y
  have h1 : τ.base (C.pullbackFiberToBase.base x)
      = C.toCoverData.disjointUnionMap.base (C.pullbackFiberToTotal.base x) := by
    have h0 : C.pullbackFiberToBase ≫ τ = C.pullbackFiberToTotal ≫ C.proj := Limits.pullback.condition
    have h2 := congrArg (fun f : C.pullbackFiber ⟶ X' => f.base x) h0
    simpa using h2
  rcases C.adapted i with ⟨-, hfarImpl⟩ | ⟨n, ch, S, j, hcard, hjSImpl, hkerImpl, hloc⟩
  · exfalso
    refine hfarImpl (C.pullbackFiberToBase.base x) ?_
    rw [h1]
    exact hprojmem
  · have hUaff : IsAffineOpen (C.toCoverData.summandOpen i) :=
      MaxContactReduction.FiniteOpenCoverWithIdeals.isAffineOpen_summandOpen C.toCoverData i (C.isAffine i)
    have hkse : Scheme.Hom.ker C.pullbackFiberToTotal
        = (Scheme.Hom.ker τ).comap C.toCoverData.disjointUnionMap := C.ker_pullbackFiberToTotal
    have hH : restrictIdeal C.toCoverData.iInfImageIdeal (C.toCoverData.summandOpen i) =
        (C.toCoverData.summandEtaleChart i ch).coordIdeal {j} := by
      rw [MaxContactReduction.FiniteOpenCoverWithIdeals.restrictIdeal_iInfImageIdeal_summandOpen C.toCoverData i,
        MaxContactReduction.FiniteOpenCoverWithIdeals.summandEtaleChart_coordIdeal C.toCoverData i ch {j}, hloc]
    have h2 := MaxContactReduction.FiniteOpenCoverWithIdeals.restrictIdeal_comap_disjointUnionMap_summandOpen
      C.toCoverData i (Scheme.Hom.ker τ)
    have h3 := MaxContactReduction.FiniteOpenCoverWithIdeals.summandEtaleChart_coordIdeal C.toCoverData i ch S
    have hZImpl : restrictIdeal (Scheme.Hom.ker C.pullbackFiberToTotal) (C.toCoverData.summandOpen i) =
        (C.toCoverData.summandEtaleChart i ch).coordIdeal S := by
      rw [hkse, h3]
      exact h2.trans (by rw [hkerImpl])
    have hb : C.toCoverData.iInfImageIdeal.subschemeι.base (C.pullbackFiberToHypersurface.base x)
        = C.pullbackFiberToTotal.base x := by
      have h4 := congrArg (fun f : C.pullbackFiber ⟶ C.toCoverData.disjointUnionImpl => f.base x)
        C.pullbackFiberToHypersurfaceEq
      simpa using h4
    refine ⟨C.toCoverData.iInfImageIdeal.subschemeι ⁻¹ᵁ C.toCoverData.summandOpen i, ?_,
      n - ({j} : Finset (Fin n)).card,
      (C.toCoverData.summandEtaleChart i ch).restrictToSubscheme hUaff C.toCoverData.iInfImageIdeal {j} hH,
      complEmbPreimage n S j, ?_, ?_⟩
    · show C.toCoverData.iInfImageIdeal.subschemeι.base (C.pullbackFiberToHypersurface.base x) ∈
        C.toCoverData.summandOpen i
      rw [hb]
      exact hmemU
    · rw [card_complEmbPreimage n S j hjSImpl, hcard]
    · rw [C.ker_pullbackFiberToHypersurface]
      exact restrictIdealEqRestrictToSubscheme (C.toCoverData.summandEtaleChart i ch)
        hUaff (Scheme.Hom.ker C.pullbackFiberToTotal) C.toCoverData.iInfImageIdeal S j hZImpl hH

theorem isIso_pullbackFiberToHypersurface_of_eq_one (C : MaximalContactCover p τ I c) [IsClosedImmersion τ] (hc : c = 1) :
    IsIso C.pullbackFiberToHypersurface := by
  have hkse : Scheme.Hom.ker C.pullbackFiberToTotal
      = (Scheme.Hom.ker τ).comap C.toCoverData.disjointUnionMap := C.ker_pullbackFiberToTotal
  have hkeyImpl : Scheme.Hom.ker C.pullbackFiberToTotal = C.toCoverData.iInfImageIdeal := by
    rw [hkse]
    refine MaxContactReduction.FiniteOpenCoverWithIdeals.jIdentity_12 C.toCoverData (fun i => ?_)
    have e1 : C.toCoverData.iInfImageIdeal.comap (C.toCoverData.iteratedPreimageDisjointUnion i)
        = C.toCoverData.localIdeal i :=
      MaxContactReduction.FiniteOpenCoverWithIdeals.iInfImageIdealEqLocalIdeal C.toCoverData i
    have e2 : ((Scheme.Hom.ker τ).comap C.toCoverData.disjointUnionMap).comap
          (C.toCoverData.iteratedPreimageDisjointUnion i)
        = restrictIdeal (Scheme.Hom.ker τ) (C.toCoverData.opensImpl i) := by
      rw [← Scheme.IdealSheafData.comap_comp,
        MaxContactReduction.FiniteOpenCoverWithIdeals.disjointUnionMapEqOpens C.toCoverData i]
    rw [e1, e2]
    rcases C.adapted i with ⟨hloc, hfarImpl⟩ | ⟨n, ch, S, j, hcard, hjSImpl, hkerImpl, hloc⟩
    · rw [hloc]
      exact restrictIdeal_ker_eq_top_of_not_mem τ (C.toCoverData.opensImpl i) hfarImpl
    · have hS : S = {j} := by
        have h1 : S.card = 1 := by rw [hcard, hc]
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        subst ha
        rw [Finset.mem_singleton] at hjSImpl
        rw [hjSImpl]
      rw [hkerImpl, hloc, hS]
  have hker0 : Scheme.Hom.ker C.pullbackFiberToHypersurface = ⊥ := by
    rw [C.ker_pullbackFiberToHypersurface, hkeyImpl, C.toCoverDataEqBot]
  exact IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hker0

end MaximalContactCover

end FunctorialResolution

end
