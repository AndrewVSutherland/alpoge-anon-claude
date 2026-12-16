import P.FaltingsHeightBounds.SemiabelianReduction.Spec

noncomputable section

namespace Arithmetic.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron

namespace mulEquivToEquiv

open scoped Obj

theorem overIdentity_10 {X Y : Scheme.{0}} (f : X ⟶ Y) (A : Over X) (G : Grp (Over Y))
    (u v : (Over.map f).obj A ⟶ G.X) :
    (Over.mapPullbackAdj f).homEquiv A G.X (u * v) =
      (Over.mapPullbackAdj f).homEquiv A G.X u * (Over.mapPullbackAdj f).homEquiv A G.X v := by
  simp only [Adjunction.homEquiv_unit, Functor.map_mul, MonObj.comp_mul]

end mulEquivToEquiv

theorem mulEquivToEquiv : SchemeSpecCondition := by
  intro R S _ _ e G Y y y' h
  subst h
  refine ⟨MulEquiv.symm
    { toEquiv := (Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom e))).homEquiv (Over.mk y) G.X
      map_mul' := fun u v => mulEquivToEquiv.overIdentity_10 _ (Over.mk y) G u v }, fun P => ?_⟩
  rfl

end Arithmetic.AbelianHeights.Semiabelian
