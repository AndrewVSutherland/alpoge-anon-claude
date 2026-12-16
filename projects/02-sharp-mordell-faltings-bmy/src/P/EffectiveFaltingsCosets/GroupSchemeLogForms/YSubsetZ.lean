import P.EffectiveFaltingsCosets.GroupSchemeLogForms.SubgroupOfCondition2

namespace AbelianSetting

namespace SpaceIsOpenCondition_5

open CategoryTheory AlgebraicGeometry

variable {K : Ground} {A : AbelianVariety K}

theorem ySubsetZ {Y Z : Set A.X.left} (hY : IsClosed Y) (hZImpl : IsClosed Z)
    (h : ∀ P : A.Point (algebraMap K Algebraic), Set.range P.left ⊆ Y → Set.range P.left ⊆ Z) : Y ⊆ Z := by
  intro y hy
  by_contra hyZ
  have := A.proper
  have : JacobsonSpace A.X.left := LocallyOfFiniteType.jacobsonSpace (Y := Spec _) A.X.hom
  obtain ⟨x, ⟨hExpEqTransLe, hxZImpl⟩, hx⟩ := nonempty_inter_closedPoints (Z := Y ∩ Zᶜ) ⟨y, hy, hyZ⟩
    (hY.isLocallyClosed.inter hZImpl.isOpen_compl.isLocallyClosed)
  have hfin : IsFinite (A.X.left.fromSpecResidueField x ≫ A.X.hom) := by
    have : IsClosedImmersion (A.X.left.fromSpecResidueField x) :=
      isClosed_singleton_iff_isClosedImmersion.mp hx
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  let ψ := Spec.preimage (A.X.left.fromSpecResidueField x ≫ A.X.hom)
  have hψ : ψ.hom.Finite := by
    rw [← IsFinite.SpecMap_iff, Spec.map_preimage]
    exact hfin
  letI : Algebra K (A.X.left.residueField x) := ψ.hom.toAlgebra
  have : Module.Finite K (A.X.left.residueField x) := hψ
  let φ : A.X.left.residueField x →ₐ[K] Algebraic := IsAlgClosed.lift
  let P : A.Point (algebraMap K Algebraic) :=
    Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ A.X.left.fromSpecResidueField x) (by
      change _ = Spec.map _
      rw [Category.assoc, ← Spec.map_preimage (A.X.left.fromSpecResidueField x ≫ A.X.hom),
        ← Spec.map_comp]
      congr 1
      ext a
      exact φ.commutes a)
  have hP : Set.range P.left ⊆ {x} := by
    rintro _ ⟨p, rfl⟩
    rw [← A.X.left.range_fromSpecResidueField x]
    exact ⟨_, rfl⟩
  obtain ⟨_, ⟨p, rfl⟩⟩ : (Set.range P.left).Nonempty := ⟨_, IsLocalRing.closedPoint Algebraic, rfl⟩
  have hpx : P.left p = x := hP ⟨p, rfl⟩
  exact hxZImpl (hpx ▸ h P (hP.trans (Set.singleton_subset_iff.mpr hExpEqTransLe)) ⟨p, rfl⟩)

end SpaceIsOpenCondition_5

end AbelianSetting
