import P.EffectiveAbelianVarieties.AnalyticCones.XIdentityEqSpecMap

namespace AllData

open NumberField AlgebraicNumberSetting CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : snocLast}

theorem expLtMatrix {A : OverSpecGrpGaloisData K} (P : MatrixMvPolynomialMatrixZeroLocus A) :
    ∃ S : Finset AlgebraicNumbers, ∀ g : DualCondition K, (∀ z ∈ S, g.1 z = z) → g • P = P := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of AlgebraicNumbers)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (P.xIdentity_2 x))
  have hr : Set.range P.xIdentity_2 ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.xIdentity_2 hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.xIdentity_2 := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K AlgebraicNumbers) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact MvPolynomialAlgebraicNumbers.xIdentityEqSpecMap P
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  refine ⟨T.image a, fun g hg => Pt.ext ?_⟩
  show specMapImpl (g.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ P.xIdentity_2 = _
  rw [← e, ← Category.assoc, specMapImpl, ← Spec.map_comp]
  congr 2
  ext z
  have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
  show g.1 (a z) = a z
  induction hz using Algebra.adjoin_induction with
  | mem y hy => exact hg _ (Finset.mem_image_of_mem _ hy)
  | algebraMap y =>
    have : a (algebraMap K R y) = y := congrArg (fun f : CommRingCat.of K ⟶ .of AlgebraicNumbers => f y) hab
    rw [this]
    exact g.2 _ y.2
  | add y y' _ _ h h' => rw [map_add, map_add, h, h']
  | mul y y' _ _ h h' => rw [map_mul, map_mul, h, h']

end AllData
