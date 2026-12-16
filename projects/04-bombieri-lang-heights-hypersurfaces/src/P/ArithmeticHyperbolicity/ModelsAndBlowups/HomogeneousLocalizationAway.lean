import P.ArithmeticHyperbolicity.ModelsAndBlowups.IsOpenImmersion
import P.ArithmeticHyperbolicity.ModelsAndBlowups.FlatComapBoundMemSpanDataIndex

noncomputable section

open CategoryTheory AlgebraicGeometry Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.IsOpenImmersionIdealSheafDataTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}} {Y : Model k K}

def specCommRingCat_2 (ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X) (G : FlatComapBoundMemSpanData Y)
    (j : Fin (G.cardIdentity.M + 1)) : Spec (CommRingCat.of (G.cardIdentity.chartImpl j)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (G.chartLeCardIdentity j)).toRingHom) ≫ ι (G.inlInr_21 j)

theorem valueNeZero_471 (G : FlatComapBoundMemSpanData Y) (i : Fin (Y.M + 1)) (l : Fin (G.R + 1)) : G.a i l ≠ 0 := fun h =>
  G.valueNeZero_44 i l (by rw [h]; rfl)

theorem isLocallyGeneratedByNonZeroDivisor_11 {J : X.IdealSheafData}
    (ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X) (G : FlatComapBoundMemSpanData Y)
    (hG : ∀ b, idealMvPolynomial_12 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j : Fin (G.cardIdentity.M + 1)) : FunctorialResolution.IsLocallyGeneratedByNonZeroDivisor (J.comap (specCommRingCat_2 ι G j)) := by
  refine isLocallyGeneratedByNonZeroDivisor_2 J (ι (G.inlInr_21 j)) (G.a (G.inlInr_21 j)) (hG _) _
    (G.indexInProof_4 j) ?_ ?_
  · intro h
    apply G.valueNeZero_44 (G.inlInr_21 j) (G.indexInProof_4 j)
    have := congrArg Subtype.val h
    simpa using this
  · intro m
    refine ⟨⟨G.g m / G.g (G.indexInProof_4 j), G.indexMemCardIdentity j m⟩, Subtype.ext ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_inclusion,
      MulMemClass.coe_mul]
    rw [mul_comm]
    exact (G.aevalAevalIdentity_2 _ _ _).symm

def homogeneousLocalizationAway_2 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : FunctorialResolution.IsBlowupAlongIdealSheaf π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X) (G : FlatComapBoundMemSpanData Y)
    (hG : ∀ b, idealMvPolynomial_12 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j : Fin (G.cardIdentity.M + 1)) : Spec (CommRingCat.of (G.cardIdentity.chartImpl j)) ⟶ X' :=
  (hπ.2 _ (specCommRingCat_2 ι G j) (isLocallyGeneratedByNonZeroDivisor_11 ι G hG j)).exists.choose

theorem arithmeticHyperbolicEq_2 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : FunctorialResolution.IsBlowupAlongIdealSheaf π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X) (G : FlatComapBoundMemSpanData Y)
    (hG : ∀ b, idealMvPolynomial_12 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j : Fin (G.cardIdentity.M + 1)) : homogeneousLocalizationAway_2 hπ ι G hG j ≫ π = specCommRingCat_2 ι G j :=
  (hπ.2 _ (specCommRingCat_2 ι G j) (isLocallyGeneratedByNonZeroDivisor_11 ι G hG j)).exists.choose_spec

theorem isOpenImmersion_3 {π : X' ⟶ X} {J : X.IdealSheafData}
    (hπ : FunctorialResolution.IsBlowupAlongIdealSheaf π J) (ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X)
    (hopen : ∀ b, IsOpenImmersion (ι b)) (G : FlatComapBoundMemSpanData Y)
    (hG : ∀ b, idealMvPolynomial_12 J (ι b) = Ideal.span (Set.range (G.a b))) (j : Fin (G.cardIdentity.M + 1)) :
    IsOpenImmersion (homogeneousLocalizationAway_2 hπ ι G hG j) := by
  have := hopen (G.inlInr_21 j)
  exact isOpenImmersion_5 hπ (G.chartLeCardIdentity j) (hG _) (fun m => G.g m / G.g (G.indexInProof_4 j))
    (G.indexMemCardIdentity j) (G.indexInProof_4 j) (fun m => G.aevalAevalIdentity_2 _ _ _) (G.yMemAdjoin j)
    (valueNeZero_471 G _ _) (arithmeticHyperbolicEq_2 hπ ι G hG j)

theorem isLocallyGeneratedByNonZeroDivisor_9 {J : X.IdealSheafData}
    (ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.chartImpl b).val.toRingHom) ≫ ι b = η)
    (G : FlatComapBoundMemSpanData Y) (hG : ∀ b, idealMvPolynomial_12 J (ι b) = Ideal.span (Set.range (G.a b))) :
    FunctorialResolution.IsLocallyGeneratedByNonZeroDivisor (J.comap η) := by
  rw [← hη 0]
  refine isLocallyGeneratedByNonZeroDivisor_2 J (ι 0) (G.a 0) (hG 0) _ 0 (G.valueNeZero_44 0 0) ?_
  intro m
  exact (isUnit_iff_ne_zero.mpr (G.valueNeZero_44 0 0)).dvd

theorem specIdentity_9 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : FunctorialResolution.IsBlowupAlongIdealSheaf π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.chartImpl b).val.toRingHom) ≫ ι b = η)
    (G : FlatComapBoundMemSpanData Y) (hG : ∀ b, idealMvPolynomial_12 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j : Fin (G.cardIdentity.M + 1)) :
    Spec.map (CommRingCat.ofHom (G.cardIdentity.chartImpl j).val.toRingHom) ≫ homogeneousLocalizationAway_2 hπ ι G hG j =
      Spec.map (CommRingCat.ofHom (G.cardIdentity.chartImpl 0).val.toRingHom) ≫
        homogeneousLocalizationAway_2 hπ ι G hG 0 := by
  have key : ∀ j, (Spec.map (CommRingCat.ofHom (G.cardIdentity.chartImpl j).val.toRingHom) ≫
      homogeneousLocalizationAway_2 hπ ι G hG j) ≫ π = η := by
    intro j
    rw [Category.assoc, arithmeticHyperbolicEq_2, specCommRingCat_2, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    exact hη (G.inlInr_21 j)
  exact uniqueEq hπ (isLocallyGeneratedByNonZeroDivisor_9 ι η hη G hG) (key j) (key 0)

theorem specIdentity_11 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : FunctorialResolution.IsBlowupAlongIdealSheaf π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X) (G : FlatComapBoundMemSpanData Y)
    (hG : ∀ b, idealMvPolynomial_12 J (ι b) = Ideal.span (Set.range (G.a b)))
    {f : X ⟶ Spec (CommRingCat.of k)}
    (hf : ∀ b, ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.chartImpl b))))
    (j : Fin (G.cardIdentity.M + 1)) :
    homogeneousLocalizationAway_2 hπ ι G hG j ≫ π ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k (G.cardIdentity.chartImpl j))) := by
  rw [← Category.assoc, arithmeticHyperbolicEq_2, specCommRingCat_2, Category.assoc, hf, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  rfl

theorem baseIdentity_3 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : FunctorialResolution.IsBlowupAlongIdealSheaf π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X) (hopen : ∀ b, IsOpenImmersion (ι b))
    (G : FlatComapBoundMemSpanData Y) (hG : ∀ b, idealMvPolynomial_12 J (ι b) = Ideal.span (Set.range (G.a b)))
    (hcov : ∀ x : X, ∃ b q, (ι b).base q = x) (x' : X') :
    ∃ j q, (homogeneousLocalizationAway_2 hπ ι G hG j).base q = x' := by
  have : ∀ b, IsOpenImmersion (ι b) := hopen
  obtain ⟨i, q, hq⟩ := hcov (π.base x')
  have hx : x' ∈ π ⁻¹ᵁ (ι i ''ᵁ ⊤) := ⟨q, trivial, hq⟩
  obtain ⟨l, W, hWa, hW, hxW, hC, -⟩ := valueNeZero_128 hπ (hG i) hx
  have tr : ∀ (i' : Fin (Y.M + 1)) (l' : Fin (G.R + 1)) (j : Fin (G.cardIdentity.M + 1))
      (_ : G.inlInr_21 j = i') (_ : G.indexInProof_4 j = l') (hW' : W ≤ π ⁻¹ᵁ (ι i' ''ᵁ ⊤)),
      CoordBlowupChartRingNonZeroCondition π (ι i') (G.a i') l' W hW' → ∃ q, (homogeneousLocalizationAway_2 hπ ι G hG j).base q = x' := by
    intro i' l' j hj1 hj2 hW' hC'
    subst hj1 hj2
    exact ⟨_, (baseIdentity_7 hπ (G.chartLeCardIdentity j) (hG _) _ (G.indexMemCardIdentity j) _
      (fun m => G.aevalAevalIdentity_2 _ _ _) (G.yMemAdjoin j) (valueNeZero_471 G _ _)
      (arithmeticHyperbolicEq_2 hπ ι G hG j) hWa hW' hC' hxW).choose_spec⟩
  exact ⟨_, tr i l (G.index (i, l)) (by simp) (by simp) hW hC⟩

end Arithmetic.Hyperbolic.IsOpenImmersionIdealSheafDataTheory
