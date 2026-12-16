import P.ArithmeticHyperbolicity.ModelsAndBlowups.HomogeneousLocalizationAway
import P.ArithmeticHyperbolicity.ModelsAndBlowups.PowIdentity

noncomputable section

open CategoryTheory AlgebraicGeometry Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.IsOpenImmersionIdealSheafDataTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}} {Y : Model k K}

theorem specIdentity_34 {A C B : Subalgebra k K} (hAC : A ≤ C) (hCB : C ≤ B) :
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hCB).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hAC).toRingHom) =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hAC.trans hCB)).toRingHom) := by
  rw [← Spec.map_comp]
  rfl

theorem baseIffCardIdentity {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : FunctorialResolution.IsBlowupAlongIdealSheaf π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X) (hopen : ∀ b, IsOpenImmersion (ι b))
    (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.chartImpl b).val.toRingHom) ≫ ι b = η)
    (hov : ∀ b c (q : PrimeSpectrum (Y.chartImpl b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.chartImpl b) ∉ q.asIdeal)
    (G : FlatComapBoundMemSpanData Y) (hG : ∀ b, idealMvPolynomial_12 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j j' : Fin (G.cardIdentity.M + 1)) (q : PrimeSpectrum (G.cardIdentity.chartImpl j)) :
    (∃ q', (homogeneousLocalizationAway_2 hπ ι G hG j').base q' = (homogeneousLocalizationAway_2 hπ ι G hG j).base q) ↔
      (⟨G.cardIdentity.x j' / G.cardIdentity.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ : G.cardIdentity.chartImpl j) ∉
        q.asIdeal := by
  have ht0Impl : G.cardIdentity.x j' / G.cardIdentity.x j ≠ 0 := div_ne_zero (G.cardIdentity.x_ne j') (G.cardIdentity.x_ne j)
  constructor
  · rintro ⟨q', hq'⟩
    have := isOpenImmersion_3 hπ ι hopen G hG j'
    let O := (homogeneousLocalizationAway_2 hπ ι G hG j) ⁻¹ᵁ (homogeneousLocalizationAway_2 hπ ι G hG j').opensRange
    have hPolynomialIdentity_4 : q ∈ O := ⟨q', hq'⟩
    obtain ⟨_, ⟨s, rfl⟩, hqs, hSMemO⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (u := (O : Set (Spec (CommRingCat.of (G.cardIdentity.chartImpl j))))) hPolynomialIdentity_4 O.2
    have hs : s ∉ q.asIdeal := hqs
    have hs0 : (s : K) ≠ 0 := fun h0 =>
      hs (by rw [show s = 0 from Subtype.ext h0]; exact q.asIdeal.zero_mem)
    let B : Subalgebra k K := G.cardIdentity.chartImpl j ⊔ Algebra.adjoin k {(s : K)⁻¹}
    have hValuationEqBy_6 : G.cardIdentity.chartImpl j ≤ B := le_sup_left
    have hLeSupRightIdentity : (s : K)⁻¹ ∈ B := le_sup_right (a := G.cardIdentity.chartImpl j) (Algebra.subset_adjoin rfl)
    have hunit : ∀ P : PrimeSpectrum B, Subalgebra.inclusion hValuationEqBy_6 s ∉ P.asIdeal := by
      intro P hP
      apply P.isPrime.ne_top
      refine Ideal.eq_top_of_isUnit_mem _ hP
        (isUnit_iff_exists_inv.mpr ⟨⟨_, hLeSupRightIdentity⟩, Subtype.ext ?_⟩)
      simp only [Subalgebra.coe_inclusion, MulMemClass.coe_mul, OneMemClass.coe_one]
      exact mul_inv_cancel₀ hs0
    let h := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hValuationEqBy_6).toRingHom) ≫
      homogeneousLocalizationAway_2 hπ ι G hG j
    have hh : Spec.map (CommRingCat.ofHom B.val.toRingHom) ≫ h =
        Spec.map (CommRingCat.ofHom (G.cardIdentity.chartImpl 0).val.toRingHom) ≫
          homogeneousLocalizationAway_2 hπ ι G hG 0 := by
      rw [← Category.assoc, ← Spec.map_comp]
      exact specIdentity_9 hπ ι η hη G hG j
    have hr : ∀ Q, ∃ q'', (homogeneousLocalizationAway_2 hπ ι G hG j').base q'' = h.base Q := by
      intro Q
      have hP : PrimeSpectrum.comap (Subalgebra.inclusion hValuationEqBy_6).toRingHom Q ∈
          (O : Set (Spec (CommRingCat.of (G.cardIdentity.chartImpl j)))) := hSMemO (hunit Q)
      obtain ⟨q'', hq''⟩ := hP
      exact ⟨q'', hq''⟩
    obtain ⟨hAB, -⟩ := hEqSpec (A := G.cardIdentity.chartImpl j') (B := B)
      (homogeneousLocalizationAway_2 hπ ι G hG j') _ (specIdentity_9 hπ ι η hη G hG j') h hh hr
    have hAlgOfSizeIdentity : (G.cardIdentity.x j' / G.cardIdentity.x j)⁻¹ ∈ B := by
      rw [inv_div]
      exact hAB (Algebra.subset_adjoin ⟨j, rfl⟩)
    obtain ⟨Q, hQ⟩ := asIdealIdentity_6 hValuationEqBy_6 s hLeSupRightIdentity (powMemA_2 _ s) q hs
    intro ht
    have hQMembership : Subalgebra.inclusion hValuationEqBy_6
        (⟨G.cardIdentity.x j' / G.cardIdentity.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ : G.cardIdentity.chartImpl j) ∈
          Q.asIdeal := by
      have hmem : (⟨G.cardIdentity.x j' / G.cardIdentity.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ :
          G.cardIdentity.chartImpl j) ∈ Q.asIdeal.comap (Subalgebra.inclusion hValuationEqBy_6).toRingHom := hQ ▸ ht
      exact hmem
    apply Q.isPrime.ne_top
    refine Ideal.eq_top_of_isUnit_mem _ hQMembership
      (isUnit_iff_exists_inv.mpr ⟨⟨_, hAlgOfSizeIdentity⟩, Subtype.ext ?_⟩)
    simp only [Subalgebra.coe_inclusion, MulMemClass.coe_mul, OneMemClass.coe_one]
    exact mul_inv_cancel₀ ht0Impl
  · intro ht
    have := hopen (G.inlInr_21 j)
    let B : Subalgebra k K := G.cardIdentity.chartImpl j ⊔ G.cardIdentity.chartImpl j'
    have hValuationEqBy_6 : G.cardIdentity.chartImpl j ≤ B := le_sup_left
    have hCardIdentityEqLeSupRight : G.cardIdentity.chartImpl j' ≤ B := le_sup_right
    have hAlgOfSizeIdentity : (G.cardIdentity.x j' / G.cardIdentity.x j)⁻¹ ∈ B := by
      rw [inv_div]
      exact hCardIdentityEqLeSupRight (Algebra.subset_adjoin ⟨j, rfl⟩)
    obtain ⟨Q, hQ⟩ := asIdealIdentity_6 hValuationEqBy_6
      ⟨G.cardIdentity.x j' / G.cardIdentity.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ hAlgOfSizeIdentity
      (powMemChart G.cardIdentity j j') q ht
    have hiB : Y.chartImpl (G.inlInr_21 j) ≤ B := (G.chartLeCardIdentity j).trans hValuationEqBy_6
    have hChartIdentity_3 : Y.chartImpl (G.inlInr_21 j') ≤ B := (G.chartLeCardIdentity j').trans hCardIdentityEqLeSupRight
    have hSubmoduleDepMembership : Y.chartImpl (G.inlInr_21 j) ⊔ Y.chartImpl (G.inlInr_21 j') ≤ B := sup_le hiB hChartIdentity_3
    have hcart : FunctorialResolution.IsLocallyGeneratedByNonZeroDivisor (J.comap
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hiB).toRingHom) ≫
          ι (G.inlInr_21 j))) := by
      refine isLocallyGeneratedByNonZeroDivisor_2 J (ι (G.inlInr_21 j)) (G.a (G.inlInr_21 j)) (hG _) _
        (G.indexInProof_4 j) ?_ ?_
      · intro h0
        apply G.valueNeZero_44 (G.inlInr_21 j) (G.indexInProof_4 j)
        have := congrArg Subtype.val h0
        simpa using this
      · intro m
        refine ⟨⟨G.g m / G.g (G.indexInProof_4 j), hValuationEqBy_6 (G.indexMemCardIdentity j m)⟩, Subtype.ext ?_⟩
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_inclusion,
          MulMemClass.coe_mul]
        rw [mul_comm]
        exact (G.aevalAevalIdentity_2 _ _ _).symm
    have e₁ : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hValuationEqBy_6).toRingHom) ≫
        homogeneousLocalizationAway_2 hπ ι G hG j) ≫ π =
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hiB).toRingHom) ≫
            ι (G.inlInr_21 j) := by
      rw [Category.assoc, arithmeticHyperbolicEq_2, specCommRingCat_2, ← Category.assoc,
        specIdentity_34]
    have e₂ : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hCardIdentityEqLeSupRight).toRingHom) ≫
        homogeneousLocalizationAway_2 hπ ι G hG j') ≫ π =
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hiB).toRingHom) ≫
            ι (G.inlInr_21 j) := by
      rw [Category.assoc, arithmeticHyperbolicEq_2, specCommRingCat_2, ← Category.assoc,
        specIdentity_34,
        ← specIdentity_34 (le_sup_right : Y.chartImpl (G.inlInr_21 j') ≤
          Y.chartImpl (G.inlInr_21 j) ⊔ Y.chartImpl (G.inlInr_21 j')) hSubmoduleDepMembership, Category.assoc,
        ← specIdentity_17 ι hopen η hη hov, ← Category.assoc, specIdentity_34]
    have hEqImpl := uniqueEq hπ hcart e₁ e₂
    refine ⟨(Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hCardIdentityEqLeSupRight).toRingHom)).base Q, ?_⟩
    have hq : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hValuationEqBy_6).toRingHom)).base Q = q :=
      PrimeSpectrum.ext hQ
    rw [← hq]
    exact (congrArg (fun f => f.base Q) hEqImpl).symm

end Arithmetic.Hyperbolic.IsOpenImmersionIdealSheafDataTheory
