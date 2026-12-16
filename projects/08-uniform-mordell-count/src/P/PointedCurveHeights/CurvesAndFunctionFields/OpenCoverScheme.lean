import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace AdjoinIntegralClosureCondition

open CategoryTheory AlgebraicGeometry

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

lemma specIdentity_6 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) : spec g ≫ spec f = spec (g.comp f) := by
  simp only [spec, ← Spec.map_comp]
  rfl

lemma fEqG_29 {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : spec f = spec g) :
    f = g := by
  have := Spec.map_injective h
  exact congrArg CommRingCat.Hom.hom this

lemma gIdentity_34 {C V L : Type} [CommRing C] [CommRing V] [CommRing L] (i : V →+* L)
    (hi : Function.Injective i) (g : C →+* L) (hg : ∀ c, ∃ v, i v = g c) :
    ∃ h : C →+* V, i.comp h = g := by
  choose f hf using hg
  let h : C →+* V :=
    { toFun := f
      map_one' := hi (by simp [hf])
      map_mul' := fun a b => hi (by simp [hf])
      map_zero' := hi (by simp [hf])
      map_add' := fun a b => hi (by simp [hf]) }
  refine ⟨h, ?_⟩
  ext c
  exact hf c

lemma adjoinLeArithmetic (ψ : K) : Algebra.adjoin R {ψ} ≤ existsCharZeroIsAlgClosed_2 R ψ := by
  intro x hx
  show IsIntegral (Algebra.adjoin R {ψ}) x
  exact isIntegral_algebraMap (x := (⟨x, hx⟩ : Algebra.adjoin R {ψ}))

lemma subsetAdjoinMem_8 (ψ : K) : ψ ∈ existsCharZeroIsAlgClosed_2 R ψ := adjoinLeArithmetic ψ (Algebra.subset_adjoin rfl)


lemma commSqHasLift_2 {X : Scheme.{0}} (t : X ⟶ Spec (.of R)) (ψ : K)
    (c : Spec (.of (existsCharZeroIsAlgClosed_2 R ψ)) ⟶ X) (hc : c ≫ t = spec (algebraMap R (existsCharZeroIsAlgClosed_2 R ψ)))
    (S : ValuativeCommSq t) (χ : existsCharZeroIsAlgClosed_2 R ψ →+* S.K) (hi : S.i₁ = spec χ ≫ c)
    (hψ : ∃ v : S.R, algebraMap S.R S.K v = χ ⟨ψ, subsetAdjoinMem_8 ψ⟩) : S.commSq.HasLift := by
  set σ : R →+* S.R := (Spec.preimage S.i₂).hom with hRoots_5
  have hσ : S.i₂ = spec σ := by simp [spec, σ]
  have hR : χ.comp (algebraMap R (existsCharZeroIsAlgClosed_2 R ψ)) = (algebraMap S.R S.K).comp σ := by
    apply fEqG_29
    rw [← specIdentity_6, ← specIdentity_6, ← hc, ← Category.assoc, ← hi, ← hσ]
    exact S.commSq.w
  have hinj : Function.Injective (algebraMap S.R S.K) := IsFractionRing.injective S.R S.K
  have hT : ∀ y (hy : y ∈ Algebra.adjoin R {ψ}),
      ∃ v, algebraMap S.R S.K v = χ ⟨y, adjoinLeArithmetic ψ hy⟩ := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact hψ
    | algebraMap r =>
      exact ⟨σ r, (congrArg (fun g => g r) hR).symm⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨v, hvImpl⟩ := ihx
      obtain ⟨w, hw⟩ := ihy
      refine ⟨v + w, ?_⟩
      rw [map_add, hvImpl, hw, ← map_add]
      rfl
    | mul x y hx hy ihx ihy =>
      obtain ⟨v, hvImpl⟩ := ihx
      obtain ⟨w, hw⟩ := ihy
      refine ⟨v * w, ?_⟩
      rw [map_mul, hvImpl, hw, ← map_mul]
      rfl
  let ballInProof : Algebra.adjoin R {ψ} →+* existsCharZeroIsAlgClosed_2 R ψ :=
    (Subalgebra.inclusion (adjoinLeArithmetic ψ)).toRingHom
  obtain ⟨τ, hτ⟩ := gIdentity_34 (algebraMap S.R S.K) hinj (χ.comp ballInProof) (fun y => hT y.1 y.2)
  have hA : ∀ x : existsCharZeroIsAlgClosed_2 R ψ, ∃ v, algebraMap S.R S.K v = χ x := by
    intro x
    obtain ⟨q, hq, evalDerivative_2⟩ := (x.2 : IsIntegral (Algebra.adjoin R {ψ}) (x : K))
    have h0 : q.eval₂ ballInProof x = 0 := by
      apply Subtype.val_injective
      have := Polynomial.hom_eval₂ q ballInProof (existsCharZeroIsAlgClosed_2 R ψ).val.toRingHom x
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val] at this
      rw [this]
      exact evalDerivative_2
    have hint : IsIntegral S.R (χ x) := by
      refine ⟨q.map τ, hq.map τ, ?_⟩
      rw [Polynomial.eval₂_map, hτ, ← Polynomial.hom_eval₂, h0, map_zero]
    exact (IsIntegrallyClosed.isIntegral_iff.mp hint)
  obtain ⟨ρ, hρ⟩ := gIdentity_34 (algebraMap S.R S.K) hinj χ hA
  refine ⟨⟨{ l := spec ρ ≫ c, fac_left := ?_, fac_right := ?_ }⟩⟩
  · change spec (algebraMap S.R S.K) ≫ spec ρ ≫ c = S.i₁
    rw [← Category.assoc, specIdentity_6, hρ, hi]
  · rw [Category.assoc, hc, specIdentity_6, hσ]
    congr 1
    apply RingHom.ext
    intro r
    apply hinj
    have := congrArg (fun g => g r) hR
    simp only [RingHom.comp_apply] at this ⊢
    rw [← this, ← hρ]
    rfl

lemma iEqSpec {X : Scheme.{0}} {A B D : Subalgebra R K} (hA : A ≤ D) (hB : B ≤ D)
    (caImpl : Spec (.of A) ⟶ X) (cbImpl : Spec (.of B) ⟶ X)
    (w : spec (Subalgebra.inclusion hA).toRingHom ≫ caImpl =
      spec (Subalgebra.inclusion hB).toRingHom ≫ cbImpl)
    (ψ ψ' : K) (hψ : ψ ∈ A) (hψ' : ψ' ∈ B) (hpp : ψ * ψ' = 1)
    (hD : ∀ f, f ∈ D ↔ ∃ n : ℕ, ψ ^ n * f ∈ A)
    {L : Type} [Field L] (χ : A →+* L) (hχ : χ ⟨ψ, hψ⟩ ≠ 0) (i : Spec (.of L) ⟶ X)
    (hi : i = spec χ ≫ caImpl) :
    ∃ χ' : B →+* L, i = spec χ' ≫ cbImpl ∧ χ' ⟨ψ', hψ'⟩ * χ ⟨ψ, hψ⟩ = 1 := by
  let : Algebra A D := (Subalgebra.inclusion hA).toRingHom.toAlgebra
  have hunit : IsUnit (algebraMap A D ⟨ψ, hψ⟩) :=
    isUnit_iff_exists_inv.mpr ⟨⟨ψ', hB hψ'⟩, Subtype.ext hpp⟩
  have hloc : IsLocalization (Submonoid.powers (⟨ψ, hψ⟩ : A)) D := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, n, rfl⟩
      rw [map_pow]
      exact hunit.pow n
    · intro z
      obtain ⟨n, hn⟩ := (hD z).mp z.2
      refine ⟨(⟨ψ ^ n * z, hn⟩, ⟨⟨ψ, hψ⟩ ^ n, n, rfl⟩), ?_⟩
      apply Subtype.ext
      change (z : K) * (ψ ^ n) = ψ ^ n * z
      ring
    · intro x y hxy
      exact ⟨1, by rw [Subalgebra.inclusion_injective hA hxy]⟩
  have hg : ∀ y : Submonoid.powers (⟨ψ, hψ⟩ : A), IsUnit (χ y) := by
    rintro ⟨y, n, rfl⟩
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr hχ).pow n
  let η : D →+* L := IsLocalization.lift hg
  have hη : η.comp (algebraMap A D) = χ := IsLocalization.lift_comp hg
  refine ⟨η.comp (Subalgebra.inclusion hB).toRingHom, ?_, ?_⟩
  · rw [hi, ← specIdentity_6, Category.assoc, ← w, ← Category.assoc, specIdentity_6]
    congr 2
    exact hη.symm
  · have h1 :
        (Subalgebra.inclusion hB).toRingHom ⟨ψ', hψ'⟩ * algebraMap A D ⟨ψ, hψ⟩ = 1 :=
      Subtype.ext (by rw [mul_comm]; exact hpp)
    rw [← hη, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, h1, map_one]

lemma commSqHasLift {X : Scheme.{0}} (t : X ⟶ Spec (.of R)) (ψ ψ' : K) (hpp : ψ * ψ' = 1)
    (c : Spec (.of (existsCharZeroIsAlgClosed_2 R ψ)) ⟶ X) (c' : Spec (.of (existsCharZeroIsAlgClosed_2 R ψ')) ⟶ X)
    [IsOpenImmersion c]
    (hc : c ≫ t = spec (algebraMap R (existsCharZeroIsAlgClosed_2 R ψ)))
    (hc' : c' ≫ t = spec (algebraMap R (existsCharZeroIsAlgClosed_2 R ψ')))
    {D : Subalgebra R K} (hA : existsCharZeroIsAlgClosed_2 R ψ ≤ D) (hB : existsCharZeroIsAlgClosed_2 R ψ' ≤ D)
    (w : spec (Subalgebra.inclusion hA).toRingHom ≫ c =
      spec (Subalgebra.inclusion hB).toRingHom ≫ c')
    (hD : ∀ f, f ∈ D ↔ ∃ n : ℕ, ψ ^ n * f ∈ existsCharZeroIsAlgClosed_2 R ψ)
    (S : ValuativeCommSq t) (hS : S.i₁ default ∈ Set.range c) : S.commSq.HasLift := by
  have hsub : Set.range S.i₁ ⊆ Set.range c := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y default]
  set f := IsOpenImmersion.lift c S.i₁ hsub with hf
  set χ := (Spec.preimage f).hom with hχ
  have hi : S.i₁ = spec χ ≫ c := by
    rw [← IsOpenImmersion.lift_fac c S.i₁ hsub, ← hf]
    simp [spec, χ]
  by_cases hvImpl : ∃ v : S.R, algebraMap S.R S.K v = χ ⟨ψ, subsetAdjoinMem_8 ψ⟩
  · exact commSqHasLift_2 t ψ c hc S χ hi hvImpl
  · have hNeInProof : χ ⟨ψ, subsetAdjoinMem_8 ψ⟩ ≠ 0 := fun h0 => hvImpl ⟨0, by rw [map_zero, h0]⟩
    obtain ⟨χ', hi', h1⟩ :=
      iEqSpec hA hB c c' w ψ ψ' (subsetAdjoinMem_8 ψ) (subsetAdjoinMem_8 ψ') hpp hD χ hNeInProof S.i₁ hi
    refine commSqHasLift_2 t ψ' c' hc' S χ' hi' ?_
    rcases ValuationRing.isInteger_or_isInteger S.R (χ ⟨ψ, subsetAdjoinMem_8 ψ⟩) with h | h
    · obtain ⟨v, hv'⟩ := h
      exact absurd ⟨v, hv'⟩ hvImpl
    · obtain ⟨v, hv'⟩ := h
      refine ⟨v, ?_⟩
      rw [hv']
      exact (eq_inv_of_mul_eq_one_left h1).symm

end AdjoinIntegralClosureCondition

open CategoryTheory AlgebraicGeometry

theorem openCoverScheme : BirationalCMFieldPropertiesCondition_7 := by
  intro lamInProof_101 iSupConstZero R K _ _ _ φ G hφ
  have := G.isOpenImmersion
  have := G.isOpenImmersion_2
  let 𝒰 : G.X.OpenCover := Scheme.Cover.mkOfCovers Bool
    (fun i => cond i (Spec (.of (existsCharZeroIsAlgClosed_2 R φ))) (Spec (.of (existsCharZeroIsAlgClosed_2 R φ⁻¹))))
    (fun i => match i with
      | true => G.a
      | false => G.b)
    (by
      intro x
      have hx : x ∈ Set.range G.a ∪ Set.range G.b := by rw [G.cover]; trivial
      rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact ⟨true, y, hy⟩
      · exact ⟨false, y, hy⟩)
    (by intro i; cases i <;> assumption)
  have hmem : φ ∈ ({φ, φ⁻¹} : Set K) := Set.mem_insert _ _
  have hmemImpl : φ⁻¹ ∈ ({φ, φ⁻¹} : Set K) := Set.mem_insert_of_mem _ rfl
  have : IsZariskiLocalAtSource @Smooth.{0} := HasRingHomProperty.instIsZariskiLocalAtSource
  have : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine ⟨fun hfin => ?_, fun hsmImpl => ?_⟩
  · have hft : ∀ ψ : K,
        Module.Finite (Algebra.adjoin R {ψ}) (integralClosure (Algebra.adjoin R {ψ}) K) →
          RingHom.FiniteType (algebraMap R (existsCharZeroIsAlgClosed_2 R ψ)) := by
      intro ψ h
      have h1 : RingHom.FiniteType (algebraMap R (Algebra.adjoin R {ψ})) :=
        RingHom.finiteType_algebraMap.mpr
          (Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton ψ))
      have h2 : RingHom.FiniteType
          (algebraMap (Algebra.adjoin R {ψ}) (integralClosure (Algebra.adjoin R {ψ}) K)) :=
        RingHom.finiteType_algebraMap.mpr inferInstance
      exact h2.comp h1
    have hsep := iSupConstZero R K φ G
    have hlft : LocallyOfFiniteType G.t := by
      refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType) 𝒰 (fun i => ?_)
      cases i
      · change LocallyOfFiniteType (G.b ≫ G.t)
        rw [G.hSpecIdentity, spec]
        exact HasRingHomProperty.Spec_iff.mpr (hft _ (hfin _ hmemImpl))
      · change LocallyOfFiniteType (G.a ≫ G.t)
        rw [G.wittVectorSingleLe, spec]
        exact HasRingHomProperty.Spec_iff.mpr (hft _ (hfin _ hmem))
    have hcpt : CompactSpace G.X := by
      refine ⟨?_⟩
      rw [← G.cover]
      exact (isCompact_range G.a.continuous).union (isCompact_range G.b.continuous)
    have hqc : QuasiCompact G.t :=  inferInstance
    have huc : UniversallyClosed G.t := by
      refine UniversallyClosed.of_valuativeCriterion G.t (fun S => ?_)
      have hA := (lamInProof_101 R K φ hφ).1
      have hB := (lamInProof_101 R K φ⁻¹ (inv_ne_zero hφ)).1
      rw [inv_inv, sup_comm] at hB
      have hx : S.i₁ default ∈ Set.range G.a ∪ Set.range G.b := by rw [G.cover]; trivial
      rcases hx with h | h
      · exact AdjoinIntegralClosureCondition.commSqHasLift G.t φ φ⁻¹ (mul_inv_cancel₀ hφ) G.a G.b G.wittVectorSingleLe G.hSpecIdentity
          le_sup_left le_sup_right G.meet.w hA S h
      · exact AdjoinIntegralClosureCondition.commSqHasLift G.t φ⁻¹ φ (inv_mul_cancel₀ hφ) G.b G.a G.hSpecIdentity G.wittVectorSingleLe
          le_sup_right le_sup_left G.meet.w.symm hB S h
    exact { toIsSeparated := hsep, toUniversallyClosed := huc, toLocallyOfFiniteType := hlft }
  · refine IsZariskiLocalAtSource.of_openCover (P := @Smooth) 𝒰 (fun i => ?_)
    cases i
    · change Smooth (G.b ≫ G.t)
      rw [G.hSpecIdentity, spec]
      exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr (hsmImpl _ hmemImpl))
    · change Smooth (G.a ≫ G.t)
      rw [G.wittVectorSingleLe, spec]
      exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr (hsmImpl _ hmem))

end Arithmetic.SmoothCurve
