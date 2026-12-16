import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace ValuationSubringIsPullbackCondition

open CategoryTheory Limits AlgebraicGeometry

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

def IndexMatrixCondition (R : Subalgebra O K) (S : Subalgebra F K) : Prop :=
  R ≤ S.restrictScalars O ∧ ∀ x ∈ S, ∃ c : O, c ≠ 0 ∧ algebraMap O K c * x ∈ R

def mvPolynomialIdentity_12 {R : Subalgebra O K} {S : Subalgebra F K} (h : IndexMatrixCondition R S) : R →+* S :=
  (Subalgebra.inclusion h.1).toRingHom

theorem isLocalizationAlgebraMapSubmonoid {R : Subalgebra O K} {S : Subalgebra F K} (h : IndexMatrixCondition R S) :
    @IsLocalization R _ (Algebra.algebraMapSubmonoid R (nonZeroDivisors O)) S _
      (mvPolynomialIdentity_12 h).toAlgebra := by
  let _ : Algebra R S := (mvPolynomialIdentity_12 h).toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, c, hc, rfl⟩
    have hc0 : (c : F) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hc (Subtype.ext h0)
    refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap F K (c : F)⁻¹, S.algebraMap_mem _⟩, ?_⟩
    apply Subtype.ext
    change algebraMap O K c * algebraMap F K (c : F)⁻¹ = 1
    rw [IsScalarTower.algebraMap_apply O F K, ← map_mul]
    change algebraMap F K ((c : F) * (c : F)⁻¹) = 1
    rw [mul_inv_cancel₀ hc0, map_one]
  · intro z
    obtain ⟨c, hc, hz⟩ := h.2 z z.2
    refine ⟨⟨⟨_, hz⟩, ⟨algebraMap O R c, c, mem_nonZeroDivisors_of_ne_zero hc, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change (z : K) * algebraMap O K c = algebraMap O K c * z
    ring
  · intro x y hxy
    refine ⟨1, ?_⟩
    have : (x : K) = y := congrArg (fun z : S => (z : K)) hxy
    rw [Subtype.ext this]

theorem towerImpl {R : Subalgebra O K} {S : Subalgebra F K} (h : IndexMatrixCondition R S) :
    @IsScalarTower R S K (mvPolynomialIdentity_12 h).toAlgebra.toSMul _ _ :=
  let _ : Algebra R S := (mvPolynomialIdentity_12 h).toAlgebra
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem isPullbackSpec_3 {R : Subalgebra O K} {S : Subalgebra F K} (h : IndexMatrixCondition R S) :
    IsPullback (spec (mvPolynomialIdentity_12 h)) (spec (algebraMap F S)) (spec (algebraMap O R))
      (spec O.subtype) := by
  let _ : Algebra R S := (mvPolynomialIdentity_12 h).toAlgebra
  have : IsScalarTower O R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := isLocalizationAlgebraMapSubmonoid h
  have : Algebra.IsPushout O R F S :=
    Algebra.isPushout_of_isLocalization (nonZeroDivisors O) F R S
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout O R F S)



theorem adjoinInProof_13 (ψ : K) : IndexMatrixCondition (Algebra.adjoin O {ψ}) (Algebra.adjoin F {ψ}) := by
  refine ⟨Algebra.adjoin_le (by
    rw [Set.singleton_subset_iff, Subalgebra.coe_restrictScalars]
    exact Algebra.subset_adjoin (Set.mem_singleton ψ)), ?_⟩
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    exact ⟨1, one_ne_zero, by rw [map_one, one_mul]; exact Algebra.subset_adjoin hy⟩
  | algebraMap f =>
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors O) f
    refine ⟨b, nonZeroDivisors.coe_ne_zero b, ?_⟩
    have : algebraMap O K b * algebraMap F K f = algebraMap O K a := by
      rw [IsScalarTower.algebraMap_apply O F K, IsScalarTower.algebraMap_apply O F K a, ← map_mul,
        mul_comm, hab]
    rw [this]
    exact Subalgebra.algebraMap_mem _ a
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have : algebraMap O K (c * d) * (x + y) =
        algebraMap O K d * (algebraMap O K c * x) + algebraMap O K c * (algebraMap O K d * y) := by
      rw [map_mul]; ring
    rw [this]
    exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ d) hcx)
      (mul_mem (Subalgebra.algebraMap_mem _ c) hdy)
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have : algebraMap O K (c * d) * (x * y) = (algebraMap O K c * x) * (algebraMap O K d * y) := by
      rw [map_mul]; ring
    rw [this]
    exact mul_mem hcx hdy

theorem xMemAlgebraicIndependent {R : Type} [CommRing R] [Algebra R K] (ψ x : K) :
    x ∈ existsCharZeroIsAlgClosed_2 R ψ ↔ IsIntegral (Algebra.adjoin R {ψ}) x := by
  rw [existsCharZeroIsAlgClosed_2, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]

theorem adjoinToAlgebra (ψ : K) : IndexMatrixCondition (existsCharZeroIsAlgClosed_2 O ψ) (existsCharZeroIsAlgClosed_2 F ψ) := by
  have hs := adjoinInProof_13 (O := O) ψ
  let _ : Algebra (Algebra.adjoin O {ψ}) (Algebra.adjoin F {ψ}) := (mvPolynomialIdentity_12 hs).toAlgebra
  have := towerImpl hs
  have := isLocalizationAlgebraMapSubmonoid hs
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [xMemAlgebraicIndependent] at hx
    change x ∈ existsCharZeroIsAlgClosed_2 F ψ
    rw [xMemAlgebraicIndependent]
    exact hx.tower_top
  · rw [xMemAlgebraicIndependent] at hx
    obtain ⟨⟨_, c, hc, rfl⟩, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (Algebra.algebraMapSubmonoid (Algebra.adjoin O {ψ}) (nonZeroDivisors O)) x hx
    refine ⟨c, nonZeroDivisors.ne_zero hc, ?_⟩
    rw [Submonoid.smul_def, Algebra.smul_def] at hm
    rw [xMemAlgebraicIndependent, IsScalarTower.algebraMap_apply O (Algebra.adjoin O {ψ}) K]
    exact hm

theorem mulLeftCo (hA : LocalizationAwayCarrier) (φ : K) (hφ : φ ≠ 0) :
    IndexMatrixCondition (existsCharZeroIsAlgClosed_2 O φ ⊔ existsCharZeroIsAlgClosed_2 O φ⁻¹) (existsCharZeroIsAlgClosed_2 F φ ⊔ existsCharZeroIsAlgClosed_2 F φ⁻¹) := by
  have hO := (hA O K φ hφ).1
  have hF := (hA F K φ hφ).1
  have hs := adjoinToAlgebra (O := O) φ
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨n, hn⟩ := (hO x).1 hx
    exact (hF x).2 ⟨n, hs.1 hn⟩
  · obtain ⟨n, hn⟩ := (hF x).1 hx
    obtain ⟨c, hc, hcx⟩ := hs.2 _ hn
    refine ⟨c, hc, (hO _).2 ⟨n, ?_⟩⟩
    rwa [mul_left_comm]



theorem specIdentity_6 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) : spec g ≫ spec f = spec (g.comp f) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, CommRingCat.ofHom_comp]

theorem specSubalgebra_3 {A : Type} [CommRing A] [Algebra A K] (S₁ S₂ : Subalgebra A K) :
    spec (Subalgebra.inclusion (le_sup_left (a := S₁) (b := S₂))).toRingHom ≫
      spec (algebraMap A S₁) = spec (algebraMap A ↥(S₁ ⊔ S₂)) := by
  rw [specIdentity_6]; rfl

theorem specSubalgebra_2 {A : Type} [CommRing A] [Algebra A K] (S₁ S₂ : Subalgebra A K) :
    spec (Subalgebra.inclusion (le_sup_right (a := S₁) (b := S₂))).toRingHom ≫
      spec (algebraMap A S₂) = spec (algebraMap A ↥(S₁ ⊔ S₂)) := by
  rw [specIdentity_6]; rfl

theorem specSubalgebra_4 {R₁ R₂ : Subalgebra O K} {S₁ S₂ : Subalgebra F K} (h₁ : IndexMatrixCondition R₁ S₁)
    (hW : IndexMatrixCondition (R₁ ⊔ R₂) (S₁ ⊔ S₂)) :
    spec (Subalgebra.inclusion (le_sup_left (a := S₁) (b := S₂))).toRingHom ≫ spec (mvPolynomialIdentity_12 h₁) =
      spec (mvPolynomialIdentity_12 hW) ≫
        spec (Subalgebra.inclusion (le_sup_left (a := R₁) (b := R₂))).toRingHom := by
  rw [specIdentity_6, specIdentity_6]; rfl

theorem specSubalgebra {R₁ R₂ : Subalgebra O K} {S₁ S₂ : Subalgebra F K} (h₂ : IndexMatrixCondition R₂ S₂)
    (hW : IndexMatrixCondition (R₁ ⊔ R₂) (S₁ ⊔ S₂)) :
    spec (Subalgebra.inclusion (le_sup_right (a := S₁) (b := S₂))).toRingHom ≫ spec (mvPolynomialIdentity_12 h₂) =
      spec (mvPolynomialIdentity_12 hW) ≫
        spec (Subalgebra.inclusion (le_sup_right (a := R₁) (b := R₂))).toRingHom := by
  rw [specIdentity_6, specIdentity_6]; rfl

theorem chartImpl {X : Scheme.{0}} (t : X ⟶ Spec (.of O)) {R : Subalgebra O K} {S : Subalgebra F K}
    (h : IndexMatrixCondition R S) (c : Spec (.of R) ⟶ X) (hc : c ≫ t = spec (algebraMap O R)) :
    ∃ c' : Spec (.of S) ⟶ pullback t (spec O.subtype),
      IsPullback c' (spec (mvPolynomialIdentity_12 h)) (pullback.fst _ _) c ∧
        c' ≫ pullback.snd _ _ = spec (algebraMap F S) := by
  have hp := isPullbackSpec_3 h
  refine ⟨pullback.lift (spec (mvPolynomialIdentity_12 h) ≫ c) (spec (algebraMap F S))
    (by rw [Category.assoc, hc]; exact hp.w), ?_, pullback.lift_snd _ _ _⟩
  refine IsPullback.of_right (h₁₂ := pullback.snd _ _) (h₂₂ := t) ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback t _).flip
  rw [pullback.lift_snd, hc]
  exact hp.flip

theorem rangeEqIdeal (hA : LocalizationAwayCarrier) (φ : K) (G : ArithmeticOrderCarrier O φ) (hφ : φ ≠ 0) :
    ∃ (G' : ArithmeticOrderCarrier F φ) (i : G'.X ⟶ G.X), IsPullback i G'.t G.t (spec O.subtype) := by
  have sAImpl := adjoinToAlgebra (O := O) φ
  have sBImpl := adjoinToAlgebra (O := O) φ⁻¹
  have toSubringMembership := mulLeftCo (O := O) hA φ hφ
  obtain ⟨a', ha, ha'⟩ := chartImpl G.t sAImpl G.a G.wittVectorSingleLe
  obtain ⟨b', hb, hb'⟩ := chartImpl G.t sBImpl G.b G.hSpecIdentity
  have pW := isPullbackSpec_3 toSubringMembership
  have hIsPullbackIdentity := IsPullback.of_right (h₁₂ := spec (algebraMap F (existsCharZeroIsAlgClosed_2 F φ)))
    (h₂₂ := spec (algebraMap O (existsCharZeroIsAlgClosed_2 O φ)))
    (by rw [specSubalgebra_3, specSubalgebra_3]; exact pW.flip) (specSubalgebra_4 sAImpl toSubringMembership) (isPullbackSpec_3 sAImpl).flip
  have expIdentity := hIsPullbackIdentity.paste_vert G.meet
  have hw : spec (Subalgebra.inclusion
        (le_sup_right (a := existsCharZeroIsAlgClosed_2 F φ) (b := existsCharZeroIsAlgClosed_2 F φ⁻¹))).toRingHom ≫ b' =
      spec (Subalgebra.inclusion
        (le_sup_left (a := existsCharZeroIsAlgClosed_2 F φ) (b := existsCharZeroIsAlgClosed_2 F φ⁻¹))).toRingHom ≫ a' := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hb.w, ha.w, ← Category.assoc, ← Category.assoc,
        specSubalgebra_4 sAImpl toSubringMembership, specSubalgebra sBImpl toSubringMembership, Category.assoc, Category.assoc, G.meet.w]
    · rw [Category.assoc, Category.assoc, hb', ha', specSubalgebra_3, specSubalgebra_2]
  have top := IsPullback.of_right (h₁₂ := spec (mvPolynomialIdentity_12 sBImpl)) (h₂₂ := pullback.fst G.t (spec O.subtype))
    (by rw [specSubalgebra sBImpl toSubringMembership, ha.w]; exact expIdentity.flip) hw hb.flip
  refine ⟨⟨pullback G.t (spec O.subtype), pullback.snd _ _, a', b',
    MorphismProperty.of_isPullback ha.flip G.isOpenImmersion,
    MorphismProperty.of_isPullback hb.flip G.isOpenImmersion_2,
    ?_, ha', hb', top.flip⟩, pullback.fst _ _, IsPullback.of_hasPullback _ _⟩
  refine Set.eq_univ_of_forall fun x => ?_
  have hx : pullback.fst G.t (spec O.subtype) x ∈ Set.range G.a ∪ Set.range G.b := by
    rw [G.cover]; trivial
  rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
  · obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback ha x y hy.symm
    exact Or.inl ⟨p, hp⟩
  · obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback hb x y hy.symm
    exact Or.inr ⟨p, hp⟩

end ValuationSubringIsPullbackCondition

theorem specInProof_13 : BirationalCMFieldPropertiesCondition_4 := by
  intro hA F K _ _ _ O φ G hφ
  exact ValuationSubringIsPullbackCondition.rangeEqIdeal hA φ G hφ

end Arithmetic.SmoothCurve
