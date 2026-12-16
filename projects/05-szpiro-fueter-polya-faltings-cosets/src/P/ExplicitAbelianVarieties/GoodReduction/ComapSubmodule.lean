import P.ExplicitAbelianVarieties.GoodReduction.IntegralAt
import P.ExplicitAbelianVarieties.GoodReduction.NumberFieldCondition

section

open ExplicitBounds.DimCondition ExplicitBounds.TorusAlgebraization
namespace ExplicitAbelianVarieties

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

theorem IsomorphicImpl.grpInProof {K : intermediateFieldInProof_5} {A B : OverSpecGrpData K} (h : IsomorphicImpl A B) :
    Nonempty (Grp.mk A.X ≅ Grp.mk B.X) := by
  obtain ⟨f, φ, h⟩ := h
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left :=
    inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    fEqG_6 (S := Set.univ) (Set.image_univ ▸ rangeGt_2
      (algebraMap K AlgebraicClosureCarrier) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans
        ((congrArg AdditiveOverSpecCarrier.overSpec_3 (φ.map_add (.ofMul (P ≫ fst _ _))
        (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm)
    mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one,
    _root_.mul_one]

theorem properSmooth : NumberFieldIsomorphicCondition := fun _ _ _ _ _ h ⟨G, proper, smooth, ⟨ψ⟩⟩ =>
  ⟨G, proper, smooth, h.grpInProof.map (· ≪≫ ψ)⟩

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.TorusAlgebraization
namespace ExplicitAbelianVarieties

open NumberField MvPolynomial TensorProduct

theorem SubringGeneratesReducedActionData.comapSubmodule {K : intermediateFieldInProof_5} {A : OverSpecGrpData K} {ι F Ω : Type} [Field F] [Field Ω]
    {c : MatrixLinearIndependentCondition A.X ι} {O : Subring K}
    {π : O} {i : K →+* F} (ψ : F →+* Ω) {T : Subring Ω} (law : SubringGeneratesReducedActionData c O π (ψ.comp i) T) :
    SubringGeneratesReducedActionData c O π i (T.comap ψ) := by
  let c' : OverSpecOpensFromSpecData A.X ι := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  have gen : ∀ {x : ι → F}, GeneratesInProof (T.comap ψ) x 1 ↔ GeneratesInProof T (fun k => ψ (x k)) 1 := by
    simp [GeneratesInProof]
  have co : ∀ {P : AdditiveOverSpecCarrier A i} {x}, c.AevalIdentityCondition P.specInProof_2 x →
      c.AevalIdentityCondition (AdditiveOverSpecCarrier.toFunAdditive A ψ rfl P).specInProof_2 fun k => ψ (x k) :=
        fun h => OverSpecOpensFromSpecData.PrimeValCondition.map c' ψ h
  refine ⟨fun P Q x y hx hy mvPolynomialInProof_10 gy => ?_, fun Φ Ψ n m hΦ hΨ rel P x hx mvPolynomialInProof_10 => ?_⟩
  · obtain ⟨z', hz', -, all, j, ne, inv⟩ := law.sub _ _ _ _ (co hx) (co hy) (gen.1 mvPolynomialInProof_10) (gen.1 gy)
    obtain ⟨z, hz⟩ := c'.factorialBound_3 (P - Q).specInProof_2
    obtain ⟨a, rfl⟩ :=
      (OverSpecOpensFromSpecData.PrimeValCondition.iffChartSmulApply c' (co hz)).1
      (map_sub (AdditiveOverSpecCarrier.toFunAdditive A ψ rfl) P Q ▸ hz')
    have z₀ : z j ≠ 0 := fun h => ne (by simp [h])
    refine ⟨(Units.mk0 _ z₀)⁻¹ • z, (OverSpecOpensFromSpecData.PrimeValCondition.iffChartSmulApply c' hz).2 ⟨_, rfl⟩,
      one_ne_zero, fun k => ?_, j,
      by simp [Units.smul_def, z₀]⟩
    refine Subring.mem_comap.2 (Set.mem_of_eq_of_mem ?_ (mul_mem (all k) inv))
    simp [Units.smul_def, field]
  · have := law.reduced Φ Ψ n m hΦ hΨ rel _ _ (co hx) (gen.1 mvPolynomialInProof_10)
    rwa [Subring.mem_comap, map_div₀, eval₂_comp_left]

theorem lawAlgebraMap : NumberFieldAlgebraicNumbersCondition_9 := by
  intro K _ A w E e ι c π law F _ _ _ _ R _ hR
  let := (e.comp (algebraMap K AlgebraicClosureCarrier)).toAlgebra
  have : Algebra.IsAlgebraic ℚ AlgebraicClosureCarrier := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K AlgebraicClosureCarrier := .tower_top (K := ℚ) K
  obtain ⟨ψ⟩ := existsIsTranscendenceBasisMap K F
  have hw : w = PlaceImpl.heightOneSpectrum_5 (E.e.comp (algebraMap K AlgebraicClosureCarrier)) := by
    ext z
    exact E.above z
  obtain ⟨T, _, rfl, hT⟩ :=
    isLocalRingEqComap ψ ⟨e, fun _ => rfl⟩ (S := abc_and_logarithmicRadicalBound E.e) hR (Subring.ext fun z =>
    (PlaceImpl.valuationIffNorm (E.e.comp (algebraMap K AlgebraicClosureCarrier))).symm.trans (hw ▸ .rfl))
  exact .comapSubmodule _ (ψ.comp_algebraMap.symm ▸ law T hT)

end ExplicitAbelianVarieties

end
