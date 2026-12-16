module
public import P.AbcRelativeForms.MinimalPolynomialModels.ExistsSubring

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open Arithmetic.WittVectorMethod.Core MvPolynomial SpecIntCastMemTheory

theorem toOverAdditive : FilterConditionCondition_5 := by
  intro hS X b₀ b n s d F _ _ x₀ σ t 𝔽 S f R 𝓜 hF hn hP hH hδ hx hζ
  have mon : ∀ y : integralClosureIntermediateField s, (minpoly (mvPolynomialFractionRing_2 s) y).Monic := fun y => minpoly.monic (integralClosure.isIntegral y)
  obtain ⟨L, fin, overSpec, card, root, emb⟩ := hS F ((minpoly (mvPolynomialFractionRing_2 s) 𝔽.Θ).map (aeval t).toRingHom)
    ((mon _).map _).ne_zero
  have existsNumberFieldFinrank : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := fin }
  obtain ⟨χ₀, hχ₀⟩ : ∃ χ₀ : mvPolynomialFractionRing_2 s →+* ℂ, χ₀ = 𝔽.χ.comp derivationInProof_4 := ⟨_, rfl⟩
  have eQImpl : (algebraMap ℚ ℂ).comp (aeval t).toRingHom = χ₀ :=
    MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast, map_intCast, map_intCast]) fun i => by
      rw [hχ₀, RingHom.comp_apply, RingHom.comp_apply, 𝔽.hχ]
      simp
  have eL : (algebraMap L ℂ).comp (aeval fun i => (t i : L)).toRingHom = χ₀ :=
    MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast, map_intCast, map_intCast]) fun i => by
      rw [hχ₀, RingHom.comp_apply, RingHom.comp_apply, 𝔽.hχ]
      simp
  have inj := (algebraMap L ℂ).injective
  have laurentPolynomial : ∀ (q : Polynomial (mvPolynomialFractionRing_2 s)) (y : L),
      algebraMap L ℂ (q.eval₂ (aeval fun i => (t i : L)).toRingHom y) = q.eval₂ χ₀ (algebraMap L ℂ y) := fun q y => by
    rw [Polynomial.hom_eval₂, eL]
  have hPolynomialEqEval_2 : ∀ q : Polynomial (mvPolynomialFractionRing_2 s), 𝔽.χ (Polynomial.aeval 𝔽.Θ q) = q.eval₂ χ₀ (𝔽.χ 𝔽.Θ) := fun q => by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hχ₀]
  have algebraMapEqZero_3 : ∀ z : ℂ, (minpoly (mvPolynomialFractionRing_2 s) 𝔽.Θ).eval₂ χ₀ z = 0 → ∃ y : L, algebraMap L ℂ y = z := fun z hz =>
    ⟨⟨z, root z (by rwa [Polynomial.aeval_def, Polynomial.eval₂_map, eQImpl])⟩, rfl⟩
  have finsuppStrictBound : (minpoly (mvPolynomialFractionRing_2 s) 𝔽.Θ).eval₂ χ₀ (𝔽.χ 𝔽.Θ) = 0 := by rw [← hPolynomialEqEval_2, minpoly.aeval, map_zero]
  obtain ⟨ϑ, hValuePos_4⟩ := algebraMapEqZero_3 _ finsuppStrictBound
  have matrixLog_2 : aeval t R.dl ≠ 0 := ne_zero_of_dvd_ne_zero hδ (map_dvd _ R.ne.2)
  have ne : ∀ {P : mvPolynomialFractionRing_2 s}, aeval t P ≠ 0 → χ₀ P ≠ 0 := fun h => eQImpl ▸ (map_ne_zero (algebraMap ℚ ℂ)).2 h
  have hAlgebraMapEqDFunLike : algebraMap L ℂ (aeval (fun i => (t i : L)) R.dl) = χ₀ R.dl := DFunLike.congr_fun eL _
  have matrixIdentityToLieHom : aeval (fun i => (t i : L)) R.dl ≠ 0 := fun h => ne matrixLog_2 (by rw [← hAlgebraMapEqDFunLike, h, map_zero])
  have sep := R.sep 𝔽.χ (by have := ne hδ; rwa [hχ₀] at this)
  rw [← hχ₀] at sep
  have hMinpolyIdentity_7 : (minpoly (mvPolynomialFractionRing_2 s) 𝔽.Θ).eval₂ (aeval fun i => (t i : L)).toRingHom ϑ = 0 :=
    inj (by rw [laurentPolynomial, hValuePos_4, finsuppStrictBound, map_zero])
  have val : ∀ φ, aeval (fun i => (t i : L)) R.dl * 𝓜.val Empty.elim t ϑ φ =
      (R.el φ).eval₂ (aeval fun i => (t i : L)).toRingHom ϑ := fun φ => by
    rw [ModelInProof.val, hP.el, hP.dl, emptyEqEval, emptyEqAeval, mul_div_cancel₀ _ matrixIdentityToLieHom]
  have hMulIdentity_474 : ∀ φ (y : integralClosureIntermediateField s) (g : ℤ), (g : algebraicClosureIntegralClosure s) * f φ = y →
      g * algebraMap L ℂ (𝓜.val Empty.elim t ϑ φ) = 𝔽.χ y := fun φ y g h => by
    have h1 : (g : integralClosureIntermediateField s) * Polynomial.aeval 𝔽.Θ (R.el φ) = derivationInProof_4 R.dl * y := Subtype.ext (by
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, SubringClass.coe_intCast, ← R.rel, ← h, mul_left_comm])
    have h2 := congrArg 𝔽.χ h1
    have h3 : 𝔽.χ (derivationInProof_4 R.dl) = χ₀ R.dl := by rw [hχ₀, RingHom.comp_apply]
    rw [map_mul, map_mul, map_intCast, hPolynomialEqEval_2, ← hValuePos_4, ← laurentPolynomial, ← val, map_mul, hAlgebraMapEqDFunLike, h3, mul_left_comm] at h2
    exact mul_left_cancel₀ (ne matrixLog_2) h2
  have split : ∀ q : Polynomial (mvPolynomialFractionRing_2 s), (∀ z, (q.map χ₀).IsRoot z → ∃ y : L, algebraMap L ℂ y = z) →
      ((q.map (rename .inr).toRingHom).map (polynomialAlgebraicNumbers Empty.elim fun i => (t i : L))).Splits := fun q h => by
    rw [Polynomial.map_map, emptyEqAeval_2]
    refine Polynomial.Splits.of_splits_map (algebraMap L ℂ) (IsAlgClosed.splits _) fun z hz => h z ?_
    rw [Polynomial.map_map, eL] at hz
    exact Polynomial.isRoot_of_mem_roots hz
  obtain ⟨Γ, hΓ, -, hvImpl⟩ := existsSubring_7 R matrixIdentityToLieHom.isUnit hMinpolyIdentity_7 val
  let e : (F →ₐ[ℚ] ℂ) ≃ (F →ₐ[ℚ] L) :=
    { toFun := fun τ => τ.codRestrict L.toSubalgebra (emb τ)
      invFun := fun τ => L.val.comp τ
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨L, inferInstance, existsNumberFieldFinrank, overSpec, σ.trans e, ϑ, Γ, ⟨hH, ?_, fun φ => ?_, ?_, ⟨?_, fun φ => ?_⟩, ?_⟩, hΓ, hvImpl,
    fun i => inj ?_, IsPrimitiveRoot.of_map_of_injective (f := algebraMap L ℂ) ?_ inj⟩
  · rwa [hP.dl, emptyEqAeval]
  · rw [hP.mp, Polynomial.map_map, emptyEqAeval_2, ← Polynomial.separable_map (algebraMap ℚ ℂ), Polynomial.map_map, eQImpl]
    exact (sep φ).1
  · refine card.trans ((Nat.factorial_le ?_).trans hn)
    exact Nat.add_le_add (Polynomial.natDegree_map_le.trans 𝔽.hΘ.2) hF.le
  · rw [hP.W]
    exact split _ fun z hz => algebraMapEqZero_3 z (by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hz)
  · rw [hP.mp]
    refine split _ fun z hz => ?_
    obtain ⟨u, hu, rfl⟩ := (sep φ).2 z hz
    obtain ⟨y, rfl⟩ := algebraMapEqZero_3 u (by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hu)
    exact ⟨_, laurentPolynomial _ y⟩
  · rwa [hP.W, emptyEqEval]
  · have g0Impl : (𝔽.g₀ : algebraicClosureIntegralClosure s) ≠ 0 := Int.cast_ne_zero.2 𝔽.hg.1
    have h1 := hMulIdentity_474 (inrInl_18 i) (𝔽.y i) 𝔽.g₀ (by
      rw [hx, MinpolyNatDegreeDerivationMinpoly.conj]
      push_cast
      exact mul_div_cancel₀ _ g0Impl)
    rw [(𝔽.hy i).2.2] at h1
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 𝔽.hg.1) h1
  · have h1 := hMulIdentity_474 inrInl_30 𝔽.ζ 1 (by rw [hζ, Int.cast_one, one_mul]; rfl)
    rw [Int.cast_one, one_mul] at h1
    exact h1 ▸ 𝔽.hζ.2.2

end Arithmetic.WittVectorMethod.NumberFieldSide
