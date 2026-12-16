import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace matrixCondition_19

open IntermediateField
open scoped LaurentSeries

variable {k K K' : Type} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K']

theorem adjoinIff_3 (e : K ≃ₐ[k] K') (φ : K) :
    IntermediateField.map (e : K →ₐ[k] K') k⟮φ⟯ = k⟮e φ⟯ := by
  rw [IntermediateField.adjoin_map, Set.image_singleton]
  rfl

theorem finiteDimensionalInProof_21 (e : K ≃ₐ[k] K') (φ : K) [FiniteDimensional k⟮φ⟯ K] :
    FiniteDimensional k⟮e φ⟯ K' := by
  let i : k⟮φ⟯ ≃+* k⟮e φ⟯ := ((IntermediateField.equivMap k⟮φ⟯ (e : K →ₐ[k] K')).trans
    (IntermediateField.equivOfEq (adjoinIff_3 e φ))).toRingEquiv
  exact Module.Finite.of_equiv_equiv i e.toRingEquiv (by ext x; rfl)

theorem finrankIdentity_59 (e : K ≃ₐ[k] K') (φ : K) :
    Module.finrank k⟮e φ⟯ K' = Module.finrank k⟮φ⟯ K := by
  let i : k⟮φ⟯ ≃+* k⟮e φ⟯ := ((IntermediateField.equivMap k⟮φ⟯ (e : K →ₐ[k] K')).trans
    (IntermediateField.equivOfEq (adjoinIff_3 e φ))).toRingEquiv
  exact (Algebra.finrank_eq_of_equiv_equiv i e.toRingEquiv (by ext x; rfl)).symm

theorem finiteDimensionalIff_3 (e : K ≃ₐ[k] K') (φ : K) :
    FiniteDimensional k⟮e φ⟯ K' ↔ FiniteDimensional k⟮φ⟯ K := by
  constructor
  · intro h
    have := finiteDimensionalInProof_21 e.symm (e φ)
    rw [AlgEquiv.symm_apply_apply] at this
    exact this
  · intro h
    exact finiteDimensionalInProof_21 e φ

theorem transcendentalIffAlgebraMap (e : K ≃ₐ[k] K') (φ : K) :
    Transcendental k (e φ) ↔ Transcendental k φ :=
  (isAlgebraic_algHom_iff e.toAlgHom e.injective).not

theorem linearMapIffMvPolynomial (e : K ≃ₐ[k] K') (φ : K) :
    e φ ∈ (algebraMap k K').range ↔ φ ∈ (algebraMap k K).range := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, e.injective (by rw [e.commutes, ha])⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, (e.commutes a).symm⟩

theorem isIntegralAdjoin_11 (e : K ≃ₐ[k] K') (x f : K) (h : IsIntegral (Algebra.adjoin k {x}) f) :
    IsIntegral (Algebra.adjoin k {e x}) (e f) := by
  have hmem : ∀ y : Algebra.adjoin k {x}, e y ∈ Algebra.adjoin k {e x} := by
    intro y
    rw [show Algebra.adjoin k {e x} = (Algebra.adjoin k {x}).map e.toAlgHom by
      rw [← Algebra.adjoin_image, Set.image_singleton]; rfl]
    exact ⟨y, y.2, rfl⟩
  let φ' := (e.toAlgHom.comp (Algebra.adjoin k {x}).val).codRestrict _ hmem
  exact IsIntegral.map_of_comp_eq (φ' : Algebra.adjoin k {x} →+* Algebra.adjoin k {e x})
    (e : K →+* K') (by ext y; rfl) h

theorem isIntegralIdentity_4 (e : K ≃ₐ[k] K') (φ : K) (m : ℕ) :
    (e : K → K') '' {f | IsIntegral (Algebra.adjoin k {φ}) f ∧
      IsIntegral (Algebra.adjoin k {φ⁻¹}) (f / φ ^ m)} =
    {f | IsIntegral (Algebra.adjoin k {e φ}) f ∧
      IsIntegral (Algebra.adjoin k {(e φ)⁻¹}) (f / e φ ^ m)} := by
  ext f'
  constructor
  · rintro ⟨f, ⟨h1, h2⟩, rfl⟩
    refine ⟨isIntegralAdjoin_11 e φ f h1, ?_⟩
    have := isIntegralAdjoin_11 e φ⁻¹ (f / φ ^ m) h2
    rw [map_inv₀, map_div₀, map_pow] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨e.symm f', ⟨?_, ?_⟩, by simp⟩
    · have := isIntegralAdjoin_11 e.symm (e φ) f' h1
      rw [AlgEquiv.symm_apply_apply] at this
      exact this
    · have := isIntegralAdjoin_11 e.symm (e φ)⁻¹ (f' / e φ ^ m) h2
      rw [map_inv₀, map_div₀, map_pow, AlgEquiv.symm_apply_apply] at this
      exact this

theorem submoduleIdentity_234 (e : K ≃ₐ[k] K') (φ : K) (m : ℕ) :
    submoduleInProof_58 k (e φ) m = (submoduleInProof_58 k φ m).map e.toLinearEquiv.toLinearMap := by
  unfold submoduleInProof_58
  rw [Submodule.map_span]
  congr 1
  exact (isIntegralIdentity_4 e φ m).symm

theorem finrankIdentity_149 (e : K ≃ₐ[k] K') (φ : K) (m : ℕ) :
    Module.finrank k (submoduleInProof_58 k (e φ) m) = Module.finrank k (submoduleInProof_58 k φ m) := by
  rw [submoduleIdentity_234 e φ m, LinearEquiv.finrank_map_eq]

theorem filterUpwardsFinrankIdentity (e : K ≃ₐ[k] K') (g : ℕ) (h : AlgebraMapRangeCondition k K' g) : AlgebraMapRangeCondition k K g := by
  obtain ⟨⟨φ', hφ'⟩, h2⟩ := h
  refine ⟨⟨e.symm φ', fun hm => hφ' ?_⟩, fun φ hφ => ?_⟩
  · simpa using (linearMapIffMvPolynomial e (e.symm φ')).2 hm
  · obtain ⟨ht, hf, logHeightLeFinrank⟩ := h2 (e φ) (fun hm => hφ ((linearMapIffMvPolynomial e φ).1 hm))
    refine ⟨(transcendentalIffAlgebraMap e φ).1 ht, (finiteDimensionalIff_3 e φ).1 hf, ?_⟩
    filter_upwards [logHeightLeFinrank] with m hm
    rwa [finrankIdentity_149, finrankIdentity_59] at hm

def comapInProof_6 (e : K ≃ₐ[k] K') (V' : ValuationSubring K') : V'.comap (e : K →+* K') →+* V' where
  toFun x := ⟨e x, x.2⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem comapMembership_5 (e : K ≃ₐ[k] K') (V' : ValuationSubring K') (y : V') :
    e.symm y.1 ∈ V'.comap (e : K →+* K') := by
  rw [ValuationSubring.mem_comap]
  simp

theorem comapEqY (e : K ≃ₐ[k] K') (V' : ValuationSubring K') (y : V') :
    comapInProof_6 e V' ⟨e.symm y.1, comapMembership_5 e V' y⟩ = y := by
  ext
  simp [comapInProof_6]

theorem surjectiveComap_2 (e : K ≃ₐ[k] K') (V' : ValuationSubring K') :
    Function.Surjective (comapInProof_6 e V') := by
  intro y
  exact ⟨_, comapEqY e V' y⟩

theorem comapEqAlgebraMap (e : K ≃ₐ[k] K') (V' : ValuationSubring K') :
    comapInProof_6 e V' '' {f | f.1 ∈ (algebraMap k K).range} = {f | f.1 ∈ (algebraMap k K').range} := by
  ext f'
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (linearMapIffMvPolynomial e f.1).2 hf
  · rintro ⟨a, ha⟩
    refine ⟨⟨algebraMap k K a, ?_⟩, ⟨a, rfl⟩, ?_⟩
    · rw [ValuationSubring.mem_comap]
      simp [ha]
    · ext
      simp [comapInProof_6, ha]

theorem injDiv (e : K ≃ₐ[k] K') (g : ℕ) (w : AbsoluteValue k ℝ) (h : ValuationSubringAlgebraMapCondition_6 K' g w) :
    ValuationSubringAlgebraMapCondition_6 K g w := by
  obtain ⟨V', κ, L, _, _, _, ρ', φ', hw, hs, hc, hg, hφ, hd⟩ := h
  refine ⟨V'.comap (e : K →+* K'), κ, L, inferInstance, inferInstance, inferInstance,
    ρ'.comp (comapInProof_6 e V'), ⟨e.symm φ'.1, comapMembership_5 e V' φ'⟩, fun a => ?_,
    hs.comp (surjectiveComap_2 e V'), ?_, hg, ?_, ?_⟩
  · rw [ValuationSubring.mem_comap, ← hw a]
    simp
  · rw [RingHom.coe_comp, Set.image_comp, comapEqAlgebraMap, hc]
  · rwa [RingHom.comp_apply, comapEqY]
  · rw [RingHom.comp_apply, comapEqY, hd, ← finrankIdentity_59 e, AlgEquiv.apply_symm_apply]

theorem fMembership_48 (e : K ≃ₐ[k] K') (j : K' →ₐ[k] k⸨X⸩) :
    (e : K → K') '' {f | ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) →
      (∃ y ∈ P, ((j.comp (e : K →ₐ[k] K')) y).order < 0) → f ∈ P} =
    {f | ∀ P : ValuationSubring K', (∀ a, algebraMap k K' a ∈ P) →
      (∃ y ∈ P, (j y).order < 0) → f ∈ P} := by
  ext f'
  constructor
  · rintro ⟨f, hf, rfl⟩ P' hP' ⟨y', hyP, hy'⟩
    have := hf (P'.comap (e : K →+* K'))
      (fun a => by rw [ValuationSubring.mem_comap]; simpa using hP' a)
      ⟨e.symm y', by rw [ValuationSubring.mem_comap]; simpa using hyP, by simpa using hy'⟩
    rwa [ValuationSubring.mem_comap] at this
  · intro hf'
    refine ⟨e.symm f', ?_, by simp⟩
    rintro P hP ⟨y, hyP, hy⟩
    have := hf' (P.comap (e.symm : K' →+* K))
      (fun a => by rw [ValuationSubring.mem_comap]; simpa using hP a)
      ⟨e y, by rw [ValuationSubring.mem_comap]; simpa using hyP, by simpa using hy⟩
    rw [ValuationSubring.mem_comap] at this
    simpa using this

end matrixCondition_19

theorem matrixCondition_19 : MatrixCondition_5 := by
  intro k K K' _ _ _ _ _ e g
  refine ⟨matrixCondition_19.filterUpwardsFinrankIdentity e g, fun w => matrixCondition_19.injDiv e g w, fun j => ?_⟩
  unfold regularOff
  congr 1
  rw [← matrixCondition_19.fMembership_48 e j, ← Set.image_comp]
  rfl

end Arithmetic.SmoothCurve
