import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



section

open CategoryTheory AlgebraicGeometry KaehlerDifferential NodalFamily

section
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] (p : Spec (.of L) ⟶ X)

theorem fMemLocalRing {f : X.functionField} {a : L} (h : Value p f a) :
    f ∈ localRing (comapAlgebraMap p) := by
  obtain ⟨a', h1, -⟩ := h
  exact ⟨a', h1⟩

theorem mapMul_2 {f g : X.functionField} {a b : L} (hf : Value p f a)
    (hg : Value p g b) :
    Value p (f * g) (a * b) := by
  obtain ⟨a', rfl, rfl⟩ := hf
  obtain ⟨b', rfl, rfl⟩ := hg
  exact ⟨a' * b', map_mul _ _ _, map_mul _ _ _⟩

theorem mapPow {f : X.functionField} {a : L} (hf : Value p f a) (m : ℕ) :
    Value p (f ^ m) (a ^ m) := by
  obtain ⟨a', rfl, rfl⟩ := hf
  exact ⟨a' ^ m, map_pow _ _ _, map_pow _ _ _⟩

theorem aEqB_62 (nonUnitalNonAssocRingLeftDistrib : DerivationValuationCondition) {f : X.functionField} {a b : L}
    (ha : Value p f a) (hb : Value p f b) : a = b := by
  obtain ⟨⟨ψ, hψ, -⟩, -⟩ := nonUnitalNonAssocRingLeftDistrib X L p
  obtain ⟨h, rfl⟩ := (hψ f a).1 ha
  obtain ⟨h', rfl⟩ := (hψ f b).1 hb
  rfl

theorem mapMulMapOne (nonUnitalNonAssocRingLeftDistrib : DerivationValuationCondition) {f : X.functionField} {a : L} (ha : Value p f a)
    (ha0 : a ≠ 0) :
    Value p f⁻¹ a⁻¹ := by
  obtain ⟨⟨ψ, hψ, hIsUnitEqMatrix⟩, -⟩ := nonUnitalNonAssocRingLeftDistrib X L p
  obtain ⟨h, rfl⟩ := (hψ f _).1 ha
  have hu := (hIsUnitEqMatrix ⟨f, h⟩).1 ha0
  refine (hψ _ _).2 ⟨hu.2.2, ?_⟩
  have : ψ ⟨f⁻¹, hu.2.2⟩ * ψ ⟨f, h⟩ = 1 := by
    rw [← map_mul, ← map_one ψ]
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ hu.1)
  exact eq_inv_of_mul_eq_one_left this

end

theorem powIdentity_1086 {k K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) (a : K)
    (ω : Ω[K⁄k]) :
    power k m (a • ω) = a ^ m • power k m ω := by
  unfold power
  rw [MultilinearMap.map_smul_univ (PiTensorProduct.tprod K) (fun _ => a) (fun _ => ω)]
  simp

theorem powIff_69 (nonUnitalNonAssocRingLeftDistrib : DerivationValuationCondition) (MvPolynomialTotalDegreeCondition_18 : SubringMatrixCondition_2) (SL : NumberFieldOrderReductionCondition)
    {Φ : NodalFamily} {E : Type} [Field E] (φ : Φ.ModelValuationSubringFieldAdjoinData E) (m : ℕ) (η : Φ.K) (η' : φ.C.field)
    (y : φ.C.X)
    (κ : φ.C.field) (hValueNonneg_22 : κ ≠ 0) (hκ : Value φ.q (Φ.c (φ.i y) / Φ.c (comapAlgebraMap φ.q)) κ)
    (hη : Value φ.q (η / Φ.c (comapAlgebraMap φ.q) ^ m) η')
    (hreg : η / Φ.c (φ.i y) ^ m ∈ localRing (φ.i y)) :
    η' * (κ⁻¹) ^ m ∈ localRing y ∧ ∀ (L : Type) [Field L] (p : Spec (.of L) ⟶ φ.C.X) a,
      comapAlgebraMap p = y → (Value (p ≫ φ.i) (η / Φ.c (φ.i y) ^ m) a ↔ Value p (η' * (κ⁻¹) ^ m) a) := by
  obtain ⟨-, hR⟩ := MvPolynomialTotalDegreeCondition_18 φ.C.X Φ.X φ.i
  obtain ⟨f', hFunctionField_4, hFunctionField, -, hiff⟩ := hR y _ hreg
  have h1 := (SL Φ (φ.i y)).1
  have h2 := (SL Φ (comapAlgebraMap φ.q)).1
  have hg : Value φ.q (η / Φ.c (φ.i y) ^ m) (η' * (κ⁻¹) ^ m) := by
    have := mapMul_2 _ hη
      (mapPow _ (mapMulMapOne _ nonUnitalNonAssocRingLeftDistrib hκ hValueNonneg_22) m)
    convert this using 1
    rw [inv_div, div_pow]
    field_simp
  obtain rfl := aEqB_62 _ nonUnitalNonAssocRingLeftDistrib hFunctionField_4 hg
  exact ⟨hFunctionField, hiff⟩

end


theorem submoduleSubmodulePairIdentity : SpecConditionCondition_7 := by
  intro G _ nonUnitalNonAssocRingLeftDistrib MvPolynomialTotalDegreeCondition_18 ElimSubmonoidCondition submoduleSubmodule_2 SL hcoordEachInl SubSubalgebraCondition Φ E _ _ φ x
  obtain ⟨τ, hτ, -⟩ := (G.arithmeticSmoothCurve_2 E φ.C 0).1 x
  obtain ⟨-, hWittVectorIdentity_8, overInProof_24⟩ := submoduleSubmodule_2 E φ.C x τ hτ
  obtain ⟨ϑ, hValuePos_4⟩ := hcoordEachInl Φ E φ
  obtain ⟨hPairIdentity_3, hPairIdentity_2, hPairIdentity_5, hreg, pairIdentity, rEqZero, e0, he0, hPairIdentity_4⟩ := SubSubalgebraCondition Φ E φ ϑ hValuePos_4 x.valuationLtOne_4
  obtain ⟨e2, hDetFinThree_8, hKaehlerDifferentialIdentity⟩ := hreg τ hWittVectorIdentity_8
  obtain ⟨e1, hAddEqEq, hPairIdentity_6⟩ := overInProof_24 pairIdentity rEqZero
  have he : e0 = e1 * e2 := by
    have h := hPairIdentity_4.symm.trans hPairIdentity_6
    rw [hKaehlerDifferentialIdentity, smul_smul] at h
    have h' := smul_left_injective φ.C.field hValuePos_4.1 h
    exact mul_right_cancel₀ hPairIdentity_2 (by rw [h']; ring)
  have he1 : e1 ≠ 0 := fun h => he0.1 (by rw [he, h, zero_mul])
  have he2Impl : e2 ≠ 0 := fun h => he0.1 (by rw [he, h, mul_zero])
  have hLocalRingEqBy_2 : e2⁻¹ ∈ localRing x.valuationLtOne_4 := by
    have : e2⁻¹ = e1 * e0⁻¹ := by rw [he, mul_inv, ← mul_assoc, mul_inv_cancel₀ he1, one_mul]
    rw [this]
    exact mul_mem hAddEqEq he0.2.2
  obtain ⟨⟨ψ, hSubmoduleIdentity_16, hSubmoduleIdentity_17⟩, -⟩ := nonUnitalNonAssocRingLeftDistrib φ.C.X E x.1
  obtain ⟨l, hl⟩ : ∃ l, ψ ⟨e2⁻¹, hLocalRingEqBy_2⟩ = l := ⟨_, rfl⟩
  have hDepEqAlgebraMap : Value x.1 e2⁻¹ l := (hSubmoduleIdentity_16 _ _).2 ⟨hLocalRingEqBy_2, hl⟩
  have hAlgebraMapNeZero : l ≠ 0 :=
    hl ▸ (hSubmoduleIdentity_17 ⟨e2⁻¹, hLocalRingEqBy_2⟩).2 ⟨inv_ne_zero he2Impl, hLocalRingEqBy_2, by rw [inv_inv]; exact hDetFinThree_8⟩
  have hw0 : e2 * hPairIdentity_3 ≠ 0 := mul_ne_zero he2Impl hPairIdentity_2
  refine ⟨τ, (e2 * hPairIdentity_3)⁻¹, l, hτ, hAlgebraMapNeZero, ?_, ?_⟩
  · rw [hKaehlerDifferentialIdentity, smul_smul, inv_mul_cancel₀ hw0, one_smul]
    exact hValuePos_4
  intro T m η η' α hT existsCongr hα hα0
  have tendstoAtTop_26 : comapAlgebraMap (CategoryTheory.CategoryStruct.comp x.1 φ.i) = φ.i x.valuationLtOne_4 := rfl
  rw [tendstoAtTop_26] at hα
  refine ⟨?_, ?_, mul_ne_zero hα0 (pow_ne_zero _ hAlgebraMapNeZero)⟩
  · simp only [submoduleField_3, Submodule.mem_iInf]
    intro y hy
    obtain ⟨aevalDef, hFunctionField_2, hFunctionField_3, -, xEqZero, hfy, eyImpl, hValueNonneg_46, hEvalEqBy_4⟩ := SubSubalgebraCondition Φ E φ ϑ hValuePos_4 y
    have hR := (powIff_69 nonUnitalNonAssocRingLeftDistrib MvPolynomialTotalDegreeCondition_18 SL φ m η η' y aevalDef hFunctionField_2 hFunctionField_3 existsCongr
      (hT y hy)).1
    have hKaehlerDifferentialIdentity_7 : ϑ = (eyImpl * aevalDef)⁻¹ • KaehlerDifferential.D E φ.C.field xEqZero := by
      rw [hEvalEqBy_4, smul_smul, inv_mul_cancel₀ (mul_ne_zero hValueNonneg_46.1 hFunctionField_2), one_smul]
    have hs : (η' * (e2 * hPairIdentity_3)⁻¹ ^ m) • power E m (KaehlerDifferential.D E φ.C.field τ)
        = (η' * aevalDef⁻¹ ^ m * eyImpl⁻¹ ^ m) • power E m (KaehlerDifferential.D E φ.C.field xEqZero) := by
      rw [mul_smul, ← powIdentity_1086, hKaehlerDifferentialIdentity, smul_smul, inv_mul_cancel₀ hw0,
        one_smul, hKaehlerDifferentialIdentity_7, powIdentity_1086, smul_smul]
      congr 1
      ring
    rw [hs]
    exact Submodule.subset_span
      ⟨_, mul_mem hR (pow_mem hValueNonneg_46.2.2 m), fun _ => xEqZero, fun _ => hfy, rfl⟩
  · have hR := powIff_69 nonUnitalNonAssocRingLeftDistrib MvPolynomialTotalDegreeCondition_18 SL φ m η η' x.valuationLtOne_4 hPairIdentity_3 hPairIdentity_2 hPairIdentity_5 existsCongr
      (by have h := fMemLocalRing _ hα; rwa [tendstoAtTop_26] at h)
    have hvImpl := (hR.2 E x.1 α rfl).1 hα
    have hv2Impl := mapMul_2 _ hvImpl (mapPow _ hDepEqAlgebraMap m)
    refine ((ElimSubmonoidCondition E φ.C).2.2 x _ _).1 ?_
    convert hv2Impl using 1
    ring

end Arithmetic.SmoothCurve.NodalFamilyLemmas
