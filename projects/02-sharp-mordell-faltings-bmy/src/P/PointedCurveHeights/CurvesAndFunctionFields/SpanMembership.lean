import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace ackMembershipStarIdentityMap

open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem nontrivialTensorProduct {t : K} (ht : Transcendental k t) : IsIntegrallyClosed (Algebra.adjoin k {t}) := by
  have : IsPrincipalIdealRing (Algebra.adjoin k {t}) :=
    .of_surjective _ (Polynomial.algEquivOfTranscendental k t ht).surjective
  infer_instance

theorem aevalAevalEqAeval (t x : K) (p : k[X][X]) :
    aevalAeval t x p = eval₂ (aeval t).toRingHom x p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, eval₂_add]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

theorem adjoinIdentity_18 (t x : K) : Algebra.adjoin k {t, x} =
    (Algebra.adjoin (Algebra.adjoin k {t}) {x}).restrictScalars k := by
  rw [Set.insert_eq, Algebra.adjoin_union_eq_adjoin_adjoin]

theorem evalIdentity_29 {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    [Algebra.IsSeparable k⟮t⟯ K] {x : K} (hx : IsIntegral (Algebra.adjoin k {t}) x)
    (htop : Algebra.adjoin k⟮t⟯ {x} = ⊤) (y : K) :
    (∀ b ∈ Algebra.adjoin k {t, x}, (Algebra.trace k⟮t⟯ K (y * b) : K) ∈ Algebra.adjoin k {t}) ↔
      y * aeval x (derivative (minpoly (Algebra.adjoin k {t}) x)) ∈ Algebra.adjoin k {t, x} := by
  have := nontrivialTensorProduct ht
  have hd := traceForm_dualSubmodule_adjoin (Algebra.adjoin k {t}) k⟮t⟯ htop hx
  have hD : aeval x (derivative (minpoly k⟮t⟯ x)) =
      aeval x (derivative (minpoly (Algebra.adjoin k {t}) x)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' k⟮t⟯ hx, derivative_map,
      aeval_map_algebraMap]
  have hNeInProof : aeval x (derivative (minpoly k⟮t⟯ x)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable k⟮t⟯ x).aeval_derivative_ne_zero (minpoly.aeval _ _)
  rw [hD] at hd hNeInProof
  rw [adjoinIdentity_18]
  have key : y ∈ (Algebra.traceForm k⟮t⟯ K).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Algebra.adjoin k {t}) {x})) ↔ _ :=
    Iff.of_eq (congrArg (y ∈ ·) hd)
  rw [LinearMap.BilinForm.mem_dualSubmodule, Submodule.mem_smul_pointwise_iff_exists] at key
  simp only [Subalgebra.mem_restrictScalars]
  constructor
  · intro h
    obtain ⟨b, hb, e⟩ := key.1 fun b hb =>
      Submodule.mem_one.2 ⟨⟨_, h b hb⟩, Subtype.ext (by simp [Algebra.traceForm_apply])⟩
    rw [← e, smul_eq_mul, mul_comm, mul_inv_cancel_left₀ hNeInProof]
    exact hb
  · intro h b hb
    obtain ⟨⟨a, ha⟩, e⟩ := Submodule.mem_one.1 (key.2 ⟨_, h, by
      rw [smul_eq_mul, mul_comm y, inv_mul_cancel_left₀ hNeInProof]⟩ b hb)
    have : (Algebra.trace k⟮t⟯ K (y * b) : K) = a := by
      rw [← Algebra.traceForm_apply, ← e]; rfl
    exact this ▸ ha


theorem xMemAlgebraicIndependent {t f : K} : f ∈ existsCharZeroIsAlgClosed_2 k t ↔ IsIntegral (Algebra.adjoin k {t}) f := Iff.rfl

theorem tMembership_10 (t : K) : t ∈ existsCharZeroIsAlgClosed_2 k t :=
  xMemAlgebraicIndependent.2 (isIntegral_algebraMap (x := (⟨t, Algebra.self_mem_adjoin_singleton k t⟩ :
    Algebra.adjoin k {t})))

def spanMembership_3 {t : K} (ht : Transcendental k t) (x : K) : k[X][X] :=
  (minpoly (Algebra.adjoin k {t}) x).map
    ((Polynomial.algEquivOfTranscendental k t ht).symm : Algebra.adjoin k {t} →+* k[X])

theorem aevalEqAlgebraMap_32 {t : K} (ht : Transcendental k t) :
    (aeval t).toRingHom.comp
      ((Polynomial.algEquivOfTranscendental k t ht).symm : Algebra.adjoin k {t} →+* k[X]) =
      algebraMap (Algebra.adjoin k {t}) K := by
  ext a
  have h := congrArg Subtype.val ((Polynomial.algEquivOfTranscendental k t ht).apply_symm_apply a)
  rw [Polynomial.algEquivOfTranscendental_apply] at h
  rw [Polynomial.aeval_subalgebra_coe] at h
  exact h

theorem aevalAevalEqAeval_9 {t : K} (ht : Transcendental k t) (x : K) (p : (Algebra.adjoin k {t})[X]) :
    aevalAeval t x (p.map
      ((Polynomial.algEquivOfTranscendental k t ht).symm : Algebra.adjoin k {t} →+* k[X])) =
      aeval x p := by
  rw [aevalAevalEqAeval, eval₂_map, aevalEqAlgebraMap_32, aeval_def]

theorem adjoinIff_4 (hasFDerivAtIdentity : TranscendentalElimConditionCondition) (elimBound_3 : SubringIsDedekindDomainCondition) (gen : IsHomogeneousGenCondition_2) (jac : ValuationSubringOverCondition_8)
    [PerfectField k] (hK : TranscendentalFiniteDimensional k K) {t : K} [FiniteDimensional k⟮t⟯ K]
    (ht : CoeffSubfieldCondition k t)
    (W : ValuationSubring K) (hW : Over k W) (htWImpl : t ∈ W) :
    ∃ x d u : K, u ∈ Algebra.adjoin k {t, x} ∧ W.valuation u = 1 ∧
      (∀ b ∈ existsCharZeroIsAlgClosed_2 k t, u * b ∈ Algebra.adjoin k {t, x}) ∧
      Algebra.adjoin k {t, x} ≤ existsCharZeroIsAlgClosed_2 k t ∧
      (∀ s : K, s • KaehlerDifferential.D k K t ∈ formsOn k (W : Set K) ↔ s * d ∈ W) ∧
      ∀ y : K, (∀ b ∈ Algebra.adjoin k {t, x},
        (Algebra.trace k⟮t⟯ K (y * b) : K) ∈ Algebra.adjoin k {t}) ↔
          y * d ∈ Algebra.adjoin k {t, x} := by
  have hFractionalIdeal := hasFDerivAtIdentity k K hK t ht.1
  obtain ⟨hB, -, -⟩ := hFractionalIdeal.1
  have hsep := ht.2
  have hBMemW : (existsCharZeroIsAlgClosed_2 k t : Set K) ⊆ W := (hFractionalIdeal.2.1 W hW).2 htWImpl
  have hElimBoundIdentity_3 := elimBound_3 K (existsCharZeroIsAlgClosed_2 k t).toSubring hB.isDedekindDomainInProof hB.fraction
  obtain ⟨x, hxB, u, hu, hvImpl, hubImpl⟩ := gen k K hK t W ht hW htWImpl
  have hxi : IsIntegral (Algebra.adjoin k {t}) x := xMemAlgebraicIndependent.1 hxB
  have hle : Algebra.adjoin k {t, x} ≤ existsCharZeroIsAlgClosed_2 k t := by
    rw [Algebra.adjoin_le_iff]
    rintro z (rfl | rfl)
    · exact tMembership_10 z
    · exact hxB
  have hIsAlgebraicEqIsIntegral : IsAlgebraic k⟮t⟯ x := (Algebra.IsIntegral.isIntegral x).isAlgebraic
  have hsub : ∀ z ∈ Algebra.adjoin k {t, x}, z ∈ k⟮t⟯⟮x⟯ := by
    intro z hz
    rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic hIsAlgebraicEqIsIntegral]
    have : Algebra.adjoin k {t, x} ≤ (Algebra.adjoin k⟮t⟯ {x}).restrictScalars k := by
      rw [Algebra.adjoin_le_iff]
      rintro z (rfl | rfl)
      · have := Subalgebra.algebraMap_mem (Algebra.adjoin k⟮z⟯ {x}) (AdjoinSimple.gen k z)
        rwa [AdjoinSimple.algebraMap_gen] at this
      · exact (Subalgebra.mem_restrictScalars k).2 (Algebra.subset_adjoin (Set.mem_singleton _))
    exact this hz
  have hfieldImpl : k⟮t⟯⟮x⟯ = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have := hB.fraction
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := existsCharZeroIsAlgClosed_2 k t) y
    have hu0 : u ≠ 0 := by rintro rfl; simp at hvImpl
    have e : (algebraMap (existsCharZeroIsAlgClosed_2 k t) K a) / (algebraMap (existsCharZeroIsAlgClosed_2 k t) K b) =
        (u * a) / (u * b) := by rw [mul_div_mul_left _ _ hu0]; rfl
    rw [e]
    exact div_mem (hsub _ (hubImpl _ a.2)) (hsub _ (hubImpl _ b.2))
  have htop : Algebra.adjoin k⟮t⟯ {x} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hIsAlgebraicEqIsIntegral, hfieldImpl, top_toSubalgebra]
  have := nontrivialTensorProduct ht.1
  have hdegImpl : (spanMembership_3 ht.1 x).natDegree = Module.finrank k⟮t⟯ K := by
    rw [spanMembership_3, (minpoly.monic hxi).natDegree_map, ← finrank_top', ← hfieldImpl,
      adjoin.finrank (Algebra.IsIntegral.isIntegral x),
      minpoly.isIntegrallyClosed_eq_field_fractions' k⟮t⟯ hxi, (minpoly.monic hxi).natDegree_map]
  have hloc : ∀ y ∈ W, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧
      u * y ∈ Algebra.adjoin k {t, x} := by
    intro y hy
    obtain ⟨c, hCBound_2, hcvImpl, hcyImpl⟩ := (hElimBoundIdentity_3.2.2 W hBMemW).1 y hy
    refine ⟨u * (u * c), mul_mem hu (hubImpl c hCBound_2), by simp [hvImpl, hcvImpl], ?_⟩
    rw [show u * (u * c) * y = u * (u * (c * y)) by ring]
    exact mul_mem hu (hubImpl _ hcyImpl)
  have hj := jac k K hK t x W (spanMembership_3 ht.1 x) ht hW htWImpl (hBMemW hxB) ((minpoly.monic hxi).map _) hdegImpl
    (by rw [spanMembership_3, aevalAevalEqAeval_9, minpoly.aeval]) hloc
  refine ⟨x, aeval x (derivative (minpoly (Algebra.adjoin k {t}) x)), u, hu, hvImpl, hubImpl, hle,
    fun s => ?_, evalIdentity_29 ht.1 hxi htop⟩
  rw [hj, spanMembership_3, derivative_map, aevalAevalEqAeval_9]

theorem adjoinEqTop_3 (B : Subalgebra k K) [IsDedekindDomain B] [IsFractionRing B K]
    (hint : ∀ f : K, (∀ W : ValuationSubring K, (B : Set K) ⊆ W → f ∈ W) → f ∈ B) (I : Ideal B)
    (h : ∀ W : ValuationSubring K, (B : Set K) ⊆ W → ∃ b ∈ I, W.valuation (b : K) = 1) :
    I = ⊤ := by
  by_contra hNeInProof
  have hbot : I ≠ ⊥ := by
    obtain ⟨b, hb, hvImpl⟩ := h ⊤ (fun _ _ => trivial)
    intro h0
    rw [h0, Ideal.mem_bot] at hb
    simp [hb] at hvImpl
  have hJImpl : ¬ ((I : FractionalIdeal (nonZeroDivisors B) K)⁻¹ ≤ 1) := by
    intro hle
    have : (1 : FractionalIdeal (nonZeroDivisors B) K) ≤ I := by
      calc (1 : FractionalIdeal (nonZeroDivisors B) K)
          = I * (I : FractionalIdeal (nonZeroDivisors B) K)⁻¹ :=
            (FractionalIdeal.coe_ideal_mul_inv I hbot).symm
        _ ≤ I * 1 := by gcongr
        _ = I := mul_one _
    exact hNeInProof (by
      rw [← Ideal.one_eq_top, ← FractionalIdeal.coeIdeal_eq_one (K := K)]
      exact le_antisymm FractionalIdeal.coeIdeal_le_one this)
  obtain ⟨f, loopInProof, hf1⟩ := SetLike.not_le_iff_exists.1 hJImpl
  have hfB : f ∉ B := fun hfB => hf1 ((FractionalIdeal.mem_one_iff _).2 ⟨⟨f, hfB⟩, rfl⟩)
  apply hfB
  apply hint
  intro W hW
  obtain ⟨b, hb, hvImpl⟩ := h W hW
  have hfb : f * b ∈ (1 : FractionalIdeal (nonZeroDivisors B) K) :=
    (FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.2 hbot)).1 loopInProof _
      ((FractionalIdeal.mem_coeIdeal _).2 ⟨b, hb, rfl⟩)
  obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 hfb
  have hcWImpl : f * b ∈ W := hc ▸ hW c.2
  rw [← ValuationSubring.valuation_le_one_iff] at hcWImpl ⊢
  rwa [map_mul, hvImpl, mul_one] at hcWImpl

theorem rangeEqIdeal : ArithmeticConditionCondition_103 := by
  intro _ sep hasFDerivAtIdentity elimBound_3 gen jac k K _ _ _ _ hK t s ht
  have hFractionalIdeal := hasFDerivAtIdentity k K hK t ht.1
  obtain ⟨hB, -, -⟩ := hFractionalIdeal.1
  have := hB.isDedekindDomainInProof
  have := hB.fraction
  have : FiniteDimensional k⟮t⟯ K := (sep k K hK).1 t ht.1
  have hElimBoundIdentity_3 := elimBound_3 K (existsCharZeroIsAlgClosed_2 k t).toSubring hB.isDedekindDomainInProof hB.fraction
  have hBMemW : ∀ W : ValuationSubring K, (existsCharZeroIsAlgClosed_2 k t : Set K) ⊆ W → Over k W ∧ t ∈ W :=
    fun W hW => ⟨fun c => hW (Subalgebra.algebraMap_mem _ c), hW (tMembership_10 t)⟩
  constructor
  · intro hs W hW htWImpl
    obtain ⟨x, d, u, -, -, -, hle, hform, hAevalIdentity_28⟩ := adjoinIff_4 hasFDerivAtIdentity elimBound_3 gen jac hK ht W hW htWImpl
    rw [hform]
    exact (hFractionalIdeal.2.1 W hW).2 htWImpl (hle ((hAevalIdentity_28 s).1 fun b hb => hs b (hle hb)))
  · intro h
    let I : Ideal (existsCharZeroIsAlgClosed_2 k t) :=
      { carrier := {b | ∀ f ∈ existsCharZeroIsAlgClosed_2 k t,
          (Algebra.trace k⟮t⟯ K (s * ((b : K) * f)) : K) ∈ Algebra.adjoin k {t}}
        add_mem' := fun {a b} ha hb f hf => by
          simp only [Subalgebra.coe_add, add_mul, mul_add, map_add,
            IntermediateField.coe_add]
          exact add_mem (ha f hf) (hb f hf)
        zero_mem' := fun f _ => by simp
        smul_mem' := fun c b hb f hf => by
          have := hb _ (mul_mem c.2 hf)
          simp only [smul_eq_mul, Subalgebra.coe_mul]
          rwa [show (c : K) * b * f = b * (c * f) by ring] }
    have hI : I = ⊤ := by
      refine adjoinEqTop_3 (existsCharZeroIsAlgClosed_2 k t) (fun f hf => hElimBoundIdentity_3.1 _ le_rfl f hf) I fun W hW => ?_
      obtain ⟨hSubmoduleEqValuationSubring, htWImpl⟩ := hBMemW W hW
      obtain ⟨x, d, u, hu, hvImpl, hubImpl, hle, hform, hAevalIdentity_28⟩ := adjoinIff_4 hasFDerivAtIdentity elimBound_3 gen jac hK ht W hSubmoduleEqValuationSubring htWImpl
      obtain ⟨c, hCBound_2, hcvImpl, hc⟩ := (hElimBoundIdentity_3.2.2 W hW).1 _ ((hform s).1 (h W hSubmoduleEqValuationSubring htWImpl))
      have h1 : u * c * s * d ∈ Algebra.adjoin k {t, x} := by
        rw [show u * c * s * d = u * (c * (s * d)) by ring]
        exact hubImpl _ hc
      have h2 := (hAevalIdentity_28 (u * c * s)).2 h1
      refine ⟨⟨u * u * c, mul_mem (mul_mem (hle hu) (hle hu)) hCBound_2⟩, fun f hf => ?_, ?_⟩
      · have := h2 _ (hubImpl f hf)
        rwa [show u * c * s * (u * f) = s * (u * u * c * f) by ring] at this
      · simp [hvImpl, hcvImpl]
    intro f hf
    have h1 : (1 : existsCharZeroIsAlgClosed_2 k t) ∈ I := hI ▸ Submodule.mem_top
    simpa using h1 f hf

end ackMembershipStarIdentityMap

theorem ackMembershipStarIdentityMap : ArithmeticConditionCondition_103 := ackMembershipStarIdentityMap.rangeEqIdeal

end Arithmetic.SmoothCurve
