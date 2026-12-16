import P.CanonicalClassInequality.IntersectionPairing.LeadInter

noncomputable section

namespace Arithmetic.Parshin.Inter

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

section hi'0InProof_2

variable {L Ω F F' ι : Type} [Field L] [Field Ω] [Field F] [Field F'] [Algebra L Ω] [Algebra Ω F] [Algebra Ω F']
  [Algebra F F'] [IsScalarTower Ω F F'] [FiniteDimensional F F'] [IrreducibleSubmoduleCondition Ω F] [IrreducibleSubmoduleCondition Ω F'] [Fintype ι] {t : Ω}

theorem valuationIdentityIdentity_57 (k : SchemeBranchSmoothCurveIntegralData) (Q : PlaceImpl Ω F') {f : F} (hf : f ≠ 0) :
    Q.valuationIdentity (algebraMap F F' f) = Q.hasDerivAtEqEta F * (Q.finitePlaceEqFinrank F).valuationIdentity f := k.aevalEqAlgebraMap.ratFunc_28 Ω F F' Q f hf

theorem valuePos_288 (k : SchemeBranchSmoothCurveIntegralData) (Q : PlaceImpl Ω F') : 0 < Q.hasDerivAtEqEta F := by
  have hC := k.aevalEqAlgebraMap
  have hp := (Q.finitePlaceEqFinrank F).aevalIffNeZero hC.ratFunc_3
  have h1 := valuationIdentityIdentity_57 k Q hp
  rw [(Q.finitePlaceEqFinrank F).evalIdentity_6 hC.ratFunc_3, mul_one] at h1
  by_contra h0
  have he : Q.hasDerivAtEqEta F = 0 := by omega
  rw [he, Nat.cast_zero] at h1
  have hφ : algebraMap F F' (Q.finitePlaceEqFinrank F).aevalIff_4 ≠ 0 := (map_ne_zero _).2 hp
  have h2 : Q.valuationIdentity (algebraMap F F' (Q.finitePlaceEqFinrank F).aevalIff_4⁻¹) = 0 := by
    rw [map_inv₀, Q.orderIdentity hC.unfoldVAdd hφ, h1, neg_zero]
  have h3 : algebraMap F F' (Q.finitePlaceEqFinrank F).aevalIff_4⁻¹ ∈ Q.R := (hC.placeCondition_2 Ω F' Q _).2 (Or.inr h2.ge)
  have h4 : (Q.finitePlaceEqFinrank F).aevalIff_4⁻¹ ∈ (Q.finitePlaceEqFinrank F).R := ValuationSubring.mem_comap.2 h3
  rcases (hC.placeCondition_2 Ω F (Q.finitePlaceEqFinrank F) _).1 h4 with h5 | h5
  · exact inv_ne_zero hp h5
  · rw [(Q.finitePlaceEqFinrank F).orderIdentity hC.unfoldVAdd hp, (Q.finitePlaceEqFinrank F).evalIdentity_6 hC.ratFunc_3] at h5
    omega

theorem algebraMapInProof_141 (k : SchemeBranchSmoothCurveIntegralData) (Q : PlaceImpl Ω F') {n : ℤ} {f : F} (hf : (Q.finitePlaceEqFinrank F).oneLeFinrank n f) :
    Q.oneLeFinrank (Q.hasDerivAtEqEta F * n) (algebraMap F F' f) := by
  rcases hf with h | h
  · left; rw [h, map_zero]
  · by_cases h0 : f = 0
    · left; rw [h0, map_zero]
    · right; rw [valuationIdentityIdentity_57 k Q h0]; exact mul_le_mul_of_nonneg_left h (Int.natCast_nonneg _)

theorem algebraMapIdentity_234 (k : SchemeBranchSmoothCurveIntegralData) (Q : PlaceImpl Ω F') {f : F} (hf : (Q.finitePlaceEqFinrank F).oneLeFinrank 0 f) :
    Q.val (algebraMap F F' f) = (Q.finitePlaceEqFinrank F).val f := by
  have hC := k.aevalEqAlgebraMap
  apply Q.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2
  have h1 := (Q.finitePlaceEqFinrank F).algebraMapInProof_8 hC.ratFunc_2 hf
  rw [IsScalarTower.algebraMap_apply Ω F F', ← map_sub]
  have h2 := algebraMapInProof_141 k Q h1
  have h3 : (1 : ℤ) ≤ (Q.hasDerivAtEqEta F : ℤ) := by exact_mod_cast valuePos_288 k Q
  exact Q.leTransInProof (by linarith) h2

theorem lowIdentity_24 (k : SchemeBranchSmoothCurveIntegralData) (evalEqZero_3 : FamImpl) (ht : ElimInrCondition L t) {s : ι → F} (hs : s ≠ 0) (Q : PlaceImpl Ω F') :
    low (algebraMap F F' ∘ s) Q = Q.hasDerivAtEqEta F * low s (Q.finitePlaceEqFinrank F) := by
  obtain ⟨-, hgeImpl, ⟨i, hi, e⟩, -⟩ := (evalEqZero_3 L Ω F t ht ι s hs).1 (Q.finitePlaceEqFinrank F)
  obtain ⟨-, hAlgebraMapEqNotLt, ⟨i', hi', e'⟩, -⟩ := (evalEqZero_3 L Ω F' t ht ι _ (valueNeZero_120 (algebraMap F F') hs)).1 Q
  have hr : (0 : ℤ) ≤ Q.hasDerivAtEqEta F := Int.natCast_nonneg _
  have hi'0 : s i' ≠ 0 := fun h => hi' (by simp [h])
  apply le_antisymm
  · have := (hAlgebraMapEqNotLt i).resolve_left (by simpa using hi)
    rw [Function.comp_apply, valuationIdentityIdentity_57 k Q hi, e] at this
    exact this
  · rw [← e', Function.comp_apply, valuationIdentityIdentity_57 k Q hi'0]
    exact mul_le_mul_of_nonneg_left ((hgeImpl i').resolve_left hi'0) hr

theorem algebraMapEqMul_8 (k : SchemeBranchSmoothCurveIntegralData) (evalEqZero_3 : FamImpl) (ht : ElimInrCondition L t) {s : ι → F} (hs : s ≠ 0) (Q : PlaceImpl Ω F') :
    aMemB Ω (algebraMap F F' ∘ s) Q = Q.hasDerivAtEqEta F * aMemB Ω s (Q.finitePlaceEqFinrank F) := by
  rw [((evalEqZero_3 L Ω F' t ht ι _ (valueNeZero_120 (algebraMap F F') hs)).1 Q).1, ((evalEqZero_3 L Ω F t ht ι s hs).1 (Q.finitePlaceEqFinrank F)).1,
    lowIdentity_24 k evalEqZero_3 ht hs Q]
  ring

theorem evalGtIdentity_2 (k : SchemeBranchSmoothCurveIntegralData) (evalEqZero_3 : FamImpl) (ht : ElimInrCondition L t) {s : ι → F} (hs : s ≠ 0) {σ : F} (hσ : σ ≠ 0)
    (Q : PlaceImpl Ω F') :
    evalGt Ω (algebraMap F F' ∘ s) (algebraMap F F' σ) Q = Q.hasDerivAtEqEta F * evalGt Ω s σ (Q.finitePlaceEqFinrank F) := by
  have hh := ((evalEqZero_3 L Ω F t ht ι s hs).1 (Q.finitePlaceEqFinrank F)).1
  have hh' := ((evalEqZero_3 L Ω F' t ht ι _ (valueNeZero_120 (algebraMap F F') hs)).1 Q).1
  simp only [evalGt, Finsupp.coe_add, Pi.add_apply, hh, hh', FunctionFieldCurves.valuationIdentityIdentity_4 k.aevalEqAlgebraMap.ratFunc_4 hσ,
    FunctionFieldCurves.valuationIdentityIdentity_4 k.aevalEqAlgebraMap.ratFunc_4 ((map_ne_zero (algebraMap F F')).2 hσ), valuationIdentityIdentity_57 k Q hσ,
    lowIdentity_24 k evalEqZero_3 ht hs Q]
  ring

theorem cNeValuation_2 (k : SchemeBranchSmoothCurveIntegralData) (evalEqZero_3 : FamImpl) (ht : ElimInrCondition L t) {s : ι → F} (hs : s ≠ 0) (Q : PlaceImpl Ω F') :
    ∃ c : Ω, c ≠ 0 ∧ ∀ b : Valuation Ω ℝ≥0, detLog (algebraMap F F' ∘ s) Q b = b c * detLog s (Q.finitePlaceEqFinrank F) b := by
  have hC := k.aevalEqAlgebraMap
  obtain ⟨-, hgeImpl, -⟩ := (evalEqZero_3 L Ω F t ht ι s hs).1 (Q.finitePlaceEqFinrank F)
  have hp := (Q.finitePlaceEqFinrank F).aevalIffNeZero hC.ratFunc_3
  have hq := Q.aevalIffNeZero hC.ratFunc_3
  have hAevalIdentity_39 : algebraMap F F' (Q.finitePlaceEqFinrank F).aevalIff_4 ≠ 0 := (map_ne_zero _).2 hp
  obtain ⟨u, starProjectionInProof⟩ : ∃ u, u = algebraMap F F' (Q.finitePlaceEqFinrank F).aevalIff_4 / Q.aevalIff_4 ^ (Q.hasDerivAtEqEta F : ℤ) := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [starProjectionInProof]; exact div_ne_zero hAevalIdentity_39 (zpow_ne_zero _ hq)
  have hu : Q.valuationIdentity u = 0 := by
    rw [starProjectionInProof, Q.valuationIdentityIdentity_2 hC.unfoldVAdd hAevalIdentity_39 (zpow_ne_zero _ hq), valuationIdentityIdentity_57 k Q hp, (Q.finitePlaceEqFinrank F).evalIdentity_6 hC.ratFunc_3,
      Q.valuationIdentityIdentity hC.unfoldVAdd hq, Q.evalIdentity_6 hC.ratFunc_3]
    ring
  have hum : Q.valuationIdentity (u ^ low s (Q.finitePlaceEqFinrank F)) = 0 := by rw [Q.valuationIdentityIdentity hC.unfoldVAdd hu0, hu, mul_zero]
  refine ⟨Q.val (u ^ low s (Q.finitePlaceEqFinrank F)),
    (Q.valuationIdentityIff_2 hC (zpow_ne_zero _ hu0) (Or.inr hum.ge)).2 hum, fun b => ?_⟩
  unfold detLog
  rw [lowIdentity_24 k evalEqZero_3 ht hs Q, Finset.mul_sup₀]
  refine Finset.sup_congr rfl fun i _ => ?_
  have hsi : (Q.finitePlaceEqFinrank F).oneLeFinrank 0 (s i / (Q.finitePlaceEqFinrank F).aevalIff_4 ^ low s (Q.finitePlaceEqFinrank F)) := by
    rcases hgeImpl i with h | h
    · left; rw [h, zero_div]
    · by_cases h0 : s i = 0
      · left; rw [h0, zero_div]
      · right
        rw [(Q.finitePlaceEqFinrank F).valuationIdentityIdentity_2 hC.unfoldVAdd h0 (zpow_ne_zero _ hp), (Q.finitePlaceEqFinrank F).valuationIdentityIdentity hC.unfoldVAdd hp,
          (Q.finitePlaceEqFinrank F).evalIdentity_6 hC.ratFunc_3]
        linarith
  have key : (algebraMap F F' ∘ s) i / Q.aevalIff_4 ^ ((Q.hasDerivAtEqEta F : ℤ) * low s (Q.finitePlaceEqFinrank F)) =
      algebraMap F F' (s i / (Q.finitePlaceEqFinrank F).aevalIff_4 ^ low s (Q.finitePlaceEqFinrank F)) * u ^ low s (Q.finitePlaceEqFinrank F) := by
    rw [starProjectionInProof, Function.comp_apply, map_div₀, map_zpow₀, div_zpow, ← zpow_mul]
    field_simp
  have hg : Q.oneLeFinrank 0 (algebraMap F F' (s i / (Q.finitePlaceEqFinrank F).aevalIff_4 ^ low s (Q.finitePlaceEqFinrank F))) := by
    simpa using algebraMapInProof_141 k Q hsi
  rw [key, Q.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 hg (Or.inr hum.ge), algebraMapIdentity_234 k Q hsi, map_mul]
  exact mul_comm _ _

theorem affineHeightIdentity_17 (k : SchemeBranchSmoothCurveIntegralData) (evalEqZero_3 : FamImpl) (ht : ElimInrCondition L t) {s : ι → F} (hs : s ≠ 0) (Q : PlaceImpl Ω F') :
    affineHeightImpl L (algebraMap F F' ∘ s) t Q = affineHeightImpl L s t (Q.finitePlaceEqFinrank F) := by
  obtain ⟨c, hc, hl⟩ := cNeValuation_2 k evalEqZero_3 ht hs Q
  obtain ⟨-, -, -, hNeInProof, mvPolynomialInProof_1025, -⟩ := (evalEqZero_3 L Ω F t ht ι s hs).1 (Q.finitePlaceEqFinrank F)
  have hm := k.meanInProof ht
  have hp := hm.product c hc
  unfold affineHeightImpl
  have e : (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (detLog (algebraMap F F' ∘ s) Q b.1)) =
      (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (b.1 c)) + fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (detLog s (Q.finitePlaceEqFinrank F) b.1) := by
    funext b
    rw [Pi.add_apply, hl b.1, mulBoundInProof_5 ((map_ne_zero b.1).2 hc) (hNeInProof b)]
  rw [e, hm.vInProof.add _ _ hp.1 mvPolynomialInProof_1025, hp.2, zero_add]

theorem algebraMapIdentity_548 (ly : ValuationSubringCondition_13) {s : ι → F} (n : ℕ) (b : Valuation Ω ℝ≥0) {σ : F} (hσ : σ ≠ 0) :
    sInfValuationSubring (algebraMap F F' ∘ s) n b (algebraMap F F' σ) = sInfValuationSubring s n b σ := by
  unfold sInfValuationSubring
  congr 1
  ext r
  refine exists_congr fun c => and_congr_right fun hc => and_congr_right fun _ => ?_
  constructor
  · intro h V hV
    obtain ⟨V', hV'⟩ := ly F F' (algebraMap F F') V
    have hAlgebraMapIdentity_279 : ∀ a, b a ≤ 1 → algebraMap Ω F' a ∈ V' := fun a ha => by
      rw [IsScalarTower.algebraMap_apply Ω F F', hV']; exact hV a ha
    obtain ⟨i, a', ha', e⟩ := h V' hAlgebraMapIdentity_279
    have hsi : s i ^ n ≠ 0 := by
      intro h0
      apply hσ
      apply (algebraMap F F').injective
      rw [map_zero, e, Function.comp_apply, ← map_pow, h0, map_zero, mul_zero, smul_zero]
    have hc' : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
    have hcImpl : algebraMap Ω F' c ≠ 0 := (map_ne_zero _).2 hc
    have hAlgebraMapNeMapPow : algebraMap F F' (s i) ^ n ≠ 0 := by rw [← map_pow]; exact (map_ne_zero _).2 hsi
    refine ⟨i, σ / (algebraMap Ω F c * s i ^ n), ?_, ?_⟩
    · rw [← hV']
      have singleIdentity : algebraMap F F' (σ / (algebraMap Ω F c * s i ^ n)) = a' := by
        rw [map_div₀, e, map_mul, map_pow, ← IsScalarTower.algebraMap_apply, Algebra.smul_def,
          Function.comp_apply]
        field_simp
      rw [singleIdentity]; exact ha'
    · rw [Algebra.smul_def]
      field_simp
  · intro h V' hV'
    have hW : ∀ a, b a ≤ 1 → algebraMap Ω F a ∈ V'.comap (algebraMap F F') := fun a ha => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hV' a ha
    obtain ⟨i, a, ha, e⟩ := h _ hW
    refine ⟨i, algebraMap F F' a, ha, ?_⟩
    rw [e, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
    rfl

theorem sumEqFinrank_5 (k : SchemeBranchSmoothCurveIntegralData) {R : Type} [CommRing R] (D : EqnLocallyOpensToBaseData Ω F) (D' : EqnLocallyOpensToBaseData Ω F')
    (hD : ∀ Q, D' Q = Q.hasDerivAtEqEta F * D (Q.finitePlaceEqFinrank F)) (g : PlaceImpl Ω F → R) :
    D'.sum (fun Q n => (n : R) * g (Q.finitePlaceEqFinrank F)) = (finrank F F' : R) * D.sum (fun P n => (n : R) * g P) := by
  choose S hS hsum using fun P : PlaceImpl Ω F => k.aevalEqAlgebraMap.ratFunc_26 Ω F F' P
  have hsub : D'.support ⊆ D.support.biUnion S := by
    intro Q hQ
    rw [Finsupp.mem_support_iff, hD] at hQ
    rw [Finset.mem_biUnion]
    exact ⟨Q.finitePlaceEqFinrank F, Finsupp.mem_support_iff.2 fun h => hQ (by rw [h, mul_zero]), (hS _ Q).1 rfl⟩
  rw [Finsupp.sum_of_support_subset D' hsub _ (fun _ _ => by simp), Finset.sum_biUnion]
  · rw [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    have e : ∀ Q ∈ S P, (D' Q : R) * g (Q.finitePlaceEqFinrank F) = (Q.hasDerivAtEqEta F : R) * ((D P : R) * g P) := by
      intro Q hQ
      have hb := (hS P Q).2 hQ
      rw [hD, hb]
      push_cast
      ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, ← Nat.cast_sum, hsum P]
  · intro P _ P' _ hNeInProof
    exact Finset.disjoint_left.2 fun Q h1 h2 => hNeInProof (((hS P Q).2 h1).symm.trans ((hS P' Q).2 h2))

theorem ackBoundEqFinrank (k : SchemeBranchSmoothCurveIntegralData) (evalEqZero_3 : FamImpl) (ly : ValuationSubringCondition_13) (ht : ElimInrCondition L t) {κ : Type} [Fintype κ] {s : ι → F}
    {s' : κ → F} (hs : s ≠ 0) (hs' : s' ≠ 0) {σ : F} (hσ : σ ≠ 0) :
    ackBound L t (algebraMap F F' ∘ s') (algebraMap F F' ∘ s) (algebraMap F F' σ) = finrank F F' * ackBound L t s' s σ := by
  have h1 : (evalGt Ω (algebraMap F F' ∘ s) (algebraMap F F' σ)).sum
      (fun Q n => (n : ℝ) * affineHeightImpl L (algebraMap F F' ∘ s') t Q) =
      (finrank F F' : ℝ) * (evalGt Ω s σ).sum (fun P n => (n : ℝ) * affineHeightImpl L s' t P) := by
    rw [← sumEqFinrank_5 k (evalGt Ω s σ) (evalGt Ω (algebraMap F F' ∘ s) (algebraMap F F' σ)) (evalGtIdentity_2 k evalEqZero_3 ht hs hσ)
      (affineHeightImpl L s' t)]
    exact Finsupp.sum_congr fun Q _ => by simp only [affineHeightIdentity_17 k evalEqZero_3 ht hs' Q]
  have h2 : (aMemB Ω (algebraMap F F' ∘ s')).asIdealEqP = finrank F F' * (aMemB Ω s').asIdealEqP := by
    have := sumEqFinrank_5 k (R := ℤ) (aMemB Ω s') (aMemB Ω (algebraMap F F' ∘ s')) (algebraMapEqMul_8 k evalEqZero_3 ht hs') fun _ => 1
    simpa [EqnLocallyOpensToBaseData.asIdealEqP] using this
  have h3 : arithmeticInProof_9 (fun b : FieldPointAbsoluteValueStrictData L t => sInfValuationSubring (algebraMap F F' ∘ s) 1 b.1) (algebraMap F F' σ) =
      arithmeticInProof_9 (fun b : FieldPointAbsoluteValueStrictData L t => sInfValuationSubring s 1 b.1) σ := by
    unfold arithmeticInProof_9
    congr 1
    funext b
    exact congrArg logLeNatAbs (algebraMapIdentity_548 ly 1 b.1 hσ)
  unfold ackBound
  rw [h1, h2, h3]
  push_cast
  ring

end hi'0InProof_2

theorem letIToRingHom : FamIndepCondition := by
  intro k evalEqZero_3 ly L Ω F _ _ _ _ _ _ t ht F' _ _ _ j y hy
  have hC := k.aevalEqAlgebraMap
  letI : Algebra F F' := j.toRingHom.toAlgebra
  haveI : IsScalarTower Ω F F' := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  have hnc : ∀ c : Ω, y ≠ algebraMap Ω F c := fun c h => hy (by rw [h]; exact isAlgebraic_algebraMap c)
  have hAlgebraMapIdentity_26 : ∀ c : Ω, j y ≠ algebraMap Ω F' c := fun c h =>
    hnc c (j.toRingHom.injective (h.trans (j.commutes c).symm))
  haveI hfy : FiniteDimensional Ω⟮y⟯ F := (hC.sumMax Ω F y hnc).1
  haveI hfy' : FiniteDimensional Ω⟮j y⟯ F' := (hC.sumMax Ω F' (j y) hAlgebraMapIdentity_26).1
  haveI : FiniteDimensional F F' := by
    have hle : Ω⟮j y⟯ ≤ j.fieldRange := IntermediateField.adjoin_simple_le_iff.2 (AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)
    let B := Module.finBasis Ω⟮j y⟯ F'
    refine ⟨⟨Finset.univ.image B, eq_top_iff.2 fun v _ => ?_⟩⟩
    rw [← B.sum_repr v]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨f, hf⟩ := AlgHom.mem_fieldRange.1 (hle (B.repr v i).2)
    have e : (B.repr v i) • B i = f • B i := by
      rw [Algebra.smul_def, Algebra.smul_def, IntermediateField.algebraMap_apply, ← hf]
      rfl
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  refine ⟨finrank F F', Module.finrank_pos, ?_, fun ι _ s hs => ⟨fun Q => ⟨Q.finitePlaceEqFinrank F, affineHeightIdentity_17 k evalEqZero_3 ht hs Q⟩,
    fun κ _ s' σ hs' hσ => ackBoundEqFinrank k evalEqZero_3 ly ht hs hs' hσ⟩⟩
  letI : Algebra Ω⟮y⟯ F' := ((algebraMap F F').comp (algebraMap Ω⟮y⟯ F)).toAlgebra
  haveI : IsScalarTower Ω⟮y⟯ F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hmapImpl : Ω⟮y⟯.map j = Ω⟮j y⟯ := by rw [IntermediateField.adjoin_map, Set.image_singleton]
  let i : Ω⟮y⟯ ≃+* Ω⟮j y⟯ :=
    ((IntermediateField.equivMap Ω⟮y⟯ j).trans (IntermediateField.equivOfEq hmapImpl)).toRingEquiv
  have e1 : finrank Ω⟮y⟯ F' = finrank Ω⟮j y⟯ F' :=
    Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl F') (by ext x; rfl)
  rw [← e1, ← Module.finrank_mul_finrank (F := Ω⟮y⟯) (K := F) (A := F'), mul_comm]

end Arithmetic.Parshin.Inter
