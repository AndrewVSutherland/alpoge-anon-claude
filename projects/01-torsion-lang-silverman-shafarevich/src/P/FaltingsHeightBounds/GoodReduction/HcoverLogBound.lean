module
public import P.FaltingsHeightBounds.GoodReduction.ValuationSubringIsAlgebraicCondition
public import P.FaltingsHeightBounds.GoodReduction.HcoverBiUnion
public import Mathlib.FieldTheory.AlgebraicClosure

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces.TopFormModelCoeffCondition
open NumberField Neron Dual TopFormModelCoeffCondition_2

public theorem hcoverLogBound : TopFormModelValuationSubring := by
  intro hF L K F _ _ _ _ _ _ a ψ hclImpl g m O hcov coeEvalRingHom
  classical
  obtain ⟨c, 𝒮, hc0, hcover, hreg⟩ := hcov
  obtain ⟨hfin, hupImpl⟩ := hF.logBound_18 L K F a ψ hclImpl
  obtain ⟨L₁, hL₁, hAlgebraMapLeT, hra, hS⟩ := hfin (𝒮.biUnion id) {c}
  haveI : FiniteDimensional ℚ L₁ := hL₁
  haveI : NumberField L₁ := ⟨⟩
  let a₁ : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
  have hxb : BijectiveOfRealCondition L (fun j => (m.coord j : K)) := ((hF.dualInProof_8 L K g).1 m).1
  have hab : (algebraMap L₁ AlgebraicClosureCarrier).comp a₁ = a := RingHom.ext fun _ => rfl
  obtain ⟨K', _, _, _, hK'⟩ := (hupImpl L₁ a₁ (algebraMap L₁ AlgebraicClosureCarrier) hab).1
  obtain ⟨ψ', hcl', hHclHrange, hrange⟩ := (hupImpl L₁ a₁ (algebraMap L₁ AlgebraicClosureCarrier) hab).2 K' hK'
  have hcmem : c ∈ L₁ := hAlgebraMapLeT (Finset.mem_coe.2 (Finset.mem_singleton_self c))
  have finsuppSingle_55 : ψ' (algebraMap L₁ K' ⟨c, hcmem⟩) = algebraMap AlgebraicClosureCarrier F c := by
    rw [← RingHom.comp_apply, hcl'.1]; rfl
  have hAlgebraicIndependentEqMap : ∀ y : K, ψ' (algebraMap K K' y) = ψ y := fun y => by rw [← RingHom.comp_apply, hHclHrange]
  have hToRingEquivEqBy : ∀ S ∈ 𝒮, ∀ z ∈ S, z ∈ ψ'.fieldRange := by
    intro S hComap z hz
    have hz' : z ∈ Subfield.closure (Set.range ψ ∪ algebraMap AlgebraicClosureCarrier F '' L₁) :=
      hS (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨S, hComap, hz⟩))
    rw [hrange]
    refine Subfield.closure_mono (Set.union_subset_union_right _ ?_) hz'
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, ⟨⟨q, hq⟩, rfl⟩, rfl⟩
  obtain ⟨B, hB⟩ := (O.toLocalSubring.map ψ).exists_le_valuationSubring
  have hOB : ∀ y ∈ O, ψ y ∈ B := fun y hy => by
    have := hB.1 (show ψ y ∈ (O.toLocalSubring.map ψ).toSubring by
      rw [LocalSubring.map_toSubring]; exact ⟨y, hy, rfl⟩)
    exact this
  have hQLeB : ∀ q : AlgebraicClosureCarrier, algebraMap AlgebraicClosureCarrier F q ∈ B := by
    intro q
    letI := a.toAlgebra
    have hq : IsIntegral L q := ((letIInProof_7 a).isAlgebraic q).isIntegral
    let φ : L →+* B := (ψ.comp (algebraMap L K)).codRestrict B fun l => hOB _ (coeEvalRingHom l)
    have hφ : (algebraMap B F).comp φ = (algebraMap AlgebraicClosureCarrier F).comp (algebraMap L AlgebraicClosureCarrier) := by
      ext l; exact RingHom.congr_fun hclImpl.1 l
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.map_of_comp_eq φ (algebraMap AlgebraicClosureCarrier F) hφ hq)
    rw [← hy]; exact y.2
  let O' : ValuationSubring K' := B.comap ψ'
  have hComapIdentity_12 : O'.comap (algebraMap K K') = O := by
    ext y
    show ψ' (algebraMap K K' y) ∈ B ↔ y ∈ O
    rw [hAlgebraicIndependentEqMap]
    exact ⟨fun h => yMemO_3 ψ O B hB h, hOB y⟩
  have hAlgebraMapIdentity_269 : ∀ l : L₁, algebraMap L₁ K' l ∈ O' := fun l => by
    show ψ' (algebraMap L₁ K' l) ∈ B
    rw [← RingHom.comp_apply, hcl'.1]; exact hQLeB _
  have halg : Algebra.IsAlgebraic K K' := by
    refine ⟨fun z => ?_⟩
    have hz : z ∈ Subfield.closure (Set.range (algebraMap L₁ K') ∪ Set.range (algebraMap K K')) :=
      hK'.2.2 ▸ Subfield.mem_top z
    rw [← mem_algebraicClosure_iff]
    refine (Subfield.closure_le (t := (algebraicClosure K K').toSubfield)).2 ?_ hz
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · show algebraMap L₁ K' l ∈ algebraicClosure K K'
      rw [mem_algebraicClosure_iff]
      have hAlgebraMapEqLL : (letI := a.toAlgebra; IsAlgebraic L (l : AlgebraicClosureCarrier)) := (letIInProof_7 a).isAlgebraic _
      obtain ⟨p, hp0, hp⟩ := hAlgebraMapEqLL
      have h1 : p.eval₂ a₁ l = 0 := (algebraMap L₁ AlgebraicClosureCarrier).injective (by
        rw [Polynomial.hom_eval₂, hab, map_zero]; exact hp)
      refine ⟨p.map (algebraMap L K), (Polynomial.map_ne_zero_iff (algebraMap L K).injective).2 hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hK'.1, ← Polynomial.hom_eval₂, h1, map_zero]
    · exact (algebraicClosure K K').algebraMap_mem k
  obtain ⟨S, hComap, hSB⟩ := hcover B
  have hpre : ∀ z ∈ S, ∃ y ∈ O', ψ' y = z := fun z hz => by
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 (hToRingEquivEqBy S hComap z hz)
    exact ⟨y, hSB _ hz, rfl⟩
  obtain ⟨n, A, f, hmem, heq⟩ := hreg S hComap
  choose A' hA' hInsertOnePoint using fun j => hpre _ (hmem j).1
  choose f' hf' hFderivIdentity_4 using fun j i => hpre _ ((hmem j).2 i)
  refine ⟨L₁, K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, a₁, O', ⟨c, hcmem⟩,
    n, A', f', hK', halg, hComapIdentity_12, hAlgebraMapIdentity_269, fun h => hc0 (congrArg Subtype.val h), fun j => ⟨hA' j, fun i => hf' j i⟩, ?_⟩
  have hsum := ((hF.dualInProof_13 L₁ K' AlgebraicClosureCarrier F (algebraMap L₁ AlgebraicClosureCarrier) ψ' g (n + 1)
    (Fin.cons (algebraMap L₁ K' ⟨c, hcmem⟩ * algebraMap K K' (m.coeff : K)) fun j => -A' j)
    (Fin.cons (algebraMap K K' ∘ fun j => (m.coord j : K)) f') hcl'.1).2 (letIInProof_7 _)
    ⟨_, algebraMapInProof_32 hK' hxb⟩ ?_)
  · rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.cons_zero, Fin.cons_succ] at hsum
    rw [add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib] at hsum
    simp only [natDegreeIdentity, neg_smul, neg_neg] at hsum
    rw [TopFormModel.algebraMapCoeff, smul_smul]
    exact hsum
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, map_mul, map_neg, finsuppSingle_55, hAlgebraicIndependentEqMap, hInsertOnePoint]
    have hx' : ψ' ∘ (algebraMap K K' ∘ fun j => (m.coord j : K)) = fun j => ψ (m.coord j) :=
      funext fun j => hAlgebraicIndependentEqMap _
    have hf'' : ∀ j, ψ' ∘ f' j = f j := fun j => funext (hFderivIdentity_4 j)
    rw [hx']
    simp only [hf'']
    rw [heq]
    simp only [natDegreeIdentity, neg_smul, Finset.sum_neg_distrib, add_neg_cancel]

end Arithmetic.AbelianHeights.SmoothPlaces.TopFormModelCoeffCondition
