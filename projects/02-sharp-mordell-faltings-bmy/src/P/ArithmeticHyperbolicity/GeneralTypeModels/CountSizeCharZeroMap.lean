import P.ArithmeticHyperbolicity.PluriformHeightBounds.GenIdentityIndMap

noncomputable section

open MvPolynomial Arithmetic.V Arithmetic.V.SchemeSetting NumberField Module Height
open Arithmetic.BombieriLang.SumElimCompMemUnionTheory Arithmetic.BombieriLang.LastTotalWeightTheory

namespace Arithmetic.GeneralTypeModels

theorem isAlgebraicGt_6 {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} (E : IntermediateField L K)
    (τ : Fin p → E) (hE : HasTrdeg L E p) (hτ : AlgebraicIndependent L fun a => (τ a : K)) (a : E) :
    IsAlgebraic (IntermediateField.adjoin L (Set.range fun a => (τ a : K))) (a : K) := by
  obtain ⟨s, hs⟩ := hE
  have hCardLeG_2 : AlgebraicIndependent L τ := AlgebraicIndependent.of_comp E.val hτ
  have hb : IsTranscendenceBasis L τ :=
    hCardLeG_2.isTranscendenceBasis_of_trdeg_le_of_finite hs.cardinalMk_eq_trdeg.ge
  have halg := hb.isAlgebraic_field.isAlgebraic a
  set B := IntermediateField.adjoin L (Set.range fun a => (τ a : K))
  have hmem : ∀ x : IntermediateField.adjoin L (Set.range τ), ((x : E) : K) ∈ B := fun x => by
    have h1 := (IntermediateField.map_mem_map (S := IntermediateField.adjoin L (Set.range τ)) (f := E.val)).2 x.2
    rwa [IntermediateField.adjoin_map, ← Set.range_comp] at h1
  let φ : IntermediateField.adjoin L (Set.range τ) →+* B :=
    (E.val.toRingHom.comp (algebraMap _ E)).codRestrict B hmem
  exact halg.ringHom_of_comp_eq φ E.val.toRingHom φ.injective (by ext; rfl)

theorem countSizeCharZeroMap : FlatIntermediateFieldCondition → NumberFieldSubalgebraCondition_13 := by
  classical
  intro iSupConstZero_3 L K _ _ _ _ X Δ p m E τ f T₀ hE hSLeUniv
  set finiteIndexInProof_31 : Fin p → K := fun a => (τ a : K) with hFixingSubgroupMembership
  set submoduleZMod_8 : Fin (p + 1) → K := fun i => (f i : K) with hfK
  have hCountSizeIdentity : Δ.countSize.IndependentRatiosValuationSubring m finiteIndexInProof_31 submoduleZMod_8 := hSLeUniv
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have logFinrankFinrank := BombieriLang.intermediateFieldAdjoin_11 BombieriLang.algebraicClosureInProof_3 BombieriLang.derivationInProof_22
  have hMemSubtype := BombieriLang.compactnessCharZero BombieriLang.continuousContinuousApply BombieriLang.idealImageSubsetNonunitsValuation logFinrankFinrank
  obtain ⟨hτ, -, -⟩ := logFinrankFinrank L K X Δ.countSize p m finiteIndexInProof_31 submoduleZMod_8 hCountSizeIdentity
  obtain ⟨D, r', u, G, EvalEvalCondition, S, C₁, hD, hu, hG0Impl, injectiveAlgebraMap_26⟩ := hMemSubtype L K X Δ.countSize p m finiteIndexInProof_31 submoduleZMod_8 hCountSizeIdentity
  obtain ⟨rEqZero, hg⟩ := insertDistinct_2 Δ.countSize hCountSizeIdentity
  have hsub : IntermediateField.adjoin L (Set.range finiteIndexInProof_31 ∪ Set.range submoduleZMod_8) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (τ i).2
    · exact (f i).2
  let T₁ : Finset K := Finset.univ.image submoduleZMod_8 ∪ T₀.image (fun a : E => (a : K)) ∪ EvalEvalCondition
  obtain ⟨A₁, hA₁⟩ := iSupConstZero_3 L K (Set.range finiteIndexInProof_31) T₁
  obtain ⟨A₂, hA₂⟩ := iSupConstZero_3 L K (Set.range finiteIndexInProof_31 ∪ Set.range submoduleZMod_8) EvalEvalCondition
  set kf : IntermediateField ℚ L := IntermediateField.adjoin ℚ ((A₁ ∪ A₂ ∪ S : Finset L) : Set L) with hkf
  haveI : CharZero kf := charZero_of_injective_algebraMap (algebraMap ℚ kf).injective
  have hk : (⊤ : IntermediateField ℚ kf).FG :=
    IntermediateField.fg_top_iff.2 (IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_finset _))
  have hIntermediateFieldIdentity_37 : ∀ a ∈ A₁ ∪ A₂ ∪ S, a ∈ kf := fun a ha => IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.2 ha)
  have hrange : ∀ a ∈ A₁ ∪ A₂ ∪ S, a ∈ Set.range (algebraMap kf L) := fun a ha => ⟨⟨a, hIntermediateFieldIdentity_37 a ha⟩, rfl⟩
  have hHrangeIdentity_2 := hA₁ kf fun a ha => hrange a (by simp [ha])
  have hHrangeIdentity := hA₂ kf fun a ha => hrange a (by simp [ha])
  obtain ⟨r, t, ht⟩ := BombieriLang.HwxValNegTheory.existsIsTranscendenceBasis_4 hk
  have hinj : Function.Injective (algebraMap kf L) := (algebraMap kf L).injective
  have hIsAlgebraicIdentity_7 : ∀ a : E, IsAlgebraic (IntermediateField.adjoin L (Set.range finiteIndexInProof_31)) (a : K) :=
    isAlgebraicGt_6 E τ hE hτ
  have hByIdentity_453 : ∀ a ∈ T₁, a ∈ E := by
    intro a ha
    simp only [T₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ha
    rcases ha with (⟨i, rfl⟩ | ⟨b, -, rfl⟩) | ha
    · exact (f i).2
    · exact b.2
    · exact hsub (hG0Impl a ha)
  have hIsAlgebraicIdentity_19 : ∀ a ∈ T₁, IsAlgebraic (IntermediateField.adjoin kf (Set.range finiteIndexInProof_31)) a := fun a ha =>
    (hHrangeIdentity_2 a ha).2 (hIsAlgebraicIdentity_7 ⟨a, hByIdentity_453 a ha⟩)
  let D' : Fin p → Derivation kf K K := fun a => (D a).restrictScalars kf
  let S' : Finset kf := S.subtype (· ∈ kf)
  let imageInProof_22 : Finset K := T₀.image (fun a : E => (a : K)) ∪ EvalEvalCondition
  have hByIdentity_542 : imageInProof_22 ⊆ T₁ := by
    intro a ha
    simp only [imageInProof_22, T₁, Finset.mem_union] at ha ⊢
    tauto
  obtain ⟨G₀', hSubmoduleZMod_15, hSubmoduleZMod_16, hFH⟩ := genIdentityIndMap kf K p m r r' finiteIndexInProof_31 submoduleZMod_8 t D' u S' imageInProof_22 hk ht
    (hτ.restrictScalars hinj) rEqZero (hg.restrictScalars hinj)
    (fun i => hIsAlgebraicIdentity_19 _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
    (fun a i => hD a i)
    (fun b => ⟨(hu b).1, fun i => (hHrangeIdentity _ ((hu b).2 i)).1 (hG0Impl _ ((hu b).2 i))⟩)
    (fun a ha => hIsAlgebraicIdentity_19 a (hByIdentity_542 ha))
  have hIntermediateFieldEqBy_4 : IntermediateField.adjoin kf (Set.range finiteIndexInProof_31 ∪ Set.range submoduleZMod_8) ≤ E.restrictScalars kf := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (τ i).2
    · exact (f i).2
  have hMemSubtype_2 : ∀ a ∈ G₀', a ∈ E := fun a ha =>
    (hSubmoduleZMod_16 a ha).elim (fun h => hByIdentity_453 a (hByIdentity_542 h)) fun h => hIntermediateFieldEqBy_4 h
  refine ⟨r, fun i => (t i : L), G, G₀'.subtype (· ∈ E), ht.1.map' (f := kf.val) Subtype.val_injective,
    fun a ha => Finset.mem_subtype.2 (hSubmoduleZMod_15 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))),
    fun d => ?_⟩
  obtain ⟨C, hC⟩ := hFH C₁ d
  refine ⟨C, fun F _ _ z T hd hdec hLogHeight_8 hq hgood a ha => ?_⟩
  have hz : ∀ a ∈ G₀', a ∈ z.A := fun a ha => hLogHeight_8 ⟨a, hMemSubtype_2 a ha⟩ (Finset.mem_subtype.2 ha)
  have hB : 0 ≤ ∑ c ∈ T, logHeight₁ c := Finset.sum_nonneg fun c _ => zero_le_logHeight₁ c
  have hLogIdentity_10 : ∑ c ∈ S', logHeight₁ (z.val (algebraMap kf K c)) =
      ∑ c ∈ S, logHeight₁ (z.val (algebraMap L K c)) :=
    Finset.sum_subtype_of_mem (fun c => logHeight₁ (z.val (algebraMap L K c))) fun c hc => hIntermediateFieldIdentity_37 c (by simp [hc])
  obtain ⟨a', b', hab⟩ := injectiveAlgebraMap_26 F z T hdec (fun a ha => hz a (hSubmoduleZMod_15 (Finset.mem_union_right _ ha))) hgood
  exact hC F z _ hd hB hz hq ⟨a', b', by rw [hLogIdentity_10]; exact hab⟩ a (Finset.mem_subtype.1 ha)

end Arithmetic.GeneralTypeModels
