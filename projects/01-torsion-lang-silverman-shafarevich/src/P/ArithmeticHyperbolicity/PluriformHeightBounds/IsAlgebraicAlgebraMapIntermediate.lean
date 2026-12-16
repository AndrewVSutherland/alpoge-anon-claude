import P.ArithmeticHyperbolicity.BirationalValuations.BirationalData

noncomputable section

namespace Arithmetic.BombieriLang

namespace SdiffSubsetSdiffLeftUnionSubsetTheory

variable {k L : Type} [Field k] [Field L] [Algebra k L] {O : ValuationSubring L} {l : L → ℚ}

theorem submoduleSpanMonoLe_4 {A B : Set L} (h : A ⊆ B) : submoduleInProof_205 k O l A ≤ submoduleInProof_205 k O l B :=
  Submodule.span_mono (Set.union_subset_union_left _ (Set.image_mono (Set.sdiff_subset_sdiff_left h)))

theorem existsSubmoduleSpanInduction_2 {A : Set L} {x : Ω[L⁄k] × L} (hx : x ∈ submoduleInProof_205 k O l A) :
    ∃ S : Finset L, (S : Set L) ⊆ A ∧ x ∈ submoduleInProof_205 k O l S := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨z, ⟨hz, hz0Impl⟩, rfl⟩ | ⟨c, hc, rfl⟩
    · exact ⟨{z}, by simpa using hz, Submodule.subset_span (Or.inl ⟨z, ⟨by simp, hz0Impl⟩, rfl⟩)⟩
    · exact ⟨∅, by simp, Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)⟩
  | zero => exact ⟨∅, by simp, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨S, hS, hxS⟩ := hx
    obtain ⟨S', hS', hyS⟩ := hy
    refine ⟨S ∪ S', by simpa using ⟨hS, hS'⟩, add_mem ?_ ?_⟩
    · exact submoduleSpanMonoLe_4 (by simp) hxS
    · exact submoduleSpanMonoLe_4 (by simp) hyS
  | smul a x _ hx =>
    obtain ⟨S, hS, hxS⟩ := hx
    exact ⟨S, hS, Submodule.smul_mem _ a hxS⟩

theorem existsKeyElim {A : Set L} (T : Finset L) (f : L → Ω[L⁄k] × L)
    (h : ∀ z ∈ T, z ≠ 0 → f z ∈ submoduleInProof_205 k O l A) :
    ∃ S : Finset L, (S : Set L) ⊆ A ∧ ∀ z ∈ T, z ≠ 0 → f z ∈ submoduleInProof_205 k O l S := by
  classical
  have key : ∀ z ∈ T, ∃ S : Finset L, (S : Set L) ⊆ A ∧ (z ≠ 0 → f z ∈ submoduleInProof_205 k O l S) := by
    intro z hz
    by_cases hz0Impl : z = 0
    · exact ⟨∅, by simp, fun h => (h hz0Impl).elim⟩
    · obtain ⟨S, hS, hm⟩ := existsSubmoduleSpanInduction_2 (h z hz hz0Impl)
      exact ⟨S, hS, fun _ => hm⟩
  choose! S hS hm using key
  refine ⟨T.biUnion S, ?_, fun z hz hz0Impl => submoduleSpanMonoLe_4 ?_ (hm z hz hz0Impl)⟩
  · intro x hx
    obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.1 hx
    exact hS z hz hxz
  · exact Finset.coe_subset.2 (Finset.subset_biUnion_of_mem S hz)

theorem tensorProductMemAdjoin {E T : Set L} (h0 : (0 : L) ∈ E) {r : (Ω[L⁄k] × L) →ₗ[L] Ω[L⁄k] × L}
    (hr : KaehlerDifferentialCoeffIdentity k O l E T r) {x : Ω[L⁄k] × L} (hx : x ∈ submoduleInProof_205 k O l T) :
    r x ∈ submoduleInProof_205 k O l E := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨z, ⟨hz, hz0Impl⟩, rfl⟩ | ⟨c, hc, rfl⟩
    · exact hr.2 z hz hz0Impl
    · have := hr.1 0 h0 c
      rw [map_zero] at this
      rw [this]
      exact Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul a x _ hx =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ a hx

variable [CharZero k] [IsAlgClosed L]

theorem isAlgebraicMembership (hclosedInProof_4 : ValuationSubringPolynomialCondition_2) (hTr : CharZeroValuationSubringCondition_21) (E : IntermediateField k L)
    (hk : ∀ a : k, algebraMap k L a ∈ O) (hl : ValuationCondition_16 O l) (s : Finset L) :
    ∀ T : Finset L, (∀ z ∈ T, IsAlgebraic (IntermediateField.adjoin k ((E : Set L) ∪ s)) z) →
      ∃ r, KaehlerDifferentialCoeffIdentity k O l E T r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro T hT
    refine ⟨LinearMap.id, fun _ _ _ => rfl, fun z hz hz0Impl => submoduleSpanMonoLe_4 ?_ (hclosedInProof_4 k L O l _ z hk hl hz0Impl (hT z hz))⟩
    have hle : IntermediateField.adjoin k ((E : Set L) ∪ ↑(∅ : Finset L)) ≤ E :=
      IntermediateField.adjoin_le_iff.2 (by simp)
    exact fun x hx => hle hx
  | insert t s ht ih =>
    intro T hT
    set F' := IntermediateField.adjoin k ((E : Set L) ∪ s)
    let E1Impl : IntermediateField k L := (algebraicClosure F' L).restrictScalars k
    have : IsAlgClosed E1Impl := (algebraicClosure.isAlgClosure (F := F') (E := L)).isAlgClosed
    have hConeIdentity_5 : ∀ x ∈ F', x ∈ E1Impl := fun x hx =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : F'))
    have hIntermediateFieldIdentity_29 : ∀ y ∈ E, y ∈ E1Impl := fun y hy => hConeIdentity_5 y (IntermediateField.subset_adjoin k _ (Or.inl hy))
    have hIntermediateFieldIdentity_35 : ∀ y ∈ s, y ∈ E1Impl := fun y hy => hConeIdentity_5 y (IntermediateField.subset_adjoin k _ (Or.inr hy))
    obtain ⟨r1, hTowerTopOfSubalgebraLe_4, hr1⟩ : ∃ r1 : (Ω[L⁄k] × L) →ₗ[L] Ω[L⁄k] × L,
        (∀ y ∈ E1Impl, ∀ c, r1 (KaehlerDifferential.D k L y, c) = (KaehlerDifferential.D k L y, c)) ∧
          ∀ z ∈ T, z ≠ 0 → r1 (coeffIdentity_2 k z, (l z : L)) ∈ submoduleInProof_205 k O l E1Impl := by
      by_cases htF : IsAlgebraic F' t
      · have hMemAlgebraicClosureIffIdentity_2 : t ∈ E1Impl := mem_algebraicClosure_iff.2 htF
        have hle : IntermediateField.adjoin k ((E : Set L) ∪ ↑(insert t s)) ≤ E1Impl := by
          rw [IntermediateField.adjoin_le_iff]
          rintro x (hx | hx)
          · exact hIntermediateFieldIdentity_29 x hx
          · rw [Finset.coe_insert] at hx
            rcases hx with rfl | hx
            · exact hMemAlgebraicClosureIffIdentity_2
            · exact hIntermediateFieldIdentity_35 x hx
        refine ⟨LinearMap.id, fun _ _ _ => rfl, fun z hz hz0Impl => ?_⟩
        exact hclosedInProof_4 k L O l E1Impl z hk hl hz0Impl
          (IsAlgebraic.tower_top_of_subalgebra_le (R := k) (S := L) (B := E1Impl.toSubalgebra) hle (hT z hz))
      · have htrImpl : Transcendental E1Impl t := Transcendental.algebraicClosure htF
        let G : IntermediateField k L := (IntermediateField.adjoin E1Impl {t}).restrictScalars k
        have hTowerTopOfSubalgebraLe : ∀ y ∈ E1Impl, y ∈ G := fun y hy =>
          IntermediateField.algebraMap_mem (IntermediateField.adjoin E1Impl {t}) (⟨y, hy⟩ : E1Impl)
        have hle : IntermediateField.adjoin k ((E : Set L) ∪ ↑(insert t s)) ≤ G := by
          rw [IntermediateField.adjoin_le_iff]
          rintro x (hx | hx)
          · exact hTowerTopOfSubalgebraLe x (hIntermediateFieldIdentity_29 x hx)
          · rw [Finset.coe_insert] at hx
            rcases hx with rfl | hx
            · exact IntermediateField.subset_adjoin E1Impl {x} (Set.mem_singleton x)
            · exact hTowerTopOfSubalgebraLe x (hIntermediateFieldIdentity_35 x hx)
        have hG : ∀ z ∈ T, z ≠ 0 → (coeffIdentity_2 k z, (l z : L)) ∈ submoduleInProof_205 k O l G := fun z hz hz0Impl =>
          hclosedInProof_4 k L O l G z hk hl hz0Impl
            (IsAlgebraic.tower_top_of_subalgebra_le (R := k) (S := L) (B := G.toSubalgebra) hle (hT z hz))
        obtain ⟨S, hSLeSubmoduleCompletion, hS⟩ := existsKeyElim T (fun z => (coeffIdentity_2 k z, (l z : L))) hG
        obtain ⟨r1, hTowerTopOfSubalgebraLe_4, hr1⟩ := hTr k L O l E1Impl t S hk hl htrImpl fun z hz => hSLeSubmoduleCompletion hz
        exact ⟨r1, hTowerTopOfSubalgebraLe_4, fun z hz hz0Impl => tensorProductMemAdjoin (zero_mem E1Impl) ⟨hTowerTopOfSubalgebraLe_4, hr1⟩ (hS z hz hz0Impl)⟩
    obtain ⟨S, hCoeffIdentity_105, hS⟩ := existsKeyElim T (fun z => r1 (coeffIdentity_2 k z, (l z : L))) hr1
    obtain ⟨r2, hMemAlgebraicClosureIff, hr2Impl⟩ := ih S fun z hz => mem_algebraicClosure_iff.1 (hCoeffIdentity_105 hz)
    refine ⟨r2 ∘ₗ r1, fun y hy c => ?_, fun z hz hz0Impl => tensorProductMemAdjoin (zero_mem E) ⟨hMemAlgebraicClosureIff, hr2Impl⟩ (hS z hz hz0Impl)⟩
    rw [LinearMap.comp_apply, hTowerTopOfSubalgebraLe_4 y (hIntermediateFieldIdentity_29 y hy), hMemAlgebraicClosureIff y hy]

end SdiffSubsetSdiffLeftUnionSubsetTheory

open SdiffSubsetSdiffLeftUnionSubsetTheory in
theorem isAlgebraicAlgebraMapIntermediate : ArithmeticCondition_23 := by
  intro hclosedInProof_4 hTr k L _ _ _ _ _ O l E T hk hl
  exact isAlgebraicMembership hclosedInProof_4 hTr E hk hl T T fun z hz =>
    isAlgebraic_algebraMap (⟨z, IntermediateField.subset_adjoin k _ (Or.inr hz)⟩ :
      IntermediateField.adjoin k ((E : Set L) ∪ T))

end Arithmetic.BombieriLang
