import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp

namespace ExplicitAbelianVarieties.ThetaHeights

namespace NumberFieldLogHeightCondition_9

open NumberField Height

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']

noncomputable abbrev rangeConditionImage (i : L →+* ℂ) : IntermediateField ℚ ℂ := i.toRatAlgHom.fieldRange

theorem algHomMemFieldRangeMem (i : L →+* ℂ) (x : L) : i x ∈ rangeConditionImage i := AlgHom.mem_fieldRange.2 ⟨x, rfl⟩

instance (i : L →+* ℂ) : FiniteDimensional ℚ (rangeConditionImage i) :=
  Module.Finite.of_surjective
    ({ toFun := fun x => ⟨i x, algHomMemFieldRangeMem i x⟩
       map_add' := fun x y => Subtype.ext (map_add i x y)
       map_smul' := fun c x => Subtype.ext (map_rat_smul i c x) } : L →ₗ[ℚ] rangeConditionImage i)
    fun z => by
      obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 z.2
      exact ⟨x, Subtype.ext hx⟩

noncomputable abbrev intermediateFieldInProof_39 (i : L →+* ℂ) (i' : L' →+* ℂ) : IntermediateField ℚ ℂ := rangeConditionImage i ⊔ rangeConditionImage i'

instance (i : L →+* ℂ) (i' : L' →+* ℂ) : NumberField (intermediateFieldInProof_39 i i') := {}

noncomputable def left (i : L →+* ℂ) (i' : L' →+* ℂ) : L →+* intermediateFieldInProof_39 i i' :=
  i.codRestrict (intermediateFieldInProof_39 i i') fun x => le_sup_left (a := rangeConditionImage i) (b := rangeConditionImage i') (algHomMemFieldRangeMem i x)

noncomputable def right (i : L →+* ℂ) (i' : L' →+* ℂ) : L' →+* intermediateFieldInProof_39 i i' :=
  i'.codRestrict (intermediateFieldInProof_39 i i') fun x => le_sup_right (a := rangeConditionImage i) (b := rangeConditionImage i') (algHomMemFieldRangeMem i' x)

theorem existsAlgebraMapRange {ι : Type} (i : L →+* ℂ) (i' : L' →+* ℂ) {v : ι → ℂ} {y : ι → L} {y' : ι → L'}
    (h : IdealSpanCondition i y v) (h' : IdealSpanCondition i' y' v) :
    ∃ μ : intermediateFieldInProof_39 i i', μ ≠ 0 ∧ (fun j => right i i' (y' j)) = μ • fun j => left i i' (y j) := by
  obtain ⟨κ, hκ, rfl⟩ := h
  obtain ⟨κ', hκ', e⟩ := h'
  have key : ∀ j, κ * i (y j) = κ' * i' (y' j) := fun j => congrFun e j
  by_cases hy : ∀ j, y j = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    funext j
    have d : i' (y' j) = 0 := by
      have := key j
      rw [hy j, map_zero, mul_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hκ'
    rw [(map_eq_zero i').1 d, hy j, map_zero, map_zero]
  · simp only [not_forall] at hy
    obtain ⟨j₀, hMulLeAdd⟩ := hy
    have h₀ : i (y j₀) ≠ 0 := (map_ne_zero i).2 hMulLeAdd
    have h₀' : y' j₀ ≠ 0 := by
      intro d
      have := key j₀
      rw [d, map_zero, mul_zero] at this
      exact mul_ne_zero hκ h₀ this
    refine ⟨right i i' (y' j₀) / left i i' (y j₀), div_ne_zero ((map_ne_zero _).2 h₀') ((map_ne_zero _).2 hMulLeAdd),
      funext fun j => Subtype.ext ?_⟩
    show i' (y' j) = i' (y' j₀) / i (y j₀) * i (y j)
    rw [div_mul_eq_mul_div, eq_div_iff h₀]
    refine mul_left_cancel₀ hκ' ?_
    linear_combination (-(i (y j₀))) * key j + i (y j) * key j₀

end NumberFieldLogHeightCondition_9

theorem subalgebraMatrixHeight : NumberFieldLogHeightCondition_9 := by
  intro ι L L' _ _ _ _ _ i i' v y y' h h'
  obtain ⟨μ, hμ, e⟩ := NumberFieldLogHeightCondition_9.existsAlgebraMapRange i i' h h'
  rw [← ComputableAlgebraicNumbers.matrixInProof_38.logHeightIdentity (NumberFieldLogHeightCondition_9.left i i') y, ← ComputableAlgebraicNumbers.matrixInProof_38.logHeightIdentity (NumberFieldLogHeightCondition_9.right i i') y', e,
    Height.logHeight_smul_eq_logHeight _ hμ]

end ExplicitAbelianVarieties.ThetaHeights
