import P.ArithmeticHyperbolicity.BirationalValuations.BirationalData

namespace Arithmetic.BombieriLang.ZeroLtIffInvLeOneTheory

private noncomputable def valueGroupInProof_2 {L : Type} [Field L] (valuationSubringInProof_118 : ValuationSubring L) (y : L) :
    (valuationSubringInProof_118.ValueGroup)ˣ := by
  classical
  exact if hy : y = 0 then 1 else Units.mk0 (valuationSubringInProof_118.valuation y) ((map_ne_zero _).mpr hy)

private lemma valueGroupEqValuation_5 {L : Type} [Field L] (valuationSubringInProof_118 : ValuationSubring L) {y : L} (hy : y ≠ 0) :
    (valueGroupInProof_2 valuationSubringInProof_118 y : valuationSubringInProof_118.ValueGroup) = valuationSubringInProof_118.valuation y := by
  simp [valueGroupInProof_2, hy]

theorem valuationDistinct_5 {L : Type} [Field L] (valuationSubringInProof_118 : ValuationSubring L) {x : L} (hx : x ≠ 0)
    (hvImpl : valuationSubringInProof_118.valuation x ≠ 1) : ∃ l : L → ℚ, ValuationCondition_16 valuationSubringInProof_118 l ∧ l x ≠ 0 := by
  let g : Additive (valuationSubringInProof_118.ValueGroup)ˣ := Additive.ofMul (valueGroupInProof_2 valuationSubringInProof_118 x)
  have hi : Function.Injective (zmultiplesHom _ g) := by
    refine (injective_iff_map_eq_zero _).mpr fun n hn => ?_
    have h1 : (valueGroupInProof_2 valuationSubringInProof_118 x) ^ n = 1 := congrArg Additive.toMul hn
    have h2 : (valuationSubringInProof_118.valuation x) ^ n = 1 := by
      rw [← valueGroupEqValuation_5 valuationSubringInProof_118 hx, ← Units.val_zpow_eq_zpow_val, h1, Units.val_one]
    exact (zpow_eq_one_iff_right₀ zero_le hvImpl).mp h2
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom _ hi
    (Int.castAddHom ℚ)
  refine ⟨fun y => f (Additive.ofMul (valueGroupInProof_2 valuationSubringInProof_118 y)), ⟨fun y z hy hz => ?_, fun y hy => ?_⟩, ?_⟩
  · have : valueGroupInProof_2 valuationSubringInProof_118 (y * z) = valueGroupInProof_2 valuationSubringInProof_118 y * valueGroupInProof_2 valuationSubringInProof_118 z := by
      ext
      simp [valueGroupEqValuation_5 valuationSubringInProof_118 (mul_ne_zero hy hz), valueGroupEqValuation_5 valuationSubringInProof_118 hy, valueGroupEqValuation_5 valuationSubringInProof_118 hz]
    simp only [this, ofMul_mul, map_add]
  · have : valueGroupInProof_2 valuationSubringInProof_118 y = 1 := by
      by_cases hy0 : y = 0
      · simp [valueGroupInProof_2, hy0]
      · ext
        simp [valueGroupEqValuation_5 valuationSubringInProof_118 hy0, hy]
    simp [this]
  · have := DFunLike.congr_fun hf 1
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, zmultiplesHom_apply, one_smul,
      Int.coe_castAddHom, Int.cast_one] at this
    simp [g, this]

theorem algebraMapDistinct {K L : Type} [Field K] [Field L] [Algebra K L] (O : ValuationSubring K) :
    ∃ valuationSubringInProof_118 : ValuationSubring L, ∀ x : K, algebraMap K L x ∈ valuationSubringInProof_118 ↔ x ∈ O := by
  obtain ⟨B, hle, hloc⟩ := (O.toLocalSubring.map (algebraMap K L)).exists_le_valuationSubring
  refine ⟨B, fun x => ⟨fun hx => ?_, fun hx => hle ⟨x, hx, rfl⟩⟩⟩
  by_contra hxO
  have hx0 : x ≠ 0 := by rintro rfl; exact hxO O.zero_mem
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hxO
  let y : (O.toLocalSubring.map (algebraMap K L)).toSubring :=
    ⟨algebraMap K L x⁻¹, ⟨x⁻¹, hinv, rfl⟩⟩
  have hy : IsUnit (Subring.inclusion hle y) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap K L x, hx⟩, Subtype.ext ?_⟩
    change algebraMap K L x⁻¹ * algebraMap K L x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  obtain ⟨⟨z, w, hw, rfl⟩, hz⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit y hy)
  have : algebraMap K L x⁻¹ * algebraMap K L w = 1 := congrArg Subtype.val hz
  rw [← map_mul, ← map_one (algebraMap K L), (algebraMap K L).injective.eq_iff,
    inv_mul_eq_iff_eq_mul₀ hx0, mul_one] at this
  exact hxO (this ▸ hw)

end Arithmetic.BombieriLang.ZeroLtIffInvLeOneTheory
