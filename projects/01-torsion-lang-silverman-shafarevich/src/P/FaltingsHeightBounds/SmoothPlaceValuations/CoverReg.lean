module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open Dual
open scoped NNReal ENNReal

variable {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] {g : ℕ}

private theorem finitePlaceLeOne (K : DualDualConeConditionFreeRingData) {s : FieldPointAbsoluteValueStrictData} {v : Valuation F ℝ≥0} {t : ℝ≥0} {ω : ⋀[F]^g Ω[F⁄AlgebraicClosureCarrier]}
    (h : ArithmeticConditionCondition s v ω t) (r : Neron.RegularOn AlgebraicClosureCarrier {y | v y ≤ 1} ω) : t ≤ 1 := by
  obtain ⟨hvImpl, T, ψ, hT, e, rfl⟩ := h
  obtain ⟨n, a, f, ha, e'⟩ := r
  have B := ((K.dualInProof_6 AlgebraicClosureCarrier F g T).2.2 hT.basis).1
  choose χ hχ _ using fun j => B (natDegreeIdentity AlgebraicClosureCarrier (a j) (f j))
  have sum : ω = natDegreeIdentity AlgebraicClosureCarrier (∑ j, χ j) T := by
    rw [e', natDegreeIdentity, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => hχ j
  rw [(B ω).unique e sum]
  exact v.map_sum_le fun j _ => (((K.dualInProof_10 F s v g).2 _ _ ⟨hvImpl, T, χ j, hT, hχ j, rfl⟩).2 _ _ (ha j).2 rfl).trans
    (ha j).1

public theorem coverReg : ArithmeticAbelianHeightsCondition_237 := by
  intro K F _ _ s g φ x
  refine ⟨fun v t => finitePlaceLeOne K, fun ⟨c, 𝒮, c₀, cover, reg⟩ => ?_⟩
  have alg : IsAlgebraic ℤ c⁻¹ := (IsFractionRing.isAlgebraic_iff ℤ ℚ AlgebraicClosureCarrier).2 ((AlgebraicClosure.isAlgebraic ℚ).1 _)
  obtain ⟨n, n₀, hn⟩ := alg.exists_integral_multiple
  refine ⟨n.natAbs, Int.natAbs_pos.2 n₀, fun s' => ?_⟩
  have le : s'.v n.natAbs ≤ s'.v c := by
    have : s'.v (n • c⁻¹) ≤ 1 := (Valuation.integer.integers s'.v).mem_of_integral hn.tower_top
    rw [zsmul_eq_mul, map_mul, map_inv₀, mul_inv_le_iff₀ (pos_iff_ne_zero.2 ((map_ne_zero s'.v).2 c₀)), one_mul] at this
    rcases Int.natAbs_eq n with e | e <;> rw [e] at this <;> simpa using this
  refine (mul_le_mul_left (ENNReal.coe_le_coe.2 le) _).trans ?_
  rw [← (K.dualInProof_22 F F s' g φ x).1 c c₀]
  refine iSup₂_le fun v t => iSup_le fun h => ENNReal.coe_le_one_iff.2 (finitePlaceLeOne K h ?_)
  obtain ⟨S, hS, sub⟩ := cover v.valuationSubring
  obtain ⟨n, a, f, ha, e⟩ := reg S hS
  exact ⟨n, a, f, fun j => ⟨sub _ (ha j).1, fun i => sub _ ((ha j).2 i)⟩, e⟩

end Arithmetic.AbelianHeights.SmoothPlaces
