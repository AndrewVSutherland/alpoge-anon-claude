import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

namespace Arithmetic.FunctionFieldCurves

open IntermediateField
open scoped NNReal

namespace LogEqZeroNatAbsNegTheory

theorem existsSubmoduleSnoc {ι : Type} (S : Finset ι) (o₁ o₂ : ι → ℤ)
    (h : ∀ i ∈ S, o₁ i ≠ 0 ∨ o₂ i ≠ 0) : ∃ n : ℕ, ∀ i ∈ S, o₁ i + n * o₂ i ≠ 0 := by
  refine ⟨1 + ∑ j ∈ S, (o₁ j).natAbs, fun i hi he => ?_⟩
  have hle : (o₁ i).natAbs ≤ ∑ j ∈ S, (o₁ j).natAbs :=
    Finset.single_le_sum (f := fun j => (o₁ j).natAbs) (fun j _ => Nat.zero_le _) hi
  by_cases h2 : o₂ i = 0
  · rw [h2, mul_zero, add_zero] at he
    exact (h i hi).elim (· he) (· h2)
  · have h1 : o₁ i = -((1 + ∑ j ∈ S, (o₁ j).natAbs : ℕ) * o₂ i) := eq_neg_of_add_eq_zero_left he
    have habs : (o₁ i).natAbs = (1 + ∑ j ∈ S, (o₁ j).natAbs) * (o₂ i).natAbs := by
      rw [h1, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
    have hpos : 1 ≤ (o₂ i).natAbs := Int.natAbs_pos.mpr h2
    have hm := Nat.mul_le_mul_left (1 + ∑ j ∈ S, (o₁ j).natAbs) hpos
    rw [mul_one] at hm
    omega

theorem xEqOne_9 {x : ℝ≥0} (hx : x ≠ 0) (h : logLeNatAbs x = 0) : x = 1 := by
  have hl : Real.log x = 0 := by simpa [logLeNatAbs] using h
  rcases Real.log_eq_zero.mp hl with h0 | h1 | hm
  · exact absurd (by exact_mod_cast h0) hx
  · exact_mod_cast h1
  · have := x.coe_nonneg
    linarith

end LogEqZeroNatAbsNegTheory

theorem subty : PlaceConditionCondition_24 := by
  intro c hL hR hU L Ω _ _ _ t hb p q ⟨a₁, ha₁, hp⟩ ⟨a₂, ha₂, hq⟩
  classical
  obtain ⟨N, -, hs, -⟩ := hL L Ω t hb GenElimCondition.numberFieldEqOne {a₁, a₂}
  obtain ⟨hInjBound, π, -, -, hordImpl⟩ := hR L Ω t hb N
  let x₁ : N.1 := ⟨a₁, hs a₁ (by simp)⟩
  let x₂ : N.1 := ⟨a₂, hs a₂ (by simp)⟩
  have hx₁ : x₁ ≠ 0 := fun h => ha₁ (congrArg Subtype.val h)
  have hx₂ : x₂ ≠ 0 := fun h => ha₂ (congrArg Subtype.val h)
  have hZImpl := (c.ratFunc_4 L N.1 x₁ hx₁).union (c.ratFunc_4 L N.1 x₂ hx₂)
  obtain ⟨n, hn⟩ := LogEqZeroNatAbsNegTheory.existsSubmoduleSnoc hZImpl.toFinset (fun P => P.valuationIdentity x₁) (fun P => P.valuationIdentity x₂)
    fun P hP => by simpa using hP
  refine ⟨a₁ * a₂ ^ n, mul_ne_zero ha₁ (pow_ne_zero _ ha₂), fun b hb1 => ?_⟩
  have hu : 0 < b.mvPolynomialIdentity N := (hU L Ω t hb N b).1
  have e₁ : logLeNatAbs (b.1 a₁) = (π b).valuationIdentity x₁ * b.mvPolynomialIdentity N := hordImpl b x₁
  have e₂ : logLeNatAbs (b.1 a₂) = (π b).valuationIdentity x₂ * b.mvPolynomialIdentity N := hordImpl b x₂
  have v₁ : b.1 a₁ ≠ 0 := (Valuation.ne_zero_iff _).mpr ha₁
  have v₂ : b.1 a₂ ≠ 0 := (Valuation.ne_zero_iff _).mpr ha₂
  have e : logLeNatAbs (b.1 (a₁ * a₂ ^ n)) = logLeNatAbs (b.1 a₁) + n * logLeNatAbs (b.1 a₂) := by
    rw [map_mul, map_pow, mulBoundInProof_5 v₁ (pow_ne_zero _ v₂), subEqCard_2]
  rw [hb1, valueEqZero_15, e₁, e₂] at e
  have hr : (((π b).valuationIdentity x₁ + n * (π b).valuationIdentity x₂ : ℤ) : ℝ) * b.mvPolynomialIdentity N = 0 := by
    push_cast
    linear_combination -e
  have hsum : (π b).valuationIdentity x₁ + n * (π b).valuationIdentity x₂ = 0 := by
    exact_mod_cast (mul_eq_zero.mp hr).resolve_right hu.ne'
  have hP : π b ∉ hZImpl.toFinset := fun hP => hn _ hP hsum
  simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hP
  have l₁ : logLeNatAbs (b.1 a₁) = 0 := by rw [e₁, hP.1]; simp
  have l₂ : logLeNatAbs (b.1 a₂) = 0 := by rw [e₂, hP.2]; simp
  exact ⟨hp b (LogEqZeroNatAbsNegTheory.xEqOne_9 v₁ l₁), hq b (LogEqZeroNatAbsNegTheory.xEqOne_9 v₂ l₂)⟩

end Arithmetic.FunctionFieldCurves
