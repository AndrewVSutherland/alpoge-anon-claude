import P.CurvesOverFunctionFields.HeightDuality.SuccNsmulSupLeIff

noncomputable section

namespace Arithmetic.ModuliHeights.HeightDuality

open FunctionFieldCurves IntermediateField Module Set
open scoped NNReal Classical

namespace NsmulLeNsmulLeftAddNsmulTheory

variable {F M : Type} [Field F] [Field M] [Algebra F M] (A : Finset M)

theorem up {c c' : ℕ} (h : c ≤ c') : ValuationMvPolynomialCondition F (c • isAlgClosedIsLocalRing id A) ⊆ ValuationMvPolynomialCondition F (c' • isAlgClosedIsLocalRing id A) :=
  ValuationMvPolynomialCondition.mono (nsmul_le_nsmul_left (valueNonneg_73 id A) h)

theorem starRingEndEqPadicAlgCl {z : M} (h : z ∈ Algebra.adjoin F (A : Set M)) : ∃ c : ℕ, z ∈ ValuationMvPolynomialCondition F (c • isAlgClosedIsLocalRing id A) := by
  induction h using Algebra.adjoin_induction with
  | mem a ha => exact ⟨1, by simpa using ValuationMvPolynomialCondition.isAlgClosedIsLocalRing id ha⟩
  | algebraMap c => exact ⟨0, by simpa using ValuationMvPolynomialCondition.const c⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, ha⟩ := ha
    obtain ⟨c', hb⟩ := hb
    exact ⟨c + c', (submoduleInProof_400 F _).add_mem (up A (by omega) ha) (up A (by omega) hb)⟩
  | mul a b _ _ ha hb =>
    obtain ⟨c, ha⟩ := ha
    obtain ⟨c', hb⟩ := hb
    exact ⟨c + c', add_nsmul (isAlgClosedIsLocalRing id A) c c' ▸ ValuationMvPolynomialCondition.mul ha hb⟩

theorem int {z : M} (h : IsIntegral (Algebra.adjoin F (A : Set M)) z) : ∃ c : ℕ, z ∈ ValuationMvPolynomialCondition F (c • isAlgClosedIsLocalRing id A) := by
  obtain ⟨p, hp, h0⟩ := h
  choose c hc using fun i => starRingEndEqPadicAlgCl A (p.coeff i).2
  refine ⟨(Finset.range p.natDegree).sup c, fun v hvImpl => not_lt.1 fun h => ?_⟩
  have h1 : 1 < v z := by exact_mod_cast (Real.one_le_exp (nsmul_nonneg (valueNonneg_73 id A) _ v)).trans_lt h
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul,
    add_eq_zero_iff_eq_neg] at h0
  refine absurd (v.map_sum_lt (g := v z ^ p.natDegree) (by positivity) fun i hi => ?_) (by rw [h0]; simp)
  have h2 : v (p.coeff i) < v z := by exact_mod_cast (up A (Finset.le_sup hi) (hc i) v hvImpl).trans_lt h
  rw [map_mul, map_pow]
  refine (mul_lt_mul_of_pos_right h2 (by positivity)).trans_le ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ h1.le (Finset.mem_range.1 hi)

end NsmulLeNsmulLeftAddNsmulTheory

open NsmulLeNsmulLeftAddNsmulTheory in
theorem effectiveFormMemSetOfEq : LiftConditionLiftCondition_7 := by
  intro F M _ _ _ A B hA
  simp only [EffectiveFormImpl, mem_setOf_eq, ValuationMvPolynomialCondition.sInclusion, id]
  induction B using Finset.induction_on with
  | empty => exact ⟨0, 1, one_ne_zero, by simpa using ValuationMvPolynomialCondition.ackMembership⟩
  | insert b B _ ih =>
    obtain ⟨c, f, pairIdentity, hf, hB⟩ := ih
    obtain ⟨y, y0Impl, hy⟩ := (isAlgebraic_adjoin_iff.1 (hA.1 b)).exists_integral_multiple
    obtain ⟨c₁, h1⟩ := starRingEndEqPadicAlgCl A y.2
    obtain ⟨c₂, h2⟩ := int A hy
    have h3 := up A (c₁.le_add_right c₂) h1
    refine ⟨c + (c₁ + c₂), f * y, mul_ne_zero pairIdentity fun e => y0Impl (Subtype.ext e), ?_⟩
    rw [add_nsmul, Finset.forall_mem_insert, mul_assoc]
    exact ⟨ValuationMvPolynomialCondition.mul hf h3, ValuationMvPolynomialCondition.mul hf (up A (c₂.le_add_left c₁) h2), fun a ha =>
      mul_right_comm f a y ▸ ValuationMvPolynomialCondition.mul (hB a ha) h3⟩

end Arithmetic.ModuliHeights.HeightDuality
