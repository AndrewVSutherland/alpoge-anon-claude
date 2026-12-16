module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.SubfieldCondition

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces.SubfieldAlgebraMapCondition
open Dual Polynomial
open scoped NNReal

private theorem powIdentity_497 {x r : ℝ≥0} {a b : ℤ} {i j : ℕ} (hx : x ≠ 0) (hr : r ≠ 0)
    (h : x ^ a * r ^ i = x ^ b * r ^ j) (hij : i < j) : r ^ (j - i) = x ^ (a - b) := by
  have hj : r ^ j = r ^ i * r ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij.le]
  rw [hj, mul_left_comm, mul_comm (x ^ a)] at h
  have h' := mul_left_cancel₀ (pow_ne_zero i hr) h
  rw [zpow_sub₀ hx, eq_div_iff (zpow_ne_zero b hx), mul_comm, h']

private theorem natDegreeEqZMod (s : FieldPointAbsoluteValueStrictData) (L : Subfield AlgebraicClosureCarrier) (π : AlgebraicClosureCarrier) (hlev : CharZeroCondition_2 s s.v L π)
    (E : IntermediateField L AlgebraicClosureCarrier) [FiniteDimensional L E] {y : AlgebraicClosureCarrier} (hy : y ∈ E) (hy0 : y ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Module.finrank L E ∧ ∃ m : ℤ, s.v y ^ k = s.v π ^ m := by
  classical
  unfold CharZeroCondition_2 at hlev
  obtain ⟨-, hValueNeZero, -, hvalImpl⟩ := hlev
  have hValuationEqZeroLtIff_4 : s.v π ≠ 0 := (Valuation.ne_zero_iff _).2 hValueNeZero
  have hvy : s.v y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  let y' : E := ⟨y, hy⟩
  have hint : IsIntegral L y' := IsIntegral.of_finite L y'
  have hmonic : (minpoly L y').Monic := minpoly.monic hint
  have hdegImpl : (minpoly L y').natDegree ≤ Module.finrank L E := minpoly.natDegree_le y'
  set p := minpoly L y' with hp
  set D := p.natDegree with hD
  set a : ℕ → AlgebraicClosureCarrier := fun i => algebraMap L AlgebraicClosureCarrier (p.coeff i) * y ^ i with ha
  have oneLeExpExp : ∑ i ∈ Finset.range (D + 1), a i = 0 := by
    have h0 : aeval y' p = 0 := minpoly.aeval L y'
    have h1 : aeval (E.val y') p = 0 := by rw [aeval_algHom_apply, h0, map_zero]
    rw [aeval_eq_sum_range] at h1
    simpa [a, Algebra.smul_def] using h1
  have hcoeff : ∀ i, p.coeff i ≠ 0 → ∃ m : ℤ, s.v (algebraMap L AlgebraicClosureCarrier (p.coeff i)) = s.v π ^ m := fun i hi =>
    hvalImpl _ (p.coeff i).2 (by simpa using hi)
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (D + 1)) (fun i => s.v (a i)) ⟨D, by simp⟩
  have hlead : p.coeff D = 1 := hmonic.coeff_natDegree
  have htop : s.v (a D) ≠ 0 := by simp [a, hlead, hy0]
  have hj0 : s.v (a j) ≠ 0 := fun h => htop (le_antisymm (h ▸ hmax D (by simp)) zero_le')
  obtain ⟨i, hi, hij, heq⟩ : ∃ i ∈ Finset.range (D + 1), i ≠ j ∧ s.v (a i) = s.v (a j) := by
    by_contra hNeInProof
    push_neg at hNeInProof
    have hlt : ∀ i ∈ Finset.range (D + 1) \ {j}, s.v (a i) < s.v (a j) := by
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      exact lt_of_le_of_ne (hmax i hi.1) (hNeInProof i hi.1 hi.2)
    have := Valuation.map_sum_eq_of_lt s.v hj hlt
    rw [oneLeExpExp, map_zero] at this
    exact hj0 this.symm
  have hci : p.coeff i ≠ 0 := fun h => hj0 (by rw [← heq]; simp [a, h])
  have hcj : p.coeff j ≠ 0 := fun h => hj0 (by simp [a, h])
  obtain ⟨auxTerm, hmi⟩ := hcoeff i hci
  obtain ⟨measurableGtMvPolynomial, hmjImpl⟩ := hcoeff j hcj
  have heq' : s.v π ^ auxTerm * s.v y ^ i = s.v π ^ measurableGtMvPolynomial * s.v y ^ j := by
    simpa [a, map_mul, map_pow, hmi, hmjImpl] using heq
  have hiDImpl : i ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hLtSuccIffIdentity_3 : j ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨j - i, by omega, by omega, auxTerm - measurableGtMvPolynomial, powIdentity_497 hValuationEqZeroLtIff_4 hvy heq' h⟩
  · exact ⟨i - j, by omega, by omega, measurableGtMvPolynomial - auxTerm, powIdentity_497 hValuationEqZeroLtIff_4 hvy heq'.symm h⟩

public theorem subfieldCondition_4 : SubfieldCondition_4 := by
  intro s L π C hlev
  classical
  let E := IntermediateField.adjoin L (C : Set AlgebraicClosureCarrier)
  haveI : FiniteDimensional L E := IntermediateField.finiteDimensional_adjoin fun c _ =>
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).isIntegral).tower_top
  set N := (Module.finrank L E).factorial with hXIdentity_2
  have hN : N ≠ 0 := Nat.factorial_ne_zero _
  have hpowN : ∀ y ∈ E, y ≠ 0 → ∃ m : ℤ, s.v y ^ N = s.v π ^ m := by
    intro y hy hy0
    obtain ⟨k, hk0Impl, factorialInProof_2, m, hm⟩ := natDegreeEqZMod s L π hlev E hy hy0
    obtain ⟨l, hl⟩ := Nat.dvd_factorial hk0Impl factorialInProof_2
    exact ⟨m * l, by rw [hXIdentity_2, hl, pow_mul, hm, zpow_mul, zpow_natCast]⟩
  unfold CharZeroCondition_2 at hlev
  obtain ⟨hSpanEqBy, hValueNeZero, primrecSuccPolynomial, -⟩ := hlev
  have hValuationEqZeroLtIff_4 : s.v π ≠ 0 := (Valuation.ne_zero_iff _).2 hValueNeZero
  let H : AddSubgroup ℤ :=
    { carrier := {m | ∃ y ∈ E, y ≠ 0 ∧ s.v y ^ N = s.v π ^ m}
      add_mem' := fun ⟨y, hy, hy0, hymImpl⟩ ⟨z, hz, hz0Impl, hzmImpl⟩ => ⟨y * z, mul_mem hy hz, mul_ne_zero hy0 hz0Impl,
        by rw [map_mul, mul_pow, hymImpl, hzmImpl, zpow_add₀ hValuationEqZeroLtIff_4]⟩
      zero_mem' := ⟨1, one_mem _, one_ne_zero, by simp⟩
      neg_mem' := fun ⟨y, hy, hy0, hymImpl⟩ => ⟨y⁻¹, inv_mem hy, inv_ne_zero hy0,
        by rw [map_inv₀, inv_pow, hymImpl, zpow_neg]⟩ }
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic H
  have hNsubH : (N : ℤ) ∈ H := ⟨π, E.algebraMap_mem ⟨π, hSpanEqBy⟩, hValueNeZero, by rw [zpow_natCast]⟩
  have hdvd : ∀ m ∈ H, a ∣ m := by
    intro m hm
    rw [ha, AddSubgroup.mem_closure_singleton] at hm
    obtain ⟨n, rfl⟩ := hm
    exact ⟨n, by rw [smul_eq_mul, mul_comm]⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hN (by exact_mod_cast zero_dvd_iff.1 (hdvd _ hNsubH))
  obtain ⟨y₀, hy₀, hReplicate, hHeq_5⟩ : ∃ y ∈ E, y ≠ 0 ∧ s.v y ^ N = s.v π ^ a := by
    have : a ∈ H := by rw [ha]; exact AddSubgroup.subset_closure rfl
    exact this
  obtain ⟨y₁, e, hy₁, hHeq_3, hHeq_2, he0, hAddValuation_9⟩ : ∃ (y₁ : AlgebraicClosureCarrier) (e : ℤ), y₁ ∈ E ∧ y₁ ≠ 0 ∧
      s.v y₁ ^ N = s.v π ^ e ∧ 0 < e ∧ ∀ m ∈ H, e ∣ m := by
    rcases lt_or_gt_of_ne ha0 with h | h
    · exact ⟨y₀⁻¹, -a, inv_mem hy₀, inv_ne_zero hReplicate, by rw [map_inv₀, inv_pow, hHeq_5, zpow_neg], by omega,
        fun m hm => neg_dvd.2 (hdvd m hm)⟩
    · exact ⟨y₀, a, hy₀, hReplicate, hHeq_5, h, hdvd⟩
  have hByIdentity_418 : s.v y₁ < 1 := by
    by_contra hgeImpl
    push_neg at hgeImpl
    have h1 : 1 ≤ s.v y₁ ^ N := one_le_pow₀ hgeImpl
    rw [hHeq_2, ← Int.toNat_of_nonneg he0.le, zpow_natCast] at h1
    exact absurd h1 (not_le.2 (pow_lt_one₀ zero_le' primrecSuccPolynomial (by omega)))
  refine ⟨E.toSubfield, y₁, fun c hc => E.algebraMap_mem ⟨c, hc⟩,
    fun c hc => IntermediateField.subset_adjoin L (C : Set AlgebraicClosureCarrier) hc, ?_⟩
  unfold CharZeroCondition_2
  refine ⟨hy₁, hHeq_3, hByIdentity_418, fun y hy hy0 => ?_⟩
  obtain ⟨m, hm⟩ := hpowN y hy hy0
  obtain ⟨q, rfl⟩ := hAddValuation_9 m ⟨y, hy, hy0, hm⟩
  refine ⟨q, (pow_left_inj₀ zero_le' zero_le' hN).1 ?_⟩
  rw [hm, zpow_mul, ← hHeq_2, ← zpow_natCast, ← zpow_natCast (s.v y₁ ^ q), ← zpow_mul, ← zpow_mul, mul_comm]

end Arithmetic.AbelianHeights.SmoothPlaces.SubfieldAlgebraMapCondition
