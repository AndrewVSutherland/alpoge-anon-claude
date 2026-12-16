module
public import P.SerreUniformityBounds.MultiplicityEstimates.CorollariesCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.ToAffinePointTheory

open Polynomial Module

namespace IntermediateFieldAlgebraicCondition_5

theorem mLeFiniteDimensional (M : IntermediateField ℚ AlgebraicImpl) [FiniteDimensional ℚ M]
    (g : AlgebraicImpl[X]) (hg : g ≠ 0) (hc : ∀ i, g.coeff i ∈ M) (r : AlgebraicImpl) (hr : g.IsRoot r) :
    ∃ M' : IntermediateField ℚ AlgebraicImpl, M ≤ M' ∧ FiniteDimensional ℚ M' ∧
      finrank ℚ M' ≤ g.natDegree * finrank ℚ M ∧ r ∈ M' := by
  obtain ⟨g', hg'⟩ : g ∈ Polynomial.lifts (algebraMap M AlgebraicImpl) :=
    (Polynomial.lifts_iff_coeff_lifts g).2 fun n => ⟨⟨g.coeff n, hc n⟩, rfl⟩
  have hmapImpl : map (algebraMap M AlgebraicImpl) g' = g := hg'
  have hdegImpl : g'.natDegree = g.natDegree := by
    rw [← hmapImpl, natDegree_map_eq_of_injective (algebraMap M AlgebraicImpl).injective]
  have hHgIdentity : g' ≠ 0 := by rintro rfl; exact hg (by simp [← hmapImpl])
  have oneLeExpExp : aeval r g' = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hmapImpl]; exact hr
  have hint : IsIntegral M r := (show IsAlgebraic M r from ⟨g', hHgIdentity, oneLeExpExp⟩).isIntegral
  set E := IntermediateField.adjoin M ({r} : Set AlgebraicImpl) with hE
  have hFiniteDimensionalEqIntermediate_2 : FiniteDimensional M E := IntermediateField.adjoin.finiteDimensional hint
  have hfin : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ M E
  refine ⟨E.restrictScalars ℚ, fun x hx => ?_, hfin, ?_, ?_⟩
  · rw [IntermediateField.mem_restrictScalars]
    exact E.algebraMap_mem ⟨x, hx⟩
  · have transcendentalAlgebraMap_9 : Module.Free M E := Module.Free.of_divisionRing M E
    have hmul : finrank ℚ M * finrank M E = finrank ℚ E := Module.finrank_mul_finrank ℚ M E
    have hle : finrank M E ≤ g.natDegree := by
      rw [hE, IntermediateField.adjoin.finrank hint, ← hdegImpl]
      exact natDegree_le_of_dvd (minpoly.dvd M r oneLeExpExp) hHgIdentity
    calc finrank ℚ (E.restrictScalars ℚ) = finrank ℚ E := rfl
      _ = finrank ℚ M * finrank M E := hmul.symm
      _ ≤ g.natDegree * finrank ℚ M := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hle
  · exact IntermediateField.mem_adjoin_simple_self M r

theorem rMembership_10 (n : ℕ) : ∀ (M : IntermediateField ℚ AlgebraicImpl) [FiniteDimensional ℚ M]
    (f : AlgebraicImpl[X]), f ≠ 0 → f.natDegree ≤ n → (∀ i, f.coeff i ∈ M) →
    ∃ M' : IntermediateField ℚ AlgebraicImpl, M ≤ M' ∧ FiniteDimensional ℚ M' ∧
      finrank ℚ M' ≤ n.factorial * finrank ℚ M ∧ ∀ r, f.IsRoot r → r ∈ M' := by
  induction n with
  | zero =>
    intro M _ f hf hn _
    refine ⟨M, le_rfl, inferInstance, by simp, fun r hr => ?_⟩
    rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hn)] at hr hf
    exact absurd (by simpa using hr) (by simpa using hf)
  | succ n ih =>
    intro M _ f hf hn hc
    by_cases oneLeExpExp : ∃ r, f.IsRoot r
    · obtain ⟨r, hr⟩ := oneLeExpExp
      obtain ⟨M₁, hM₁, hSupportEqBy, hNatDegreeIdentity_5, hr₁⟩ := mLeFiniteDimensional M f hf hc r hr
      set q := f /ₘ (X - C r) with hq
      have hfq : (X - C r) * q = f := mul_divByMonic_eq_iff_isRoot.2 hr
      have hq0Impl : q ≠ 0 := by rintro h; rw [h, mul_zero] at hfq; exact hf hfq.symm
      have hPolynomialIntegral : q.natDegree ≤ n := by
        rw [hq, natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C]; omega
      have hqc : ∀ i, q.coeff i ∈ M₁ := fun i => by
        rw [hq, coeff_divByMonic_X_sub_C]
        exact sum_mem fun j _ => mul_mem (pow_mem hr₁ _) (hM₁ (hc j))
      obtain ⟨M₂, hM₂, hSMembershipIdentity, hTotalDegreeIdentity_2, hIsRoot_2⟩ := ih M₁ q hq0Impl hPolynomialIntegral hqc
      refine ⟨M₂, hM₁.trans hM₂, hSMembershipIdentity, ?_, fun s hs => ?_⟩
      · calc finrank ℚ M₂ ≤ n.factorial * finrank ℚ M₁ := hTotalDegreeIdentity_2
          _ ≤ n.factorial * ((n + 1) * finrank ℚ M) :=
            Nat.mul_le_mul_left _ (hNatDegreeIdentity_5.trans (Nat.mul_le_mul_right _ hn))
          _ = (n + 1).factorial * finrank ℚ M := by rw [Nat.factorial_succ]; ring
      · rw [← hfq, IsRoot, eval_mul, mul_eq_zero, eval_sub, eval_X, eval_C, sub_eq_zero] at hs
        rcases hs with rfl | hs
        · exact hM₂ hr₁
        · exact hIsRoot_2 s hs
    · push Not at oneLeExpExp
      exact ⟨M, le_rfl, inferInstance,
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _), fun r hr => absurd hr (oneLeExpExp r)⟩

end IntermediateFieldAlgebraicCondition_5

open IntermediateFieldAlgebraicCondition_5 in
theorem algebraicXPowSubCNeZero : IntermediateFieldAlgebraicCondition_5 := by
  intro K δ f _ hδ hf hdegImpl hc
  have hg : (X ^ 12 - C (δ ^ 12) : AlgebraicImpl[X]) ≠ 0 := X_pow_sub_C_ne_zero (by norm_num) _
  have hgcImpl : ∀ i, (X ^ 12 - C (δ ^ 12) : AlgebraicImpl[X]).coeff i ∈ K := fun i => by
    rw [coeff_sub, coeff_X_pow, coeff_C]
    split_ifs <;> simp [hδ, sub_mem, one_mem, zero_mem]
  have hgr : (X ^ 12 - C (δ ^ 12) : AlgebraicImpl[X]).IsRoot δ := by simp
  obtain ⟨K₁, hK₁, hSupportEqBy, hNatDegreeIdentity_5, hδ₁⟩ := mLeFiniteDimensional K _ hg hgcImpl δ hgr
  rw [natDegree_X_pow_sub_C] at hNatDegreeIdentity_5
  obtain ⟨L, hL, hNeTopOfLeNeTopIdentity, hAlgebraMapEqBy_2, hroots⟩ := rMembership_10 3 K₁ f hf hdegImpl fun i => hK₁ (hc i)
  refine ⟨L, hK₁.trans hL, hNeTopOfLeNeTopIdentity, ?_, hL hδ₁, hroots⟩
  calc finrank ℚ L ≤ Nat.factorial 3 * finrank ℚ K₁ := hAlgebraMapEqBy_2
    _ ≤ 6 * (12 * finrank ℚ K) := Nat.mul_le_mul (by decide) hNatDegreeIdentity_5
    _ = 72 * finrank ℚ K := by ring

end Corollaries.EllipticTranscendence.ToAffinePointTheory
