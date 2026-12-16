import P.ArithmeticMiyaokaYau.SlopeInequalities.DimFinitePlace

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module FunctionFieldCurves NumberField DynamicalSetting
open scoped Classical

theorem finitePlaceLog_4 : ArithmeticCondition_299 := by
  intro L F _ _ _ E _ _ _ P T D R n χ a hn hχ
  set φ : FinitePlace F → ℝ := fun l =>
    (R l : ℝ) * dNotMemAdjoin l + χ * (P.hasDerivAtEqEta l - Real.log (l (n : F))) with hφ
  have isDedekindDomainHeightOneSpectrum_8 := L.mvPolynomialNorm F P
  have differentiableOnEqExp := (L.plain F).2.2.2.2 n hn
  have hRs : (Function.support fun l : FinitePlace F => (R l : ℝ) * dNotMemAdjoin l).Finite := by
    refine R.support.finite_toSet.subset ?_
    intro l hl
    by_contra h
    simp only [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at h
    exact hl (by simp [h])
  have hdiff : (Function.support fun l : FinitePlace F =>
      P.hasDerivAtEqEta l - Real.log (l (n : F))).Finite := by
    refine (isDedekindDomainHeightOneSpectrum_8.1.union differentiableOnEqExp.1).subset ?_
    intro l hl
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hl (by simp [h.1, h.2])
  have hHasFDerivAtEqDifferentiableAt : (Function.support fun l : FinitePlace F =>
      χ * (P.hasDerivAtEqEta l - Real.log (l (n : F)))).Finite :=
    hdiff.subset (Function.support_mul_subset_right _ _)
  have hValueNeZero_30 : (Function.support φ).Finite := by
    refine (hRs.union hHasFDerivAtEqDifferentiableAt).subset ?_
    exact Function.support_add _ _
  obtain ⟨y, hyi, hyf⟩ := (L.plain E).1 T (fun _ => a) (fun v => D.t v * φ (D.fin v))
  refine ⟨y, ?_, hyi, hyf, ?_⟩
  · have hsub : (Function.support fun v => y (T.fin v)) ⊆ D.fin ⁻¹' Function.support φ := by
      intro v hvImpl
      simp only [Function.mem_support, hyf] at hvImpl
      simp only [Set.mem_preimage, Function.mem_support]
      intro h0
      exact hvImpl (by rw [h0, mul_zero])
    exact (hValueNeZero_30.preimage' fun l _ => D.fibre l).subset hsub
  · have hsum : ∑ᶠ l, φ l = R.sum (fun l k => (k : ℝ) * dNotMemAdjoin l) +
        χ * (∑ᶠ l, P.hasDerivAtEqEta l - ∑ᶠ l : FinitePlace F, Real.log (l (n : F))) := by
      rw [hφ, finsum_add_distrib hRs hHasFDerivAtEqDifferentiableAt, ← mul_finsum, finsum_sub_distrib isDedekindDomainHeightOneSpectrum_8.1 differentiableOnEqExp.1]
      congr 1
      rw [finsum_eq_sum_of_support_subset _ (s := R.support) ?_]
      · rfl
      · intro l hl
        by_contra h
        simp only [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at h
        exact hl (by simp [h])
    have hle : ∑ᶠ l, φ l ≤ R.sum (fun l k => (k : ℝ) * dNotMemAdjoin l) +
        χ * (valuationLtOne_5 F + finrank ℚ F * Real.log n) := by
      rw [hsum, differentiableOnEqExp.2]
      have := isDedekindDomainHeightOneSpectrum_8.2
      have : χ * (∑ᶠ l, P.hasDerivAtEqEta l) ≤ χ * valuationLtOne_5 F := mul_le_mul_of_nonneg_left this hχ
      nlinarith
    have hfsImpl := D.sumEqFinrank φ hValueNeZero_30
    have hHcoordEachIdentity : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hSubmoduleIdentity_3 : (0 : ℝ) ≤ finrank ℚ E := by positivity
    have hinf : ∑ v : InfinitePlace E, (v.mult : ℝ) * y (T.inf v) = finrank ℚ E * a := by
      simp only [hyi]
      rw [← Finset.sum_mul]
      exact_mod_cast congrArg (fun k : ℕ => (k : ℝ) * a) InfinitePlace.sum_mult_eq
    have hfin : ∑ᶠ v, y (T.fin v) = finrank ℚ E * (∑ᶠ l, φ l) / finrank ℚ F := by
      rw [eq_div_iff hHcoordEachIdentity.ne', mul_comm, ← hfsImpl]
      simp only [hyf]
    unfold Ext.disjointUnionImpl
    rw [hinf, hfin]
    have key : finrank ℚ E * (∑ᶠ l, φ l) / finrank ℚ F ≤
        finrank ℚ E * ((R.sum (fun l k => (k : ℝ) * dNotMemAdjoin l) + χ * valuationLtOne_5 F) / finrank ℚ F +
          χ * Real.log n) := by
      rw [div_le_iff₀ hHcoordEachIdentity]
      have h2 := mul_le_mul_of_nonneg_left hle hSubmoduleIdentity_3
      have h3 : finrank ℚ E * ((R.sum (fun l k => (k : ℝ) * dNotMemAdjoin l) + χ * valuationLtOne_5 F) /
          finrank ℚ F + χ * Real.log n) * finrank ℚ F = finrank ℚ E *
          (R.sum (fun l k => (k : ℝ) * dNotMemAdjoin l) + χ * (valuationLtOne_5 F + finrank ℚ F * Real.log n)) := by
        field_simp
        ring
      rw [h3]
      exact h2
    nlinarith

end Arithmetic.Parshin.PluricanonicalDegree
