module
public import P.EffectiveVojtaInequality.SumProductEstimates.BGtPrimePrimeSetoidData
public import P.EffectiveVojtaInequality.SumProductEstimates.SizeBound
public import P.EffectiveVojtaInequality.SumProductEstimates.IntermediateFieldAdjoin

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Real NumberField IsDedekindDomain Module Arithmetic.V.EffectiveForm Height

private lemma finrankBound_125 {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    (φ : K' →+* K) : finrank ℚ K' ≤ finrank ℚ K :=
  LinearMap.finrank_le_finrank_of_injective (f := φ.toRatAlgHom.toLinearMap) φ.injective

private lemma exceptionalGtAlgebraMap {K K' σ : Type} [Field K] [Field K'] (φ : K' →+* K) (e : ℕ) (t : σ → K')
    (h : Exceptional e t) : Exceptional e (fun i => φ (t i)) := by
  obtain ⟨H, hH, hb, h0⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have := DFunLike.congr_fun (MvPolynomial.comp_aeval t φ.toIntAlgHom) H
  simp only [AlgHom.comp_apply, h0, map_zero] at this
  simpa using this.symm

private lemma affineHeightBound_20 {K : Type} [Field K] [NumberField K] (x : K) : affineHeightImpl (x - 1) ≤ affineHeightImpl x + Real.log 2 := by
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have h := logHeight₁_sub_le x 1
  rw [logHeight₁_one, totalWeight_eq_finrank] at h
  unfold affineHeightImpl
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

theorem elimBoundCons : CorollariesSumProductCondition_2 := by
  intro metricStrictBound G elimBound_4 r k g ε hKLeG hrgImpl hSingleEqBy K _ _ hK S s u T hT hs hu hS hsTImpl logNumberField_3 hexc
  obtain ⟨K', _, _, φ, v, hvImpl, hgen⟩ := intermediateFieldAdjoin_18 K (k + 1) (Fin.cons s u)
  have hv0Impl : φ (v 0) = s := by simpa using hvImpl 0
  have hvs : ∀ j : Fin k, φ (v j.succ) = u j := fun j => by simpa using hvImpl j.succ
  obtain ⟨affineHeightFinsupp, Q, hAddLeS, hzeroImpl, hunit⟩ := sizeBound K K' φ S
  have coeffInProof_54 : finrank ℚ K' ≤ finrank ℚ K := finrankBound_125 φ
  have hs' : v 0 ≠ 0 := fun h => hs (by rw [← hv0Impl, h, map_zero])
  have hu' : ∀ j : Fin k, v j.succ ≠ 0 ∧ v j.succ ≠ 1 := fun j =>
    ⟨fun h => (hu j).1 (by rw [← hvs j, h, map_zero]), fun h => (hu j).2 (by rw [← hvs j, h, map_one])⟩
  have hHdiscIdentity : ¬ Exceptional (G g) (fun o : Option (Fin k) => o.elim (v 0) fun j => v j.succ) := by
    intro h
    apply hexc
    convert exceptionalGtAlgebraMap φ _ _ h using 2 with o
    cases o <;> simp [hv0Impl, hvs]
  have hQ : ∀ p ∉ Q, valuationIdentity p (v 0) = 0 ∧ ∀ j : Fin k, valuationIdentity p (v j.succ) = 0 := fun p hp =>
    ⟨hunit _ hs' (fun q hq => by rw [hv0Impl]; exact (hS q hq).1) p hp,
      fun j => hunit _ (hu' j).1 (fun q hq => by rw [hvs j]; exact (hS q hq).2 j) p hp⟩
  have main := elimBound_4 g k hKLeG K' (coeffInProof_54.trans (hK.trans hrgImpl))
    (v 0) (fun j => v j.succ) hs' hu' hHdiscIdentity Q hQ
  set d' : ℝ := (finrank ℚ K' : ℝ) with finrankInProof_36
  have hd' : 1 ≤ d' := by
    have := finrank_pos (R := ℚ) (M := K')
    rw [finrankInProof_36]; exact_mod_cast this
  have hlh : ∀ x : K', logHeight₁ x = d' * affineHeightImpl x := fun x => by
    unfold affineHeightImpl; rw [← finrankInProof_36]; field_simp
  have logHeightInProof_13 : ∀ j : Fin k, affineHeightImpl (v j.succ) = affineHeightImpl (u j) := fun j => by rw [← affineHeightFinsupp, hvs]
  have hX : 0 ≤ ∑ j, affineHeightImpl (u j) :=
    sum_nonneg fun j _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hsum : ∑ j : Fin k, (logHeight₁ (v j.succ) + 2 * logHeight₁ (v j.succ - 1)) ≤
      d' * (3 * ∑ j, affineHeightImpl (u j) + 2 * k * Real.log 2) := by
    calc ∑ j : Fin k, (logHeight₁ (v j.succ) + 2 * logHeight₁ (v j.succ - 1))
        ≤ ∑ j : Fin k, d' * (3 * affineHeightImpl (u j) + 2 * Real.log 2) := by
          refine sum_le_sum fun j _ => ?_
          rw [hlh, hlh, ← logHeightInProof_13]
          have := affineHeightBound_20 (v j.succ)
          nlinarith
      _ = d' * (3 * ∑ j, affineHeightImpl (u j) + 2 * k * Real.log 2) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum]
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hε' : 3 ≤ ε * g := hSingleEqBy
  have hε : 0 < ε := by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have differentiableOnEqExp : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hLogHeightSucc : (logHeight₁ (v 0) + ∑ j : Fin k, (logHeight₁ (v j.succ) + 2 * logHeight₁ (v j.succ - 1))) /
      ((g : ℝ) + 1) ≤ d' * (T + ε * ∑ j, affineHeightImpl (u j) + 2 * k * Real.log 2) := by
    rw [div_le_iff₀ (by positivity)]
    have h0 : logHeight₁ (v 0) ≤ d' * T := by rw [hlh, ← affineHeightFinsupp, hv0Impl]; nlinarith
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have key : T + 3 * ∑ j, affineHeightImpl (u j) + 2 * k * Real.log 2 ≤
        (T + ε * ∑ j, affineHeightImpl (u j) + 2 * k * Real.log 2) * ((g : ℝ) + 1) := by
      nlinarith [mul_nonneg hT hg0, mul_nonneg (mul_nonneg hk differentiableOnEqExp) hg0, mul_le_mul_of_nonneg_right hε' hX,
        mul_nonneg hε.le hX]
    nlinarith [mul_le_mul_of_nonneg_left key (by linarith : (0 : ℝ) ≤ d')]
  have hdisc : Real.log |(discr K' : ℝ)| ≤ d' * (4 * r ^ 2 * T + 2 * r ^ 2) := by
    refine metricStrictBound r K' (k + 1) v T (coeffInProof_54.trans hK) hT hgen fun j => ?_
    rw [← affineHeightFinsupp, hvImpl j]
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using hsTImpl
    · simpa using logNumberField_3 i
  have helimInProof_2 : (∑ q ∈ S, ∑ j, (max 0 (valuationIdentity q (u j - 1)) : ℝ) * normFinrank q) / finrank ℚ K ≤
      (∑ p ∈ Q, ∑ j : Fin k, (max 0 (valuationIdentity p (v j.succ - 1)) : ℝ) * normFinrank p) / d' := by
    rw [sum_comm, sum_div, sum_comm, sum_div]
    refine sum_le_sum fun j _ => ?_
    have := hzeroImpl (v j.succ - 1)
    rwa [map_sub, map_one, hvs] at this
  have hQ' : ∑ p ∈ Q, normFinrank p ≤ (∑ q ∈ S, normFinrank q) * d' := by
    rwa [div_le_iff₀ (by linarith)] at hAddLeS
  have hG : (G g : ℝ) ≤ G g * d' := le_mul_of_one_le_right (Nat.cast_nonneg _) hd'
  refine helimInProof_2.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have hk2Impl : d' * (2 * k * Real.log 2) ≤ d' * (2 * k) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  linarith [main, hLogHeightSucc, hdisc, hk2Impl, hQ', hG]

end Corollaries.SumProduct.ExplicitConstantsForm
