import P.MilnorWoodMethod.RotationNumberBounds.LevelBoundValuationIdentityOrderData

noncomputable section

open Set Filter Topology Metric

namespace Arithmetic.MilnorWood.CoeffCondition
private lemma existsLogAnalyticOrderNatAt {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hNeInProof : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s ≠ 0) : ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      |Real.log (‖f s‖ ^ 2) - (analyticOrderNatAt f 0 : ℝ) * Real.log (‖s‖ ^ 2)| ≤ B := by
  have htop : analyticOrderAt f 0 ≠ ⊤ := by
    intro h
    obtain ⟨s, hs0, hs⟩ := ((analyticOrderAt_eq_top.1 h).filter_mono nhdsWithin_le_nhds |>.and hNeInProof).exists
    exact hs hs0
  obtain ⟨g, hg, hg0, hfg⟩ := (hf.analyticOrderNatAt_eq_iff htop).1 rfl
  have hcont : ContinuousAt (fun s => Real.log (‖g s‖ ^ 2)) 0 :=
    (hg.continuousAt.norm.pow 2).log (pow_ne_zero 2 (norm_ne_zero_iff.2 hg0))
  have h1 := Metric.tendsto_nhds.1 hcont.tendsto 1 one_pos
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), g s ≠ 0 := hg.continuousAt.eventually_ne hg0
  refine ⟨|Real.log (‖g 0‖ ^ 2)| + 1, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (h1.and (h2.and hfg)), self_mem_nhdsWithin] with s ⟨hs1, hs2Impl, hEquivIdentity⟩ hs0
  have hs0Impl : s ≠ 0 := hs0
  have hnorm : ‖f s‖ ^ 2 = (‖s‖ ^ 2) ^ analyticOrderNatAt f 0 * ‖g s‖ ^ 2 := by
    rw [hEquivIdentity, sub_zero, smul_eq_mul, norm_mul, norm_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2]
  rw [hnorm, Real.log_mul (pow_ne_zero _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hs0Impl)))
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hs2Impl)), Real.log_pow, add_sub_cancel_left]
  rw [Real.dist_eq] at hs1
  have := abs_sub_abs_le_abs_sub (Real.log (‖g s‖ ^ 2)) (Real.log (‖g 0‖ ^ 2))
  linarith

theorem bGtAnalyticAt : ModelConditionCondition_85 := by
  intro bGt orderInProof n X _ U T θ a ζ hU hT hθ hζ
  obtain ⟨baseChangeInProof_6, -, hAnalyticOrderNatAt_4, hAlgebraMapEqAeval_4, hAlgebraMapEqAeval_7⟩ := hT
  obtain ⟨hVs, -, ⟨h, -, mvPowerSeriesPderiv, -⟩, hmodImpl, -⟩ := baseChangeInProof_6
  obtain ⟨hQQ, -, hAnalyticOrderNatAt_3⟩ := hζ
  have hCircleIdentity : ∀ i, AnalyticAt ℂ (fun s => ζ s i) 0 := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt _ |>.comp hQQ
  have hXInProof : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt ζ s := hQQ.eventually_analyticAt.mono fun s hs => hs.continuousAt
  have hByIdentity_362 : T.V.PowerSeriesCoeffCondition (T.ι ∘ ζ) := by
    refine ⟨?_, fun i => ?_⟩
    · filter_upwards [hAnalyticOrderNatAt_3, nhdsWithin_le_nhds hXInProof] with s hs hscImpl
      exact ⟨(hAlgebraMapEqAeval_4.continuousAt (hAnalyticOrderNatAt_4.mem_nhds hs)).comp hscImpl, (hAlgebraMapEqAeval_7 _ hs).1⟩
    · refine (hCircleIdentity i).meromorphicAt.congr ?_
      filter_upwards [hAnalyticOrderNatAt_3] with s hs
      simp [(hAlgebraMapEqAeval_7 _ hs).2]
  have hBaseChangeDistinct : T.V.Ω ⊆ U.Ω := fun x hx => by rw [mvPowerSeriesPderiv] at hx; exact hx.1
  have hAnalyticOrderNatAt := (orderInProof n X T.V hVs).1 _ hByIdentity_362
  refine ⟨⟨hByIdentity_362.1.mono fun s hs => ⟨hs.1, hBaseChangeDistinct hs.2⟩, fun i => ?_⟩, ?_⟩
  · have measurableSetInProof_34 : U.MvPolynomialEvalCondition_3 fun x => U.p x i := by
      simpa using (bGt.detIdentityZeroLeOne n X U hU.1).1 (MvPolynomial.X i)
    exact hAnalyticOrderNatAt.1 _ (hmodImpl _ measurableSetInProof_34)
  · obtain ⟨C, hC⟩ := hθ
    have hprodImpl : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∏ i, ζ s i ^ a i ≠ 0 :=
      hAnalyticOrderNatAt_3.mono fun s hs h0 => (hC _ hs).1 (by simp [h0])
    have hB : ∀ i, ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ), (a i : ℝ) *
        |Real.log (‖ζ s i‖ ^ 2) - (analyticOrderNatAt (fun s => ζ s i) 0 : ℝ) * Real.log (‖s‖ ^ 2)| ≤ B := by
      intro i
      rcases Nat.eq_zero_or_pos (a i) with h0 | hpos
      · exact ⟨0, Eventually.of_forall fun s => by simp [h0]⟩
      · obtain ⟨B, hB⟩ := existsLogAnalyticOrderNatAt (hCircleIdentity i)
          (hprodImpl.mono fun s hs h0 => hs (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0, hpos.ne'])))
        exact ⟨a i * B, hB.mono fun s hs => mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)⟩
    choose B hB using hB
    refine ⟨C + ∑ i, B i, ?_⟩
    filter_upwards [hAnalyticOrderNatAt_3, hprodImpl, eventually_all.2 hB] with s hs hp hb
    have hθs := (hC _ hs).2
    have differentiableOnEqExp : Real.log (‖(∏ i, ζ s i ^ a i)⁻¹‖ ^ 2) = -∑ i, (a i : ℝ) * Real.log (‖ζ s i‖ ^ 2) := by
      rw [norm_inv, inv_pow, Real.log_inv, norm_prod, ← Finset.prod_pow, Real.log_prod]
      · exact congrArg _ (Finset.sum_congr rfl fun i _ => by
          rw [norm_pow, ← pow_mul, mul_comm, pow_mul, Real.log_pow])
      · exact fun i _ => pow_ne_zero 2 (norm_ne_zero_iff.2 (Finset.prod_ne_zero_iff.1 hp i (Finset.mem_univ i)))
    simp only [differentiableOnEqExp] at hθs
    have key : θ ((T.ι ∘ ζ) s) - (-∑ i, (a i : ℝ) * (analyticOrderNatAt (fun s => ζ s i) 0 : ℝ)) *
        Real.log (‖s‖ ^ 2) = (θ (T.ι (ζ s)) - -∑ i, (a i : ℝ) * Real.log (‖ζ s i‖ ^ 2)) -
          ∑ i, (a i : ℝ) * (Real.log (‖ζ s i‖ ^ 2) -
            (analyticOrderNatAt (fun s => ζ s i) 0 : ℝ) * Real.log (‖s‖ ^ 2)) := by
      simp only [Function.comp_apply, mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_mul, mul_assoc]
      ring
    push_cast
    rw [key]
    refine (abs_sub _ _).trans (add_le_add hθs ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)))
    rw [abs_mul, Nat.abs_cast]
    exact hb i

end Arithmetic.MilnorWood.CoeffCondition
