import P.ArithmeticMiyaokaYau.BranchFrames.Tangent2
import P.ArithmeticMiyaokaYau.BranchFrames.AuxNatCast

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem famCondition : FamCondition := by
  intro tendstoGtCoeff sp evalIdentity_4 en addBound_2 totalDegreeIffEval I U' k₀ _ _ _ φ κ _ a hφ halg U F₀ K _ _ _ _ _ _ Φ X₀ X g n₀ n₁ N L z s b e hU hl hX hf
  subst hU
  obtain ⟨σ, hσ⟩ := sp.maximalIdealEqLog _ _ k₀ F₀ AlgebraicClosureCarrier _ _ _ hl
  obtain ⟨M, Q, hQ⟩ := en k₀ F₀ X₀ s b hf.branch L
  obtain ⟨C, hC⟩ := tendstoGtCoeff.clear I U k₀ φ κ a hφ halg ⊤ _ ((tendstoGtCoeff.mon k₀ ⊤).prod ℕ (toNNRealIdentity n₀ n₁) _ fun w _ =>
    (tendstoGtCoeff.mat k₀ (Fin M) ⊤ _ (fun τ => (valuationBound_9 Q (e w)).map τ.φ) _ (fun i j => (tendstoGtCoeff.alg k₀ ⊤).atom _ trivial)
      ((addBound_2 k₀ ⊤).1 s M w b (fun j => (Q j).val X₀.x) (fun _ => trivial) fun _ => trivial)).2.1)
  refine ⟨C, ?_⟩
  filter_upwards [hC, totalDegreeIffEval _ _ k₀ F₀ AlgebraicClosureCarrier _ _ _ hl X₀ X σ hX hσ g n₀ n₁ N L z s b e hf, rangeIdentity_33 sp hl hσ hX hQ,
    filterUpwardsEventuallyAllGt hσ hX Q, (eventually_all_finset (toNNRealIdentity n₀ n₁)).mpr fun w _ => valuationBoundIdentity_13 hσ Q (e w)]
    with i h1 h2 h3 h4 h5 F _ _ _ hF
  obtain ⟨m, m1, prodEqMul, maxLeMaxRightMap⟩ := h1 F hF
  refine ⟨m, m1, prodEqMul, fun v hvImpl hu w hw => ⟨(h2.basis w hw).1.2, fun c => ?_⟩⟩
  have finrankEqSubmodule (w : ℕ) (hw : w ∈ toNNRealIdentity n₀ n₁) := evalIdentity_4 AlgebraicClosureCarrier (K i) (X i) s _ h2.branch L w M _ _ _
    (by have := addBound_45 hf.low.2.1 hf.low.2.2 hw; omega)
    (h2.valuationBound_2.1.mono (addBound_45 hf.low.2.1 hf.low.2.2 hw).2) h3 (BijectiveOfRealCondition.zModIff (h2.basis w hw).1)
  simp only [h4] at finrankEqSubmodule
  have pos (w : ℕ) (hw : w ∈ toNNRealIdentity n₀ n₁) (j) :
      0 < wt v (fun j => φ i (b j)) (fun j => φ i ((Q j).val X₀.x)) w j := by
    obtain ⟨c, h, h'⟩ := ((finrankEqSubmodule w hw).2.2 v).1 j
    exact h' ▸ v.pos h
  have hm : 0 < v m := v.pos (Nat.cast_ne_zero.mpr m1)
  have one (w : ℕ) (hw : w ∈ toNNRealIdentity n₀ n₁) :=
    ((tendstoGtCoeff.mvPolynomialIffEval AlgebraicClosureCarrier (Fin M) _ ((valuationBound_9 Q (e w)).map (φ i))).2 v _ fun j => (pos w hw j).le).2.2
  have le : maxTop v ((valuationBound_9 Q (e w)).map (φ i)) (wt v (fun j => φ i (b j)) (fun j => φ i ((Q j).val X₀.x)) w) ≤
      Real.exp (-Real.log (v m)) := by
    rw [Real.exp_neg, Real.exp_log hm, ← one_div, le_div_iff₀' hm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hm.le) (maxLeMaxRightMap v hvImpl)
    rw [← Finset.mul_prod_erase _ _ hw]
    exact le_mul_of_one_le_right (zero_le_one.trans (one w hw).1)
      (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun w' hw' =>
        (one w' (Finset.mem_of_mem_erase hw')).1)
  obtain ⟨p1, -, p2⟩ := finrankEqSubmodule w hw
  rw [h5 w hw] at p1 p2
  obtain ⟨d1, d2⟩ := (tendstoGtCoeff.polynomialMvPolynomial_2 AlgebraicClosureCarrier (Fin M) _ v _ _ hvImpl fun j => ((p2 v).1 j).imp fun _ h => h.2).1
    ((one w hw).2.2 (p1 (h2.basis w hw).1.1) (pos w hw)) c
  rw [(p2 v).2 hvImpl hu c]
  exact ⟨d1.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => mul_nonneg (v.nonneg _) (pos w hw j).le)),
    d2.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => v.nonneg _))⟩

end Arithmetic.Parshin.DataImpl
