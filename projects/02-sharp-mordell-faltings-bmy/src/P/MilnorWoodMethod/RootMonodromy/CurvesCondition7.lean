import P.MilnorWoodMethod.RootMonodromy.Curves

noncomputable section

open Set Filter Topology Complex

namespace Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
open TranspositionSystems RootMonodromy

theorem curvesCondition_19 : CurvesCondition_5 := by
  intro fieldEqCorollaries rpowNonneg_2 hcolsInProof_9 skelInProof_4 hcolsInProof_8 colInProof_5 argumentInProof_6 interInProof_3 k d n Q A Ω v hR u₀ minimalPeriodInProof
  obtain ⟨η, L, a, β, hCutEqMin⟩ := hcolsInProof_8 k (d + 2) n u₀ Q.pos
  obtain ⟨O₁, withBoundary_2, hcols⟩ := argumentInProof_6 k d n Q _ L a β hCutEqMin
  obtain ⟨O₂, withBoundary_3, hclosed⟩ := interInProof_3 k d n Q _ L a β hCutEqMin
  have hscImpl : Continuous fun w : ℂ × TopologicalSpaceCarrier k (d + 2) n => w.2.evalIff w.1 :=
    continuousOn_univ.1 (rpowNonneg_2 k (d + 2) n).1.continuousOn
  have hValueNonneg_22 : exp (η * I) ≠ 0 := exp_ne_zero _
  have hnorm : (u₀.evalIff (exp (η * I))).SubMatrixLowRelEqCases :=
    (((rpowNonneg_2 k (d + 2) n).2 u₀ _).2.2.1 hValueNonneg_22).1.2 minimalPeriodInProof
  refine ⟨(fun u : TopologicalSpaceCarrier k (d + 2) n => u.evalIff (exp (η * I))) ⁻¹' (O₁ ∩ O₂), ?_, ?_⟩
  · exact ((hscImpl.comp (Continuous.prodMk continuous_const continuous_id)).continuousAt).preimage_mem_nhds
      (inter_mem withBoundary_2 withBoundary_3)
  intro x g hx0 hxO hmonomial
  obtain ⟨γ, hγ, hπ, vecMulVecInProof⟩ := hmonomial
  have hContinuousEqContinuousOnUniv : Continuous A.π :=
    continuous_iff_continuousAt.2 fun z => A.principal.covering.continuousAt (mem_univ _)
  have hxc : Continuous x := by
    have : x = A.π ∘ γ := funext fun θ => (hπ θ).symm
    rw [this]; exact hContinuousEqContinuousOnUniv.comp hγ
  have hx2 : x (2 * Real.pi) = x 0 := by rw [← hπ, ← hπ, vecMulVecInProof, A.principal.inv]
  let H : ℝ × ℝ → AtTopMeasureCondition k (d + 2) n := fun p =>
    ⟨(x p.1).1.evalIff (exp (η * p.2 * I)),
      (((rpowNonneg_2 k (d + 2) n).2 (x p.1).1 _).2.2.1 (exp_ne_zero _)).2.1.2 (x p.1).2⟩
  have hHc : Continuous H := by
    refine Continuous.subtype_mk (hscImpl.comp (Continuous.prodMk ?_ ?_)) _
    · exact Complex.continuous_exp.comp (((continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_snd))).mul continuous_const)
    · exact continuous_subtype_val.comp (hxc.comp continuous_fst)
  have hH0 : (fun θ => H (θ, 0)) = x := by
    funext θ
    apply Subtype.ext
    simp only [H, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
    exact ((rpowNonneg_2 k (d + 2) n).2 (x θ).1 1).1
  have hAddIdentity_20 : ∀ t, H (2 * Real.pi, t) = H (0, t) := by
    intro t; simp only [H, hx2]
  let x' : ℝ → AtTopMeasureCondition k (d + 2) n := fun θ => H (θ, 1)
  have valuationAlgebraMap_8 : Continuous x' := hHc.comp (Continuous.prodMk continuous_id continuous_const)
  have hEvalIffIdentity : ∀ θ, (x' θ).1 = (x θ).1.evalIff (exp (η * I)) := by
    intro θ; simp only [x', H, Complex.ofReal_one, mul_one]
  have hHmonomialIdentity : ContinuousCondition A x' g :=
    (fieldEqCorollaries.nestedInProof_3 (AtTopMeasureCondition k (d + 2) n) A g).2 H hHc hAddIdentity_20 (hH0 ▸ ⟨γ, hγ, hπ, vecMulVecInProof⟩)
  have hMulNeZeroDistinct : x' 0 ∈ Ω := by
    have hc : Continuous fun t : ℝ => H (0, t) := hHc.comp (Continuous.prodMk continuous_const continuous_id)
    rcases isClopen_iff.1 (hR.1.preimage hc) with h | h
    · have : (0 : ℝ) ∈ (fun t : ℝ => H (0, t)) ⁻¹' Ω := by
        show H (0, 0) ∈ Ω
        rw [show H (0, 0) = x 0 from congrFun hH0 0]; exact hx0
      rw [h] at this; exact this.elim
    · show H (0, 1) ∈ Ω
      have : (1 : ℝ) ∈ (fun t : ℝ => H (0, t)) ⁻¹' Ω := by rw [h]; exact mem_univ _
      exact this
  have hmem : ∀ θ, (x' θ).1 ∈ O₁ ∩ O₂ := fun θ => by rw [hEvalIffIdentity]; exact hxO θ
  have hContinuousIdentity_28 : Continuous (Q.all ∘ x') := (hcolsInProof_9 k d n Q).1.comp valuationAlgebraMap_8
  obtain ⟨φ, hφ⟩ := ((fieldEqCorollaries.nestedInProof_5 _ _ Q.R'.K Q.R'.cocycle).1 _ hContinuousIdentity_28).1.exists
  rw [(hR.2 x' φ g valuationAlgebraMap_8 hMulNeZeroDistinct hφ hHmonomialIdentity).1]
  obtain ⟨col, hULtSubalgebra⟩ := (hcols (x' 0) (hmem 0).1).1
  have hfix := colInProof_5 _ Q.R' (Q.all ∘ x') L a col φ hCutEqMin.1.1 hContinuousIdentity_28
    (fun θ => (hcols (x' θ) (hmem θ).1).1) hULtSubalgebra hφ
  have redInProof_15 : NullCondition φ (Q.ε' (x' 0)) (Q.ε' (x' 0)) := by
    have h := (skelInProof_4 k d n Q).2 x' φ valuationAlgebraMap_8 hφ
    have h2 : x' (2 * Real.pi) = x' 0 := hAddIdentity_20 1
    rwa [h2] at h
  exact fieldEqCorollaries.orderFilter.flat (d + n) (Fin k) (Q.ε' (x' 0)) φ col redInProof_15 fun i =>
    ⟨(hfix (col i)).2, fun w => (hclosed (x' 0) (hmem 0).2 col hULtSubalgebra).1 hnorm i w⟩

end Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
