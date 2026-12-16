import P.MilnorWoodMethod.RootMonodromy.BirationalData

noncomputable section

open Set Filter Topology Complex

namespace Arithmetic.MilnorWood.RootMonodromy

theorem posHO : ArithmeticCondition_432 := by
  intro countPMap reflInProof_11 rpowNonneg_2 circleMapInProof_5 formHeightInProof_16 hcolsInProof_8 arithmeticCondition_174 hbelowInProof k d Q A Ω v hR u₀ minimalPeriodInProof
  obtain ⟨η, L, a, β, hCutEqMin⟩ := hcolsInProof_8 k (d + 2) u₀ Q.pos
  obtain ⟨-, O', hO', hcols⟩ := arithmeticCondition_174 k d Q _ L a β hCutEqMin
  have hscImpl : Continuous fun w : ℂ × ComputableIrreducibleCondition k (d + 2) => ComputableIrreducibleCondition.evalIff w.1 w.2 :=
    continuous_iff_continuousAt.2 fun w => ((rpowNonneg_2 k (d + 2)).1 w (mem_univ _)).continuousAt
  have hValueNonneg_22 : exp (η * I) ≠ 0 := exp_ne_zero _
  have hnorm : (ComputableIrreducibleCondition.evalIff (exp (η * I)) u₀).SubMatrixLowRelEqCases :=
    (((rpowNonneg_2 k (d + 2)).2 u₀ _).2.2.2.1 hValueNonneg_22).2.1.2 minimalPeriodInProof
  refine ⟨(fun u => ComputableIrreducibleCondition.evalIff (exp (η * I)) u) ⁻¹' O', ?_, ?_⟩
  · exact ((hscImpl.comp (Continuous.prodMk continuous_const continuous_id)).continuousAt).preimage_mem_nhds hO'
  intro x g hx0 hxO hmonomial
  obtain ⟨γ, hγ, hπ, vecMulVecInProof⟩ := hmonomial
  have hContinuousEqContinuousOnUniv : Continuous A.π :=
    continuous_iff_continuousAt.2 fun z => A.principal.covering.continuousAt (mem_univ _)
  have hxc : Continuous x := by
    have : x = A.π ∘ γ := funext fun θ => (hπ θ).symm
    rw [this]; exact hContinuousEqContinuousOnUniv.comp hγ
  have hx2 : x (2 * Real.pi) = x 0 := by rw [← hπ, ← hπ, vecMulVecInProof, A.principal.inv]
  let H : ℝ × ℝ → ValuationCondition k (d + 2) := fun p =>
    ⟨ComputableIrreducibleCondition.evalIff (exp (η * p.2 * I)) (x p.1).1,
      (((rpowNonneg_2 k (d + 2)).2 (x p.1).1 _).2.2.2.1 (exp_ne_zero _)).2.2.2 (x p.1).2⟩
  have hHc : Continuous H := by
    refine Continuous.subtype_mk (hscImpl.comp (Continuous.prodMk ?_ ?_)) _
    · exact Complex.continuous_exp.comp (((continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_snd))).mul continuous_const)
    · exact continuous_subtype_val.comp (hxc.comp continuous_fst)
  have hH0 : (fun θ => H (θ, 0)) = x := by
    funext θ
    apply Subtype.ext
    simp only [H, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
    exact ((rpowNonneg_2 k (d + 2)).2 (x θ).1 1).1
  have hAddIdentity_20 : ∀ t, H (2 * Real.pi, t) = H (0, t) := by
    intro t; simp only [H, hx2]
  let x' : ℝ → ValuationCondition k (d + 2) := fun θ => H (θ, 1)
  have valuationAlgebraMap_8 : Continuous x' := hHc.comp (Continuous.prodMk continuous_id continuous_const)
  have hEvalIffIdentity : ∀ θ, (x' θ).1 = ComputableIrreducibleCondition.evalIff (exp (η * I)) (x θ).1 := by
    intro θ; simp only [x', H, Complex.ofReal_one, mul_one]
  have hHmonomialIdentity : ContinuousCondition A x' g :=
    (circleMapInProof_5 (ValuationCondition k (d + 2)) A g).2 H hHc hAddIdentity_20 (hH0 ▸ ⟨γ, hγ, hπ, vecMulVecInProof⟩)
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
  have hmem : ∀ θ, (x' θ).1 ∈ O' := fun θ => by rw [hEvalIffIdentity]; exact hxO θ
  have hDslopeIdentity : Continuous fun θ => (x' θ).aevalIdentity_17 :=
    Continuous.subtype_mk (continuous_snd.comp (continuous_subtype_val.comp valuationAlgebraMap_8)) _
  obtain ⟨φ, hφ⟩ := ((reflInProof_11 _ _ Q.R.K Q.R.cocycle).1 _ hDslopeIdentity).1.exists
  rw [(hR.2 x' φ g valuationAlgebraMap_8 hMulNeZeroDistinct hφ hHmonomialIdentity).1]
  obtain ⟨col, hULtSubalgebra, hrestImpl⟩ := hcols (x' 0) (hmem 0)
  have hfix := hbelowInProof k (d + 2) Q.R x' L a col φ hCutEqMin.1 valuationAlgebraMap_8
    (fun θ => ⟨_, ((hcols (x' θ) (hmem θ)).choose_spec).1⟩) hULtSubalgebra hφ
  have redInProof_15 : TranspositionSystems.NullCondition φ (Q.ε (x' 0)) (Q.ε (x' 0)) := by
    have h := (formHeightInProof_16 k d Q).2 x' φ valuationAlgebraMap_8 hφ
    have h2 : x' (2 * Real.pi) = x' 0 := hAddIdentity_20 1
    rwa [h2] at h
  refine countPMap.flat d (Fin k) (Q.ε (x' 0)) φ col redInProof_15 fun i => ⟨(hfix (col i)).2, ?_⟩
  exact (hrestImpl (col i) ((hULtSubalgebra.2 i).1)).2.2.1 (hnorm (β (col i)))

end Arithmetic.MilnorWood.RootMonodromy
