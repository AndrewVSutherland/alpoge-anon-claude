module
public import P.LogMeasureWeights.ConePointAverages.MeasurableConditionIdentity
public import P.LogMeasureWeights.ConePointAverages.MeasurableSetEqIcc
public import P.ResidueConePoints.ProfileLinks.PowLeRange
public import P.LogMeasureWeights.ConePointAverages.ToNNReal
public import P.LogMeasureWeights.ConePointAverages.SubmoduleMatrix
public import P.PrimeDigitModels.WeightApproximation.StarIdentity
public import P.PrimeDigitModels.WeightApproximation.HUIoo
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

private theorem distLeFinrankZMod {a c a' c' : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    (ha' : MeasurableCondition n a') (hc' : MeasurableCondition n c') (hE : IsUniformLocal (pairVariables E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (labSpanRange S n a c E₁ E₂ v) (labSpanRange S n a' c' E₁ E₂ v) ≤ √(finrankZMod p n a a') + √(finrankZMod p n c c') := by
  have hl := (zModInfty (p := p) hE v).1
  have h1 := distEqFinrankZMod S ha ha' hl.computableGt
  have h2 := distEqFinrankZMod S hc hc' hl.snd
  unfold labSpanRange lab
  refine (RadialMetricAction.distBound _ _ _ _).trans (add_le_add ?_ ?_)
  · rw [← h1, Real.sqrt_sq dist_nonneg]
  · rw [← h2, Real.sqrt_sq dist_nonneg]

private theorem powIdentity_383 {A C : ℕ → ℝ → ℝ≥0} (hA : MeasurableCondition n A) (hC : MeasurableCondition n C)
    (hCA : ∀ i, ∀ μ ∈ windowRange p, C i μ ≤ A i μ) (hE : IsUniformLocal (pairVariables E₁ E₂)) {Δ : Type} {Z : MixedSampleSpace → Δ}
    (hZImpl : Indep (pairVariables E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedByStabilizer Z (y v))
    (s : OnePoint (ZMod p)) :
    radius (labSpanRange S n A C E₁ E₂ s ⊞₂ fibZMod p N y s) ^ 2 = cardEqT p n A A + cardEqT p n C C + radius (fibZMod p N y s) ^ 2 := by
  have hfix : IsFixedByStabilizer Z (fibZMod p N y s) := by
    refine IncludeFinTwoArrowEquivTheory.submoduleMatrix_32 (fun v hvImpl => ?_) _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hvImpl
    simpa only [OnePointMeasurableRealToNNRealTheory.invFunEqU] using hy w hw
  have hinImpl : IsPolarToInvariants (labSpanRange S n A C E₁ E₂ s) := by
    unfold labSpanRange lab
    exact PrimePowerModules.AddEquivToEquivTheory.topEqv (spanRange_4 S hA) (spanRange_4 S hC) (zModInfty (p := p) hE s).1
  have hAlgebraMapIdentity_41 : IsFixedByStabilizer (pairVariables E₁ E₂) (labSpanRange S n A C E₁ E₂ s) := by
    have hu := (zModInfty (p := p) hE s).1
    exact MeasurableConstEqvTheory.submoduleMatrixGt (IsFixedByStabilizer.mono (NatCastZmodValOnePointTheory.submoduleMatrixSpanRange S hA (IsUniformLocal.computableGt hu)) (ConeOnePointTheory.injEqInProof E₁ E₂ s).1)
      (IsFixedByStabilizer.mono (NatCastZmodValOnePointTheory.submoduleMatrixSpanRange S hC (IsUniformLocal.snd hu)) (ConeOnePointTheory.injEqInProof E₁ E₂ s).2)
  have h0 : conePairing (labSpanRange S n A C E₁ E₂ s) (fibZMod p N y s) = 0 := matrixEqZero_3 hZImpl hinImpl hAlgebraMapIdentity_41 hfix
  have hn : radius (labSpanRange S n A C E₁ E₂ s) ^ 2 = cardEqT p n A A + cardEqT p n C C := by
    rw [← matrixEqPow]
    exact matrixEqAdd_2 S hA hA hC hC hCA hCA hE s
  rw [RadialMetricAction.powEqMatrix, h0, hn]
  ring

private theorem finrankZModLeMeasure_3 {a a' : ℕ → ℝ → ℝ≥0} {δ : ℝ}
    (h : ∀ m, ∀ μ ∈ windowRange p, |(a m μ : ℝ) - a' m μ| ≤ δ) : finrankZMod p n a a' ≤ n * δ ^ 2 * (logMeasure p).real (windowRange p) := by
  have hfin : IsFiniteMeasure (logMeasure p) := PrimePowerModules.SubalgebraEndIdemSupportIdentityData_3.instIsFiniteMeasureMeasure
  have hIooIdentity : MeasurableSet (windowRange p) := measurableSetInProof
  have key : ∀ i, hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p (a i)) (ZeroFreeHalfPlane.aevalEqRange p (a' i)) ≤ δ ^ 2 * (logMeasure p).real (windowRange p) := by
    intro i
    unfold hasSumGtSum
    have hle : ∀ μ, (((ZeroFreeHalfPlane.aevalEqRange p (a i) μ : ℝ≥0) : ℝ) - (ZeroFreeHalfPlane.aevalEqRange p (a' i) μ : ℝ≥0)) ^ 2 ≤
        (windowRange p).indicator (fun _ => δ ^ 2) μ := by
      intro μ
      by_cases hμ : μ ∈ windowRange p
      · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
        have := h i μ hμ
        nlinarith [abs_le.1 this, sq_abs ((a i μ : ℝ) - a' i μ)]
      · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]
    calc ∫ μ, (((ZeroFreeHalfPlane.aevalEqRange p (a i) μ : ℝ≥0) : ℝ) - (ZeroFreeHalfPlane.aevalEqRange p (a' i) μ : ℝ≥0)) ^ 2 ∂logMeasure p
        ≤ ∫ μ, (windowRange p).indicator (fun _ => δ ^ 2) μ ∂logMeasure p :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _)
            ((integrable_const (δ ^ 2)).indicator hIooIdentity) (Filter.Eventually.of_forall hle)
      _ = δ ^ 2 * (logMeasure p).real (windowRange p) := by
          rw [integral_indicator_const _ hIooIdentity, smul_eq_mul, mul_comm]
  unfold finrankZMod
  calc ∑ i ∈ Finset.range n, hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p (a i)) (ZeroFreeHalfPlane.aevalEqRange p (a' i))
      ≤ ∑ i ∈ Finset.range n, δ ^ 2 * (logMeasure p).real (windowRange p) := Finset.sum_le_sum fun i _ => key i
    _ = n * δ ^ 2 * (logMeasure p).real (windowRange p) := by simp [mul_assoc]

theorem distBound_85 (hW : IooCondition) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, MeasurableCondition n (a v))
    (hc : ∀ v, MeasurableCondition n (c v)) (hac : ∀ v i, ∀ μ ∈ windowRange p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂)) {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Indep (pairVariables E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedByStabilizer Z (y v)) (s : OnePoint (ZMod p)) :
    dist (fibZMod p N (fun v => labSpanRange S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
        (labSpanRange S n (coneInProof_8 N a c) (coneInProof_7 N a c) E₁ E₂ s ⊞₂ fibZMod p N y s) ^ 2 ≤ rangeToNNReal p n N a c := by
  obtain ⟨K, hK⟩ := addBound_96 (N := N) hW ha hc hac
  set L : ℝ := (logMeasure p).real (windowRange p) with hL
  set D : ℝ := dist (fibZMod p N (fun v => labSpanRange S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
    (labSpanRange S n (coneInProof_8 N a c) (coneInProof_7 N a c) E₁ E₂ s ⊞₂ fibZMod p N y s) with hD
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      D ≤ (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + √(rangeToNNReal p n N a c + K * δ) + 2 * √(K * δ) ∧
        0 ≤ rangeToNNReal p n N a c + K * δ := by
    intro δ hδ hδ1
    obtain ⟨ι, hι, U, a', c', measurableSetInProof_34, hUdImpl, hUc, -, hst, hint, valuationAlgebraMap_5, -, hconst, -⟩ :=
      measurableSetEqIcc (p := p) (n := n) hW ha hc hac hδ (κ := Empty) Empty.elim (fun k => k.elim)
    have ha' : ∀ v, MeasurableCondition n (a' v) := fun v => (hst v).1
    have hc' : ∀ v, MeasurableCondition n (c' v) := fun v => (hst v).2
    obtain ⟨γ, φ, hγ, hφ, -, hfin, hSLeUniv, hnorm⟩ :=
      measurableConditionIdentity S hW ha' hc' hint hk hE measurableSetInProof_34 hUdImpl hUc (fun v _ m i => hconst v m i) hZImpl hy
    have hUI : ∀ i, U i ⊆ windowRange p := fun i => hUc ▸ Set.subset_iUnion U i
    obtain ⟨hsfin, -, -, hDegreeIdentity⟩ := spanRangeSubmoduleMatrix S hW hk hE measurableSetInProof_34 hUdImpl hUI γ hγ hφ
    have hdegImpl := hDegreeIdentity (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => labSpanRange S n (a' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (c' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂ (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v))
    have prodMulDistribHprod := submonoidEnd.addBound_18 (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => labSpanRange S n (a' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (c' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂ (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v))
      hsfin (submonoidEnd_4 N y).fin
    have hn := hnorm s
    have H' : submonoidEnd.DegMatrixCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => labSpanRange S n (a' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (c' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂ (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v))
        (subfieldInvFun N fun v => labSpanRange S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) := submonoidEnd_4 N (fun v => labSpanRange S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v)
    have hspecHineq := H'.powLeDist hfin
    rw [← submonoidEnd.matrixIdentityMatrixEq (s := (onePointEmbedding (K := PrimeFieldClosure p) p) s), hSLeUniv s] at hspecHineq
    have hfd := submonoidEnd.distBound_21 (spanRange_12 S n N U γ φ E₁ E₂ ⊞₂ subfieldInvFun N y)
      (subfieldInvFun N fun v => labSpanRange S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) (s := (onePointEmbedding (K := PrimeFieldClosure p) p) s)
    rw [hSLeUniv s, subfieldSubmoduleIdentity] at hfd
    have hAddBound_20 : radius (subfieldInvFun N fun v => labSpanRange S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) =
        radius (fibZMod p N (fun v => labSpanRange S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s) := by
      rw [← subfieldSubmoduleIdentity, submonoidEnd.matrixIdentityMatrixEq]
    rw [hAddBound_20] at hspecHineq
    have hupImpl := powLeRange S ha' hc' (fun v i μ hμ => (hint v i μ hμ).1) hE hZImpl hy s
    rw [← addEqRange_2 hW ha' hc' hint] at hupImpl
    have hA' := measurableCondition_6 (N := N) hW ha' hc' hint
    have hC' := measurableCondition_5 (N := N) hW ha' hc' hint
    have hT' := powIdentity_383 S hA' hC' (fun i μ hμ => (addBound_50 (N := N) hW ha' hc' hint i μ hμ).1) hE hZImpl hy s
    have hErrLePow : dist (fibZMod p N (fun v => labSpanRange S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
        (labSpanRange S n (coneInProof_8 N a' c') (coneInProof_7 N a' c') E₁ E₂ s ⊞₂ fibZMod p N y s) ^ 2 ≤ rangeToNNReal p n N a' c' := by
      rw [dist_comm]
      have h0 : 0 ≤ dist (labSpanRange S n (coneInProof_8 N a' c') (coneInProof_7 N a' c') E₁ E₂ s ⊞₂ fibZMod p N y s)
          (fibZMod p N (fun v => labSpanRange S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s) := dist_nonneg
      nlinarith [hfd, hspecHineq, hupImpl, hT', hdegImpl, prodMulDistribHprod, hn]
    obtain ⟨hzeroZMOD, hKA, hKC⟩ := hK δ hδ hδ1 a' c' ha' hc' hint valuationAlgebraMap_5
    have hE0 : 0 ≤ rangeToNNReal p n N a c + K * δ := by
      have := abs_le.1 hzeroZMOD
      nlinarith [sq_nonneg (dist (fibZMod p N (fun v => labSpanRange S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
        (labSpanRange S n (coneInProof_8 N a' c') (coneInProof_7 N a' c') E₁ E₂ s ⊞₂ fibZMod p N y s))]
    refine ⟨?_, hE0⟩
    have d1 : dist (fibZMod p N (fun v => labSpanRange S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
        (fibZMod p N (fun v => labSpanRange S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s) ≤ (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) := by
      have h1 := submonoidEnd.distBound_21 (subfieldInvFun N fun v => labSpanRange S n (a v) (c v) E₁ E₂ v ⊞₂ y v)
        (subfieldInvFun N fun v => labSpanRange S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) (s := (onePointEmbedding (K := PrimeFieldClosure p) p) s)
      rw [subfieldSubmoduleIdentity, subfieldSubmoduleIdentity] at h1
      have h2 := (submonoidEnd_4 N fun v => labSpanRange S n (a v) (c v) E₁ E₂ v ⊞₂ y v).filterLeDist H'
      rw [Finset.sum_map] at h2
      simp only [OnePointMeasurableRealToNNRealTheory.invFunEqU] at h2
      refine h1.trans (h2.trans ?_)
      have hc2Impl : ∑ _v ∈ N, 2 * √(n * δ ^ 2 * L) = (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [← hc2Impl]
      refine Finset.sum_le_sum fun v _ => ?_
      refine (RadialMetricAction.distBound _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      refine (distLeFinrankZMod S (ha v) (hc v) (ha' v) (hc' v) hE v).trans ?_
      rw [two_mul]
      exact add_le_add
        (Real.sqrt_le_sqrt (finrankZModLeMeasure_3 fun m μ hμ => (valuationAlgebraMap_5 v m μ hμ).1))
        (Real.sqrt_le_sqrt (finrankZModLeMeasure_3 fun m μ hμ => (valuationAlgebraMap_5 v m μ hμ).2))
    have d2 : dist (fibZMod p N (fun v => labSpanRange S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
        (labSpanRange S n (coneInProof_8 N a' c') (coneInProof_7 N a' c') E₁ E₂ s ⊞₂ fibZMod p N y s) ≤
          √(rangeToNNReal p n N a c + K * δ) := by
      rw [← Real.sqrt_sq dist_nonneg]
      exact Real.sqrt_le_sqrt (hErrLePow.trans (by linarith [(abs_le.1 hzeroZMOD).2]))
    have d3 : dist (labSpanRange S n (coneInProof_8 N a' c') (coneInProof_7 N a' c') E₁ E₂ s ⊞₂ fibZMod p N y s)
        (labSpanRange S n (coneInProof_8 N a c) (coneInProof_7 N a c) E₁ E₂ s ⊞₂ fibZMod p N y s) ≤ 2 * √(K * δ) := by
      refine (RadialMetricAction.distBound _ _ _ _).trans ?_
      rw [dist_self, add_zero, two_mul]
      refine (distLeFinrankZMod S hA' hC' (measurableCondition_6 hW ha hc hac) (measurableCondition_5 hW ha hc hac) hE s).trans ?_
      exact add_le_add (Real.sqrt_le_sqrt hKA) (Real.sqrt_le_sqrt hKC)
    have := dist_triangle4 (fibZMod p N (fun v => labSpanRange S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
      (fibZMod p N (fun v => labSpanRange S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
      (labSpanRange S n (coneInProof_8 N a' c') (coneInProof_7 N a' c') E₁ E₂ s ⊞₂ fibZMod p N y s)
      (labSpanRange S n (coneInProof_8 N a c) (coneInProof_7 N a c) E₁ E₂ s ⊞₂ fibZMod p N y s)
    rw [hD]
    linarith
  have hD0 : 0 ≤ D := dist_nonneg
  set F : ℝ → ℝ := fun δ => (max (D - ((N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + 2 * √(K * δ))) 0) ^ 2 - K * δ
    with hF
  have hFc : Continuous F := by
    rw [hF]
    fun_prop
  have hF0 : F 0 = D ^ 2 := by
    simp [hF, hD0]
  have hlim : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds (D ^ 2)) := by
    rw [← hF0]
    exact hFc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have logHeightLeFinrank : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), F δ ≤ rangeToNNReal p n N a c := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
    obtain ⟨h1, h2⟩ := key δ hδ.1 hδ.2.le
    simp only [hF]
    rcases le_total (D - ((N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + 2 * √(K * δ))) 0 with hle | hle
    · rw [max_eq_right hle]
      nlinarith
    · rw [max_eq_left hle]
      have hs := Real.sq_sqrt h2
      have hs0 := Real.sqrt_nonneg (rangeToNNReal p n N a c + K * δ)
      nlinarith
  exact le_of_tendsto hlim logHeightLeFinrank

end ZeroFreeHalfPlane.Cone
