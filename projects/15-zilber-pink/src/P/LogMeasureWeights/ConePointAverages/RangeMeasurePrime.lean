module
public import P.LogMeasureWeights.ConePointAverages.CardIdentity
public import P.LogMeasureWeights.ConePointAverages.MatrixCondition
public import P.LogMeasureWeights.ConePointAverages.RangeFilter
public import P.LogMeasureWeights.ConePointAverages.MeasurableConditionIdentity
public import P.LogMeasureWeights.ConePointAverages.MeasurableSetEqIcc
public import P.LogMeasureWeights.ConePointAverages.GamLeSubmonoidEnd
public import P.LogMeasureWeights.ConePointAverages.MatrixLeSubmonoidEnd
public import P.LogMeasureWeights.ConePointAverages.DistLeCard
public import P.LogMeasureWeights.ConePointAverages.SubmoduleMatrix
public import P.LogMeasureWeights.ConePointAverages.SubmonoidEndIdentity
public import P.LogMeasureWeights.ConePointAverages.InsertEqAdd
public import P.LogMeasureWeights.ConePointAverages.DistEqFinrankZMod
public import P.LogMeasureWeights.ConePointAverages.DistLeMeasure
public import P.PrimeDigitModels.WeightApproximation.HUIoo
public import P.LogMeasureWeights.ConePointAverages.Range

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms
open ZeroFreeHalfPlane.Cone.OnePointConeTheory ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory ZeroFreeHalfPlane.CoeMinMeasurableCoeNnrealRealTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : MixedSampleSpace → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : MixedSampleSpace → ZMod (p ^ n)}

def coneInProof_20 (S : PrimePowerFiltrationSystem D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (y₀ : W.M.F) (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) : MonotoneCharZeroCondition p W.M :=
  subfieldInvFun N fun w => labSpanRange S n (a w) (c w) E₁ E₂ w ⊞₂ y₀

def rangeMeasurePrime (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, weightMass p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N (a - c) m))

theorem rangeLeSubmonoidEnd (hW : IooCondition) (ha : ∀ w, MeasurableCondition n (a w)) (hc : ∀ w, MeasurableCondition n (c w))
    (hac : ∀ w m, ∀ μ ∈ windowRange p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ) (realInProof_64 : rangeToNNReal p n N a c = 0)
    (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂)) (hZImpl : Indep (pairVariables E₁ E₂) Z) (hy₀ : IsPolarToInvariants y₀ ∧ IsFixedByStabilizer Z y₀) (hvImpl : v ∉ N) (hF : MatrixCondition_2 E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : MixedSampleSpace → Δ'} (hZ' : Indep L Z') :
    t * eNNRealLeMetric p n (coneInProof_7 N a c) +
        ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N (a - c) m)) (ZeroFreeHalfPlane.aevalEqRange p fun μ => min t μ.toNNReal) +
        N.card * t * conePairing (entropyFiltration W (pairVariables L Z')) y₀ - 3 * t * rangeMeasurePrime p n N a c / (N.card - 2) ≤
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (t • entropyFiltration W (pairVariables L Z')) (coneInProof_20 S n N a c y₀ E₁ E₂) := by
  classical
  obtain ⟨intermediateFieldAlgebraicClosure, hKpImpl⟩ := existsOnePointZMod S (y₀ := y₀) hW ha hc hac hk hE hvImpl hF t hZ'
  obtain ⟨T, hT⟩ : ∃ T, T = t * eNNRealLeMetric p n (coneInProof_7 N a c) +
        ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N (a - c) m)) (ZeroFreeHalfPlane.aevalEqRange p fun μ => min t μ.toNNReal) +
        N.card * t * conePairing (entropyFiltration W (pairVariables L Z')) y₀ - 3 * t * rangeMeasurePrime p n N a c / (N.card - 2) := ⟨_, rfl⟩
  rw [← hT]
  have H := submonoidEnd_4 N fun w => labSpanRange S n (a w) (c w) E₁ E₂ w ⊞₂ y₀
  have hh : coneInProof_20 S n N a c y₀ E₁ E₂ = subfieldInvFun N fun w => labSpanRange S n (a w) (c w) E₁ E₂ w ⊞₂ y₀ := rfl
  rw [hh]
  set h := subfieldInvFun N fun w => labSpanRange S n (a w) (c w) E₁ E₂ w ⊞₂ y₀ with isLocalInProof
  set x := t • entropyFiltration W (pairVariables L Z') with hxdef
  have hs : onePointEmbedding (K := PrimeFieldClosure p) p v ∉ N.map (onePointEmbedding (K := PrimeFieldClosure p) p) := (Finset.mem_map' _).not.mpr hvImpl
  have hfh : h.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))) =
      labSpanRange S n (coneInProof_8 N a c) (coneInProof_7 N a c) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) ⊞₂
        fibZMod p N (fun _ => y₀) ((0 : ZMod p) : OnePoint (ZMod p)) := by
    rw [isLocalInProof, subfieldSubmoduleIdentity]
    have hw := distBound_85 S hW ha hc hac hk hE hZImpl (y := fun _ => y₀) (fun _ _ => hy₀.2)
      ((0 : ZMod p) : OnePoint (ZMod p))
    rw [realInProof_64] at hw
    exact dist_eq_zero.1 (le_antisymm (by nlinarith [dist_nonneg (x := fibZMod p N (fun v => labSpanRange S n (a v) (c v) E₁ E₂ v ⊞₂ y₀) ((0 : ZMod p) : OnePoint (ZMod p))) (y := labSpanRange S n (coneInProof_8 N a c) (coneInProof_7 N a c) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) ⊞₂ fibZMod p N (fun _ => y₀) ((0 : ZMod p) : OnePoint (ZMod p)))]) dist_nonneg)
  obtain ⟨R, hR0Impl⟩ : ∃ R, R = √(2 * n * (logMeasure p).real Set.univ) := ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = N.card * R + R * (2 * N.card) := ⟨_, rfl⟩
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → T - (intermediateFieldAlgebraicClosure * δ + (radius h + cc * δ) * (cc * δ) +
      radius x * (√(cc * δ * (2 * radius h + cc * δ)) + cc * δ)) ≤ submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) x h := by
    intro δ hδ hδ1
    obtain ⟨ι, hι, U, a', c', measurableSetInProof_34, hUdImpl, hUc, hlo, hst, hint, hclImpl, -, hconst, -⟩ :=
      measurableSetEqIcc hW ha hc hac hδ (Fin.elim0 : Fin 0 → ℝ → ℝ) (fun k => k.elim0)
    have ha' : ∀ w, MeasurableCondition n (a' w) := fun w => (hst w).1
    have hc' : ∀ w, MeasurableCondition n (c' w) := fun w => (hst w).2
    obtain ⟨γ, φ, hγ, hφ, hMatrixBound, hfin, hSLeUniv, sqrtLog_7⟩ := measurableConditionIdentity S hW ha' hc' hint hk hE measurableSetInProof_34 hUdImpl hUc
      (fun v _ m i => hconst v m i) hZImpl (y := fun _ => y₀) (fun _ _ => hy₀.2)
    have hUI : ∀ i, U i ⊆ windowRange p := fun i => hUc ▸ Set.subset_iUnion U i
    obtain ⟨hsfin, -, -, hDegreeIdentity⟩ := spanRangeSubmoduleMatrix S hW hk hE measurableSetInProof_34 hUdImpl hUI γ hγ hφ
    have nonnegativeLeMax := hKpImpl δ hδ hδ1 ι U a' c' γ φ measurableSetInProof_34 hUdImpl hUc hlo hst hint hclImpl hγ hφ hMatrixBound
    have H' := submonoidEnd_4 N fun w => labSpanRange S n (a' w) (c' w) E₁ E₂ w ⊞₂ y₀
    beta_reduce at H H' sqrtLog_7
    set h' := subfieldInvFun N fun w => labSpanRange S n (a' w) (c' w) E₁ E₂ w ⊞₂ y₀ with algebraMapInProof_191
    set η := spanRange_12 S n N U γ φ E₁ E₂ ⊞₂ subfieldInvFun N fun _ => y₀ with antidiagonalTupleInProof_5
    have hA : radius η ^ 2 + (∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) *
            submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) x (cardGam S n N (U q.2) q.1 E₁ E₂) +
          conePairing x (labSpanRange S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) + conePairing x ((N.card : ℝ≥0) • y₀)) ≤
        submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v =>
          labSpanRange S n (a' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (c' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂
            (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂ y₀) η + submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) x η := by
      have h1 := sqrtLog_7 ((0 : ZMod p) : OnePoint (ZMod p))
      have h2 := hDegreeIdentity (insert (onePointEmbedding (K := PrimeFieldClosure p) p v) (N.map (onePointEmbedding (K := PrimeFieldClosure p) p))) (Function.update (fun v =>
        labSpanRange S n (a' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (c' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂ y₀) (onePointEmbedding (K := PrimeFieldClosure p) p v) x)
      have h3 := submonoidEnd.addBound_18 (insert (onePointEmbedding (K := PrimeFieldClosure p) p v) (N.map (onePointEmbedding (K := PrimeFieldClosure p) p))) (Function.update (fun v =>
        labSpanRange S n (a' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (c' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂ y₀) (onePointEmbedding (K := PrimeFieldClosure p) p v) x) hsfin (submonoidEnd_4 N fun _ => y₀).fin
      simp only [insertEqAdd hs, mul_add, Finset.sum_add_distrib] at h2 h3
      rw [submonoidEndIdentity_6, submonoidEnd.matrixIdentity_50] at h3
      rw [submonoidEnd.matrixIdentity_50] at h2
      rw [submonoidEndIdentity_6] at h1
      rw [← submonoidEnd.matrixIdentityMatrixEq η (onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))), antidiagonalTupleInProof_5,
        hSLeUniv ((0 : ZMod p) : OnePoint (ZMod p))]
      rw [submonoidEndIdentity_6]
      linarith
    have hD : radius η ^ 2 ≤ submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v =>
        labSpanRange S n (a' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (c' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂ y₀) η := by
      have h1 := sqrtLog_7 ((0 : ZMod p) : OnePoint (ZMod p))
      have h2 := hDegreeIdentity (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v =>
        labSpanRange S n (a' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (c' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂ y₀)
      have h3 := submonoidEnd.addBound_18 (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v =>
        labSpanRange S n (a' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (c' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂ y₀) hsfin (submonoidEnd_4 N fun _ => y₀).fin
      rw [← submonoidEnd.matrixIdentityMatrixEq η (onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))), antidiagonalTupleInProof_5,
        hSLeUniv ((0 : ZMod p) : OnePoint (ZMod p))]
      linarith
    have hσ : ∑ v ∈ N.map (onePointEmbedding (K := PrimeFieldClosure p) p),
        dist (labSpanRange S n (a (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂ y₀)
          (labSpanRange S n (a' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (c' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂ y₀) ≤ N.card * (R * δ) := by
      rw [Finset.sum_map]
      simp only [OnePointMeasurableRealToNNRealTheory.invFunEqU]
      have := distLeCard_17 S (N := N) ha hc ha' hc' hE hδ.le hclImpl y₀
      rw [hR0Impl]
      exact this
    have hρ : dist (h.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)))) ≤ R * (2 * N.card * δ) := by
      rw [hfh, antidiagonalTupleInProof_5, hSLeUniv ((0 : ZMod p) : OnePoint (ZMod p))]
      refine (RadialMetricAction.distBound _ _ _ _).trans ?_
      rw [dist_self, add_zero, hR0Impl]
      exact distLeMeasure_2 S hW ha hc hac ha' hc' hint hE hδ.le hclImpl _
    have hcon := distLeSubmonoidEnd (h := h) H' hfin (onePointEmbedding (K := PrimeFieldClosure p) p v) x hA
    have hdi := distBound_142 H H' hfin hD
    have permInProof_12 := H.filterLeDist H'
    beta_reduce at hdi permInProof_12
    have he : cc * δ = N.card * (R * δ) + R * (2 * N.card * δ) := by rw [hcc]; ring
    have idealAbsNorm_16 : 0 ≤ R := hR0Impl ▸ Real.sqrt_nonneg _
    have algebraMapInProof_146 : 0 ≤ (N.card : ℝ) * (R * δ) := by positivity
    have kInProof : 0 ≤ R * (2 * N.card * δ) := by positivity
    have hcc0 : 0 ≤ cc * δ := by rw [he]; positivity
    have hCardEqBy_17 : radius η ≤ radius h + R * (2 * N.card * δ) ∧ radius h ≤ radius η + R * (2 * N.card * δ) := by
      rw [← submonoidEnd.matrixIdentityMatrixEq η (onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))),
        ← submonoidEnd.matrixIdentityMatrixEq h (onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)))]
      have t1 := dist_triangle (η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (h.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)))) 0
      have t2 := dist_triangle (h.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)))) 0
      have t3Impl := dist_comm (h.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))))
      unfold RadialMetricAction.radius
      constructor <;> linarith
    have hCardEqBy_73 : radius h' ≤ radius h + N.card * (R * δ) := by
      have t := dist_triangle h' h 0
      have t3Impl := dist_comm h h'
      unfold RadialMetricAction.radius
      linarith
    have d1 : radius h' - radius η ≤ cc * δ := by rw [he]; linarith [hCardEqBy_17.2]
    have s3Impl : radius h' ^ 2 - radius η ^ 2 ≤ cc * δ * (2 * radius h + cc * δ) := by
      have d2 : 0 ≤ radius h' + radius η := add_nonneg (valueNonneg _) (valueNonneg _)
      have d3 : radius h' + radius η ≤ 2 * radius h + cc * δ := by rw [he]; linarith [hCardEqBy_17.1]
      nlinarith [mul_le_mul_of_nonneg_right d1 d2, mul_le_mul_of_nonneg_left d3 hcc0]
    have s4Impl := Real.sqrt_le_sqrt s3Impl
    have cardGt : dist η h ≤ √(cc * δ * (2 * radius h + cc * δ)) + cc * δ := by
      have : (N.card : ℝ) * (R * δ) ≤ cc * δ := by rw [he]; linarith
      linarith
    have synthInstanceCheckSynthOrder := mul_le_mul_of_nonneg_left cardGt (valueNonneg x)
    have valuationSubringMembership : radius η * (radius h' - radius η) ≤ (radius h + cc * δ) * (cc * δ) :=
      (mul_le_mul_of_nonneg_left d1 (valueNonneg η)).trans
        (mul_le_mul_of_nonneg_right (by rw [he]; linarith [hCardEqBy_17.1]) hcc0)
    have hgs : rangeInProof_6 p n N a c = rangeMeasurePrime p n N a c := rfl
    rw [hgs] at nonnegativeLeMax
    linarith only [hcon, nonnegativeLeMax, synthInstanceCheckSynthOrder, valuationSubringMembership, hT]
  have hc : Continuous fun δ : ℝ => T - (intermediateFieldAlgebraicClosure * δ + (radius h + cc * δ) * (cc * δ) +
      radius x * (√(cc * δ * (2 * radius h + cc * δ)) + cc * δ)) := by fun_prop
  have hf : Filter.Tendsto (fun δ : ℝ => T - (intermediateFieldAlgebraicClosure * δ + (radius h + cc * δ) * (cc * δ) +
      radius x * (√(cc * δ * (2 * radius h + cc * δ)) + cc * δ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds T) := by
    have := hc.tendsto 0
    simp only [mul_zero, zero_mul, add_zero, Real.sqrt_zero, sub_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine le_of_tendsto hf ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
  exact key δ hδ.1 hδ.2.le

end ZeroFreeHalfPlane.Cone
