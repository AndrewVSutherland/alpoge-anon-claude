module
public import P.LogMeasureWeights.ConePointApproximation.CardLeMatrix
public import P.LogMeasureWeights.ConePointApproximation.RangeFilterIdentity
public import P.LogMeasureWeights.ConePointApproximation.MeasurePrimeLeElim
public import P.LogMeasureWeights.ConePointApproximation.MeasurePrimeLeElim2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem measurePrimeIdentity_5 (hW : IooCondition) {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) {FInProof KerIsOfFinAddOrderRangeKerData mvPolynomialInProof_1023 : ℝ} (hbf : ∀ μ ∈ windowRange p, (f μ : ℝ) ≤ FInProof) (hbg : ∀ μ ∈ windowRange p, (g μ : ℝ) ≤ KerIsOfFinAddOrderRangeKerData)
    (tendstoInProof_16 : ∀ μ, (h μ : ℝ) ≤ mvPolynomialInProof_1023) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p (f + g)) h = weightInner p (ZeroFreeHalfPlane.aevalEqRange p f) h + weightInner p (ZeroFreeHalfPlane.aevalEqRange p g) h := by
  have hMeasurableSetEqMeasurableSetIoo : MeasurableSet (windowRange p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hint : ∀ {u : ℝ → ℝ≥0} {IntermediateFieldUnfoldInlCondition : ℝ}, Measurable u → (∀ μ ∈ windowRange p, (u μ : ℝ) ≤ IntermediateFieldUnfoldInlCondition) →
      Integrable (fun μ => (ZeroFreeHalfPlane.aevalEqRange p u μ : ℝ) * h μ) (logMeasure p) := by
    intro u IntermediateFieldUnfoldInlCondition hu hbu
    refine integrableMeasure ((hu.indicator hMeasurableSetEqMeasurableSetIoo).coe_nnreal_real.mul hh.coe_nnreal_real) (max IntermediateFieldUnfoldInlCondition 0 * mvPolynomialInProof_1023)
      fun μ => ?_
    rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
    have h1 : (ZeroFreeHalfPlane.aevalEqRange p u μ : ℝ) ≤ max IntermediateFieldUnfoldInlCondition 0 := by
      by_cases hμ : μ ∈ windowRange p
      · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
        exact (hbu μ hμ).trans (le_max_left _ _)
      · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, NNReal.coe_zero]
        exact le_max_right _ _
    exact mul_le_mul h1 (tendstoInProof_16 μ) (NNReal.coe_nonneg _) (le_max_right _ _)
  have hCutEqMin : ZeroFreeHalfPlane.aevalEqRange p (f + g) = ZeroFreeHalfPlane.aevalEqRange p f + ZeroFreeHalfPlane.aevalEqRange p g := Set.indicator_add' _ _ _
  unfold weightInner
  rw [hCutEqMin]
  simp only [Pi.add_apply, NNReal.coe_add, add_mul]
  exact integral_add (hint hf hbf) (hint hg hbg)

theorem subringBound_8 (hW : IooCondition) (hA : MeasurableCondition n A) (hC : MeasurableCondition n C)
    (hAC : ∀ m, ∀ μ ∈ windowRange p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {fMemTop : ℝ≥0} (hBA : ∀ m μ, A m μ ≤ fMemTop)
    {J : Type} [Fintype J] {subringInProof_20 : J → ℕ → ℝ → ℝ≥0} {hZeroGe_8 : ℝ≥0} (hBLeSubmoduleSystem : ∀ j m μ, subringInProof_20 j m μ ≤ hZeroGe_8)
    {ρ : J → ℕ → ℝ → ℝ≥0} (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ windowRange p, (ρ j m μ : ℝ) ≤ μ) {δ' : ℝ}
    (hLe_2 : 0 ≤ δ') {U : ι → Set ℝ} (hU : MeasurableSetPairwiseCondition p δ' (elimIndicator p n A C ρ) U) (j : J)
    {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n (subringInProof_20 j)) {ε δ : ℝ} (hε0 : 0 ≤ ε) (hSubMemPow : ε ≤ 1)
    (hErrBound : δ' * (n * (hZeroGe_8 * p * (logMeasure p).real Set.univ +
      ((1 + 4 * n) * (p ^ 2 + fMemTop * p) + (2 * n + 3) * fMemTop * p ^ 2) * (logMeasure p).real Set.univ)) ≤ δ) :
    cardEqT p n (a + subringInProof_20 j) C +
        ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (subringInProof_20 j m + ρ j m)) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m)) -
        4 * n * ε * ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (ρ j m)) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m)) ≤
      cardEqT p n (a + subringInProof_20 j) (rangeFilter_4 n U A C) +
        ∑ q ∈ Finset.range n ×ˢ Finset.univ, (elimInProof_15 n U A C q.1 q.2 : ℝ) *
          (cardEqT p n (a + subringInProof_20 j) (coneInProof_2 q.1 (gam (U q.2))) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (subringInProof_20 j q.1)) (gam (U q.2)) +
            ((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * weightMass p (gam (U q.2)) *
              (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) + δ := by
  have hb := measurableCondition_9 ha hc
  rw [rangeFilterIdentity_3 hW hA hC hAC hU hb]
  have hMeasurableSetEqMeasurableSetIoo : MeasurableSet (windowRange p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hsplit : ∀ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (subringInProof_20 j m + ρ j m)) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m)) =
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p (subringInProof_20 j m)) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m)) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (ρ j m)) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m)) := by
    intro m _
    refine measurePrimeIdentity_5 hW (hc.1 m) (hρ j m).1 (((hA.1 m).sub (hC.1 m)).indicator hMeasurableSetEqMeasurableSetIoo) (FInProof := hZeroGe_8) (KerIsOfFinAddOrderRangeKerData := p)
      (mvPolynomialInProof_1023 := fMemTop) (fun μ _ => by exact_mod_cast hBLeSubmoduleSystem j m μ)
      (fun μ hμ => by
        rw [hW.1 p] at hμ
        exact ((hρ j m).2 μ (by rw [hW.1 p]; exact hμ)).trans hμ.2.le) fun μ => ?_
    by_cases hμ : μ ∈ windowRange p
    · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
      exact_mod_cast tsub_le_self.trans (hBA m μ)
    · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, NNReal.coe_zero]
      exact NNReal.coe_nonneg _
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hMatrixBound : ∀ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (subringInProof_20 j m)) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m)) ≤
      ∑ i, (elimInProof_15 n U A C m i : ℝ) * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (subringInProof_20 j m)) (gam (U i)) +
        δ' * (hZeroGe_8 * p * (logMeasure p).real Set.univ) := fun m hm =>
    measurePrimeLeElim hW hA hC hAC hLe_2 hU (Finset.mem_range.1 hm) (hc.1 m) (hBLeSubmoduleSystem j m)
  have hInrIdentity_3 : ∀ m ∈ Finset.range n, (1 - 4 * n * ε) * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (ρ j m)) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m)) ≤
      ∑ i, (elimInProof_15 n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * weightMass p (gam (U i)) *
          (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) +
        δ' * (((1 + 4 * n) * (p ^ 2 + fMemTop * p) + (2 * n + 3) * fMemTop * p ^ 2) * (logMeasure p).real Set.univ) :=
    fun m hm => measurePrimeLeElim_2 hW hA hC hAC hBA hρ hLe_2 hU (Finset.mem_range.1 hm) j hε0 hSubMemPow
  have s1 := Finset.sum_le_sum hMatrixBound
  have s2 := Finset.sum_le_sum hInrIdentity_3
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s1 s2
  rw [← Finset.mul_sum] at s2
  have e1 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (elimInProof_15 n U A C q.1 q.2 : ℝ) *
        (cardEqT p n (a + subringInProof_20 j) (coneInProof_2 q.1 (gam (U q.2))) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (subringInProof_20 j q.1)) (gam (U q.2)) +
          ((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * weightMass p (gam (U q.2)) *
            (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) =
      ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (elimInProof_15 n U A C q.1 q.2 : ℝ) * cardEqT p n (a + subringInProof_20 j) (coneInProof_2 q.1 (gam (U q.2))) +
        ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (elimInProof_15 n U A C q.1 q.2 : ℝ) * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (subringInProof_20 j q.1)) (gam (U q.2)) +
        ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (elimInProof_15 n U A C q.1 q.2 : ℝ) *
          (((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * weightMass p (gam (U q.2)) *
            (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have e2 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
        (elimInProof_15 n U A C q.1 q.2 : ℝ) * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (subringInProof_20 j q.1)) (gam (U q.2)) =
      ∑ m ∈ Finset.range n, ∑ i, (elimInProof_15 n U A C m i : ℝ) * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (subringInProof_20 j m)) (gam (U i)) :=
    Finset.sum_product _ _ _
  have e3Impl : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (elimInProof_15 n U A C q.1 q.2 : ℝ) *
        (((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * weightMass p (gam (U q.2)) *
          (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) =
      ∑ m ∈ Finset.range n, ∑ i, (elimInProof_15 n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) *
          weightMass p (gam (U i)) * (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) :=
    Finset.sum_product _ _ _
  have e4 : (1 - 4 * n * ε) * ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (ρ j m)) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m)) =
      ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (ρ j m)) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m)) -
        4 * n * ε * ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (ρ j m)) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m)) := by ring
  have e5 : (n : ℝ) * (δ' * (hZeroGe_8 * p * (logMeasure p).real Set.univ)) +
      n * (δ' * (((1 + 4 * n) * (p ^ 2 + fMemTop * p) + (2 * n + 3) * fMemTop * p ^ 2) * (logMeasure p).real Set.univ)) =
      δ' * (n * (hZeroGe_8 * p * (logMeasure p).real Set.univ +
        ((1 + 4 * n) * (p ^ 2 + fMemTop * p) + (2 * n + 3) * fMemTop * p ^ 2) * (logMeasure p).real Set.univ)) := by ring
  rw [e1, e2, e3Impl]
  linarith

end ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory
