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
public import P.PrimeDigitModels.WeightApproximation.HUIoo

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.CoeMinMeasurableCoeNnrealRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone
open ZeroFreeHalfPlane.Cone.OnePointConeTheory ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : MixedSampleSpace → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : MixedSampleSpace → ZMod (p ^ n)}

theorem distBound_142 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {N' : Finset (OnePoint (PrimeFieldClosure p))} {z z' : OnePoint (PrimeFieldClosure p) → M.F}
    {h h' η : MonotoneCharZeroCondition p M} (H : submonoidEnd.DegMatrixCondition N' z h) (H' : submonoidEnd.DegMatrixCondition N' z' h') (hη : η.MatrixSubmonoidEndCondition)
    (hD : radius η ^ 2 ≤ submonoidEnd.TotalDegreeTopCondition N' z' η) :
    dist η h ≤ √(radius h' ^ 2 - radius η ^ 2) + ∑ v ∈ N', dist (z v) (z' v) := by
  have hs := H'.powLeDist hη
  have h1 : dist η h' ≤ √(radius h' ^ 2 - radius η ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have h2 := H.filterLeDist H'
  calc dist η h ≤ dist η h' + dist h' h := dist_triangle _ _ _
    _ ≤ _ := by rw [dist_comm h' h]; linarith

theorem distBound_66 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {N' : Finset (OnePoint (PrimeFieldClosure p))} {z z' : OnePoint (PrimeFieldClosure p) → M.F}
    {h h' η : MonotoneCharZeroCondition p M} (H : submonoidEnd.DegMatrixCondition N' z h) (H' : submonoidEnd.DegMatrixCondition N' z' h') (hη : η.MatrixSubmonoidEndCondition) :
    h.ringHomEqSupport ≤ η.ringHomEqSupport + radius η * radius h' - radius h ^ 2 + (∑ v ∈ N', dist (z v) (z' v)) * radius h +
      (∑ v ∈ N', radius (z' v)) * dist η h := by
  have heq := H.eq
  have hle := H'.le η hη
  unfold submonoidEnd.TotalDegreeTopCondition at heq hle
  have hip : conePairing η h' ≤ radius η * radius h' := (le_abs_self _).trans (matrixLeMul _ _)
  have hc1 : ∀ v ∈ N', submonoidEnd.isIntegralToSubring v (z v) h ≤
      submonoidEnd.isIntegralToSubring v (z' v) η + dist (z v) (z' v) * radius h + radius (z' v) * dist η h := by
    intro v _
    have a1 := submonoidEnd.subLeDist h v (z v) (z' v)
    have a2 := submonoidEnd.subLeDist_5 h η v (z' v)
    rw [dist_comm h η] at a2
    linarith
  have hsum := Finset.sum_le_sum hc1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum
  linarith

theorem distLeSubmonoidEnd {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {N' : Finset (OnePoint (PrimeFieldClosure p))} {z' : OnePoint (PrimeFieldClosure p) → M.F}
    {h h' η : MonotoneCharZeroCondition p M} (H' : submonoidEnd.DegMatrixCondition N' z' h') (hη : η.MatrixSubmonoidEndCondition) (s : OnePoint (PrimeFieldClosure p))
    (x : M.F) {A : ℝ} (hA : radius η ^ 2 + A ≤ submonoidEnd.TotalDegreeTopCondition N' z' η + submonoidEnd.isIntegralToSubring s x η) :
    A - radius η * (radius h' - radius η) - radius x * dist η h ≤ submonoidEnd.isIntegralToSubring s x h := by
  have hle := H'.le η hη
  have hip : conePairing η h' ≤ radius η * radius h' := (le_abs_self _).trans (matrixLeMul _ _)
  have a2 := submonoidEnd.subLeDist_5 η h s x
  have e : radius η * (radius h' - radius η) = radius η * radius h' - radius η ^ 2 := by ring
  linarith

theorem finrankZModLeMeasure_2 {a₁ a₂ : ℕ → ℝ → ℝ≥0} (_h₁ : MeasurableCondition n a₁) (_h₂ : MeasurableCondition n a₂) {δ : ℝ}
    (hLe_112 : 0 ≤ δ) (h : ∀ m, ∀ μ ∈ windowRange p, |(a₁ m μ : ℝ) - a₂ m μ| ≤ δ) :
    finrankZMod p n a₁ a₂ ≤ n * δ ^ 2 * (logMeasure p).real Set.univ := by
  have := ArithmeticProofFramework.PrimePowerModules.SubalgebraEndIdemSupportIdentityData_3.instIsFiniteMeasureMeasure (p := p)
  unfold finrankZMod
  have htermImpl : ∀ i ∈ Finset.range n,
      hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p (a₁ i)) (ZeroFreeHalfPlane.aevalEqRange p (a₂ i)) ≤ δ ^ 2 * (logMeasure p).real Set.univ := by
    intro i _
    unfold hasSumGtSum
    have hle : ∀ μ, ((ZeroFreeHalfPlane.aevalEqRange p (a₁ i) μ : ℝ) - ZeroFreeHalfPlane.aevalEqRange p (a₂ i) μ) ^ 2 ≤ δ ^ 2 := by
      intro μ
      by_cases hμ : μ ∈ windowRange p
      · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
        calc ((a₁ i μ : ℝ) - a₂ i μ) ^ 2 = |(a₁ i μ : ℝ) - a₂ i μ| ^ 2 := (sq_abs _).symm
          _ ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h i μ hμ) 2
      · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]
        simp only [NNReal.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
    calc ∫ μ, ((ZeroFreeHalfPlane.aevalEqRange p (a₁ i) μ : ℝ) - ZeroFreeHalfPlane.aevalEqRange p (a₂ i) μ) ^ 2 ∂logMeasure p ≤ ∫ _μ, δ ^ 2 ∂logMeasure p :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) (integrable_const _)
            (Filter.Eventually.of_forall hle)
      _ = δ ^ 2 * (logMeasure p).real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  calc _ ≤ ∑ _i ∈ Finset.range n, δ ^ 2 * (logMeasure p).real Set.univ := Finset.sum_le_sum htermImpl
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem distLeCard_17 {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ w, MeasurableCondition n (a w))
    (hc : ∀ w, MeasurableCondition n (c w)) (ha' : ∀ w, MeasurableCondition n (a' w)) (hc' : ∀ w, MeasurableCondition n (c' w))
    (hE : IsUniformLocal (pairVariables E₁ E₂)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hclImpl : ∀ w m, ∀ μ ∈ windowRange p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ) (y : W.M.F) :
    ∑ w ∈ N, dist (labSpanRange S n (a w) (c w) E₁ E₂ w ⊞₂ y) (labSpanRange S n (a' w) (c' w) E₁ E₂ w ⊞₂ y) ≤
      N.card * (√(2 * n * (logMeasure p).real Set.univ) * δ) := by
  have honeImpl : ∀ w ∈ N, dist (labSpanRange S n (a w) (c w) E₁ E₂ w ⊞₂ y) (labSpanRange S n (a' w) (c' w) E₁ E₂ w ⊞₂ y) ≤
      √(2 * n * (logMeasure p).real Set.univ) * δ := by
    intro w _
    refine (RadialMetricAction.distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    rw [show √(2 * n * (logMeasure p).real Set.univ) * δ = √(2 * n * (logMeasure p).real Set.univ * δ ^ 2) by
      rw [Real.sqrt_mul' _ (sq_nonneg δ), Real.sqrt_sq hδ]]
    apply Real.le_sqrt_of_sq_le
    rw [distEqFinrankZMod_2 S (ha w) (hc w) (ha' w) (hc' w) hE w]
    have h1 := finrankZModLeMeasure_2 (ha w) (ha' w) hδ (fun m μ hμ => (hclImpl w m μ hμ).1)
    have h2 := finrankZModLeMeasure_2 (hc w) (hc' w) hδ (fun m μ hμ => (hclImpl w m μ hμ).2)
    linarith
  calc _ ≤ ∑ _w ∈ N, √(2 * n * (logMeasure p).real Set.univ) * δ := Finset.sum_le_sum honeImpl
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem cardHSdef {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}
    (hac : ∀ w m, ∀ μ ∈ windowRange p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ)
    (hAddLeA : ∀ w m, ∀ μ ∈ windowRange p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ) {δ : ℝ}
    (hclImpl : ∀ w m, ∀ μ ∈ windowRange p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ)
    (m : ℕ) {μ : ℝ} (hμ : μ ∈ windowRange p) :
    |(coneInProof_8 N a c m μ : ℝ) - coneInProof_8 N a' c' m μ| ≤ 2 * N.card * δ ∧
      |(coneInProof_7 N a c m μ : ℝ) - coneInProof_7 N a' c' m μ| ≤ 2 * N.card * δ := by
  set S := ∑ v ∈ N, (a v m μ + c v m μ) with hSdef
  set S' := ∑ v ∈ N, (a' v m μ + c' v m μ) with vecMulVecInProof_3
  have hS : |(S : ℝ) - S'| ≤ N.card * (2 * δ) := by
    rw [hSdef, vecMulVecInProof_3]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ v ∈ N, |((a v m μ : ℝ) + c v m μ) - (a' v m μ + c' v m μ)| ≤ ∑ _v ∈ N, 2 * δ := by
          refine Finset.sum_le_sum fun v _ => ?_
          have h1 := (hclImpl v m μ hμ).1
          have h2 := (hclImpl v m μ hμ).2
          calc _ = |((a v m μ : ℝ) - a' v m μ) + ((c v m μ : ℝ) - c' v m μ)| := by ring_nf
            _ ≤ _ := (abs_add_le _ _).trans (by linarith)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hg : |(toNNRealMin N (a - c) m μ : ℝ) - toNNRealMin N (a' - c') m μ| ≤ N.card * (2 * δ) := by
    refine (coeToNNRealAbsMaxSubMaxLeAbs (a - c) (a' - c') m μ).trans ?_
    calc ∑ v ∈ N, |(((a - c) v m μ : ℝ≥0) : ℝ) - ((a' - c') v m μ : ℝ≥0)| ≤ ∑ _v ∈ N, 2 * δ := by
          refine Finset.sum_le_sum fun v _ => ?_
          simp only [Pi.sub_apply]
          rw [NNReal.coe_sub (hac v m μ hμ).1, NNReal.coe_sub (hAddLeA v m μ hμ).1]
          have h1 := (hclImpl v m μ hμ).1
          have h2 := (hclImpl v m μ hμ).2
          calc _ = |((a v m μ : ℝ) - a' v m μ) - ((c v m μ : ℝ) - c' v m μ)| := by ring_nf
            _ ≤ _ := (abs_sub _ _).trans (by linarith)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  simp only [coneInProof_8, coneInProof_7, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
  rw [← hSdef, ← vecMulVecInProof_3]
  set g := toNNRealMin N (a - c) m μ
  set g' := toNNRealMin N (a' - c') m μ
  constructor
  · rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_add, NNReal.coe_add]
    rw [show ((S : ℝ) + g) / ((2 : ℝ≥0) : ℝ) - ((S' : ℝ) + g') / ((2 : ℝ≥0) : ℝ) =
      (((S : ℝ) - S') + ((g : ℝ) - g')) / 2 by push_cast; ring]
    rw [abs_div, abs_two]
    have := abs_add_le ((S : ℝ) - S') ((g : ℝ) - g')
    linarith
  · rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_sub_def, NNReal.coe_sub_def]
    rw [show max ((S : ℝ) - g) 0 / ((2 : ℝ≥0) : ℝ) - max ((S' : ℝ) - g') 0 / ((2 : ℝ≥0) : ℝ) =
      (max ((S : ℝ) - g) 0 - max ((S' : ℝ) - g') 0) / 2 by push_cast; ring]
    rw [abs_div, abs_two]
    have h1 := abs_max_sub_max_le_abs ((S : ℝ) - g) ((S' : ℝ) - g') 0
    have h2 : |((S : ℝ) - g) - ((S' : ℝ) - g')| ≤ |(S : ℝ) - S'| + |(g : ℝ) - g'| := by
      rw [show ((S : ℝ) - g) - ((S' : ℝ) - g') = ((S : ℝ) - S') - ((g : ℝ) - g') by ring]
      exact abs_sub _ _
    linarith

theorem distLeMeasure_2 (hW : IooCondition) {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ w, MeasurableCondition n (a w)) (hc : ∀ w, MeasurableCondition n (c w))
    (hac : ∀ w m, ∀ μ ∈ windowRange p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ)
    (ha' : ∀ w, MeasurableCondition n (a' w)) (hc' : ∀ w, MeasurableCondition n (c' w))
    (hAddLeA : ∀ w m, ∀ μ ∈ windowRange p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hclImpl : ∀ w m, ∀ μ ∈ windowRange p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ)
    (s : OnePoint (ZMod p)) :
    dist (labSpanRange S n (coneInProof_8 N a c) (coneInProof_7 N a c) E₁ E₂ s) (labSpanRange S n (coneInProof_8 N a' c') (coneInProof_7 N a' c') E₁ E₂ s) ≤
      √(2 * n * (logMeasure p).real Set.univ) * (2 * N.card * δ) := by
  have hA := measurableCondition_6 (N := N) hW ha hc hac
  have hC := measurableCondition_5 (N := N) hW ha hc hac
  have hA' := measurableCondition_6 (N := N) hW ha' hc' hAddLeA
  have hC' := measurableCondition_5 (N := N) hW ha' hc' hAddLeA
  rw [show √(2 * n * (logMeasure p).real Set.univ) * (2 * N.card * δ) =
      √(2 * n * (logMeasure p).real Set.univ * (2 * N.card * δ) ^ 2) by
    rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]]
  apply Real.le_sqrt_of_sq_le
  rw [distEqFinrankZMod_2 S hA hC hA' hC' hE s]
  have h1 := finrankZModLeMeasure_2 hA hA' (by positivity) (fun m μ hμ => (cardHSdef hac hAddLeA hclImpl m hμ).1)
  have h2 := finrankZModLeMeasure_2 hC hC' (by positivity) (fun m μ hμ => (cardHSdef hac hAddLeA hclImpl m hμ).2)
  nlinarith

end ZeroFreeHalfPlane.CoeMinMeasurableCoeNnrealRealTheory
