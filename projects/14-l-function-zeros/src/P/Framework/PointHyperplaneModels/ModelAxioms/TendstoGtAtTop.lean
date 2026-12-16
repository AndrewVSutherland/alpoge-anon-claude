module

public import P.Framework.PointHyperplaneModels.ModelAxioms.SuccAddIdentity
import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound

@[expose] public section

open Filter Topology
open scoped NNReal
namespace ArithmeticProofFramework.ResidueGeometry.PairSmulSmulIffPairAddSmulAddSmulTheory
open RadialMetricAction IsCompleteCAT0
variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {n n' : X} {x : ℕ → X}

theorem evalIffSucc (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, IdealIndRenameBindData n n' (x i)) :
    IdealIndRenameBindData n n' (succAddIdentity x k) := by
  induction k with
  | zero => exact evalIff_2 n n'
  | succ k ih => exact IdealIndRenameBindData.box o (ih fun i hi => h i (by omega)) (h k (by omega))

theorem matrixEqZero_76 (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, IdealIndRenameBindData n n' (x i))
    (h0 : ∀ i < k, conePairing n (x i) = 0) : conePairing n (succAddIdentity x k) = 0 := by
  induction k with
  | zero => simp [succAddIdentity]
  | succ k ih =>
    rw [succAddIdentity, IdealIndRenameBindData.matrixIdentity_15 o (evalIffSucc o fun i hi => h i (by omega)) (h k (by omega)),
      ih (fun i hi => h i (by omega)) (fun i hi => h0 i (by omega)), h0 k (by omega), add_zero]

theorem powIdentity_134 {x' : ℕ → X} {r : ℝ} (o : ∀ i, x i ⊞₂ x' i = 0) (hr : ∀ i, radius (x i) = r)
    (h : ∀ i k, i < k → IdealIndRenameBindData (x k) (x' k) (x i) ∧ conePairing (x k) (x i) = 0) (k : ℕ) :
    radius (succAddIdentity x k) ^ 2 = r ^ 2 * k := by
  induction k with
  | zero => simp [succAddIdentity]
  | succ k ih =>
    rw [succAddIdentity, powEqMatrix, ih, hr, matrixIdentity, matrixEqZero_76 (o k) (fun i hi => (h i k hi).1)
      fun i hi => (h i k hi).2]
    push_cast; ring

theorem succStepConditionGe (o : n ⊞₂ n' = 0) (h : ∀ i, IdealIndRenameBindData n n' (x i)) (k : ℕ) :
    succAddIdentity (fun i => x i ⊞₂ n) k = succAddIdentity x k ⊞₂ (k : ℝ≥0) • n := by
  induction k with
  | zero => simp [succAddIdentity]
  | succ k ih =>
    have hb : IdealIndRenameBindData n n' (succAddIdentity x k) := evalIffSucc o fun i _ => h i
    rw [succAddIdentity, succAddIdentity, ih, IdealIndRenameBindData.elimBoxEq_2 (valueEqZero_12 o k) o (hb.stepCondition k) ((h k).stepCondition k) hb
      (h k) ((matrixIdentitySmul o).smul k), Nat.cast_succ, ← addIdentity_5, one_smul]

theorem succDivLeOneGt (c : ℝ≥0) (x : ℕ → X) (k : ℕ) :
    distLimUnder (fun i => c • x i) k = c • distLimUnder x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [distLimUnder, ih, RadialMetricAction.isometrySmulClosureEq c _ _ (t := 1 / ((k : ℝ) + 2)) ⟨by positivity,
      div_le_one_of_le₀ (by linarith [k.cast_nonneg (α := ℝ)]) (by positivity)⟩]

theorem tendstoGtAtTop_52 (o : n ⊞₂ n' = 0) (h : ∀ i, IdealIndRenameBindData n n' (x i)) {C : ℝ}
    (hC : ∀ k, radius (succAddIdentity x k) ^ 2 = C * k) (c : ℝ≥0) :
    Tendsto (distLimUnder fun i => c • (x i ⊞₂ n)) atTop (𝓝 (c • n)) := by
  have key (k : ℕ) : dist (distLimUnder (fun i => x i ⊞₂ n) k) n = √(C / ((k : ℝ) + 1)) := by
    rw [addIdentity_52, ← succAddIdentityEq, succStepConditionGe o h, boxIdentity, smul_smul, Nat.cast_succ,
      inv_mul_cancel₀ (by positivity), one_smul]
    nth_rw 2 [← xIdentity n]
    rw [IdealIndRenameBindData.distBound o ((evalIffSucc o fun i _ => h i).smul _) (evalIff_2 n n'), ← radius, valuationIdentity_3,
      ← Real.sqrt_sq (mul_nonneg (NNReal.coe_nonneg _) (valueNonneg _)), mul_pow, hC]
    congr 1; push_cast; field_simp
  have hm : Tendsto (distLimUnder fun i => x i ⊞₂ n) atTop (𝓝 n) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [key]
    have h1 : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat C)
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h1
  exact (((RadialMetricAction.continuousGe.comp (continuous_const.prodMk continuous_id)).tendsto n).comp
    hm).congr fun k => (succDivLeOneGt c _ k).symm

end ArithmeticProofFramework.ResidueGeometry.PairSmulSmulIffPairAddSmulAddSmulTheory
