module
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
public import P.GaloisPrimeEstimates.ScaleParameters.FoldrLeAdd

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

theorem MeasurableCondition.add {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hb : MeasurableCondition n b) : MeasurableCondition n (a + b) := by
  unfold MeasurableCondition at *
  obtain ⟨measureInProof_2, ⟨MatrixFrameConeData, hOneLePow⟩, aaImpl, matrixInProof_62⟩ := ha
  obtain ⟨submoduleInProof_8, ⟨BbImpl, hBBound_6⟩, differentiableOnIdentity, subringInProof_19⟩ := hb
  refine ⟨fun m => (measureInProof_2 m).add (submoduleInProof_8 m), ⟨MatrixFrameConeData + BbImpl, fun m μ => add_le_add (hOneLePow m μ) (hBBound_6 m μ)⟩,
    fun m μ => add_le_add (aaImpl m μ) (differentiableOnIdentity m μ), fun m hm => ?_⟩
  show a m + b m = 0
  rw [matrixInProof_62 m hm, subringInProof_19 m hm, add_zero]

theorem MeasurableCondition.smul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (t : ℝ≥0) : MeasurableCondition n (t • a) := by
  unfold MeasurableCondition at *
  obtain ⟨measureInProof_2, ⟨MatrixFrameConeData, hOneLePow⟩, aaImpl, matrixInProof_62⟩ := ha
  refine ⟨fun m => (measureInProof_2 m).const_smul t, ⟨t * MatrixFrameConeData, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show t * a m μ ≤ t * MatrixFrameConeData
    exact mul_le_mul_of_nonneg_left (hOneLePow m μ) (by positivity)
  · show t * a (m + 1) μ ≤ t * a m μ
    exact mul_le_mul_of_nonneg_left (aaImpl m μ) (by positivity)
  · show t • a m = 0
    rw [matrixInProof_62 m hm, _root_.smul_zero]

private theorem measurableCondition_3 (n : ℕ) : MeasurableCondition n 0 := by
  unfold MeasurableCondition
  exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem measurableConditionSum {n : ℕ} {ι : Type} (f : ι → ℕ → ℝ → ℝ≥0) (l : List ι) (hl : ∀ i ∈ l, MeasurableCondition n (f i)) :
    MeasurableCondition n (l.map f).sum := by
  induction l with
  | nil => exact measurableCondition_3 n
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons]
    exact (hl i List.mem_cons_self).add (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))

theorem foldrEqZero_4 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type} (l : List ι) :
    (l.map fun _ => (0 : X)).foldr (· ⊞₂ ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, List.foldr_cons, ih, ArithmeticProofFramework.RadialMetricAction.boxEqTop]

theorem Core.foldrIdentity_2 {K : Type} [Field K] {W : GaussianGeometry K} (c : Core W) {ι : Type} (g : ι → c.W'.M.F)
    (l : List ι) : c.evalEqZero_2 ((l.map g).foldr (· ⊞₂ ·) 0) = (l.map fun i => c.evalEqZero_2 (g i)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact c.valueEqZero_31
  | cons i l ih => rw [List.map_cons, List.foldr_cons, c.coneIdentityMatrixEq, ih, List.map_cons, List.foldr_cons]

theorem spanRangeIdentity_36 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D) {n : ℕ} {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) {ι : Type}
    (f : ι → ℕ → ℝ → ℝ≥0) (l : List ι) (hl : ∀ i ∈ l, MeasurableCondition n (f i)) :
    spanRange S n (l.map f).sum E = (l.map fun i => spanRange S n (f i) E).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact Cone.valueEqZero_37 S hE
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, Cone.addEqCastAdd S (hl i List.mem_cons_self)
      (measurableConditionSum f l fun j hj => hl j (List.mem_cons_of_mem _ hj)) hE,
      ih fun j hj => hl j (List.mem_cons_of_mem _ hj), List.map_cons, List.foldr_cons]

variable (w : PairMemDomUpperData)

theorem PairMemDomUpperData.sumEqY (P : Nat.Primes) {n : ℕ} {ι : Type} (s : Finset ι) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0)
    (ha : ∀ i ∈ s, MeasurableCondition n (a i)) {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) :
    w.coneImpl P n (fun m μ => ∑ i ∈ s, c i * a i m μ) E = boxSum s fun i => c i • w.coneImpl P n (a i) E := by
  have hfunImpl : (fun m μ => ∑ i ∈ s, c i * a i m μ) = (s.toList.map fun i => c i • a i).sum := by
    rw [Finset.sum_map_toList]
    funext m μ
    simp [Finset.sum_apply, smul_eq_mul]
  unfold PairMemDomUpperData.coneImpl
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [dif_pos h7]
    rw [hfunImpl, spanRangeIdentity_36 (w.sys P h7) hE _ _ fun i hi => (ha i (Finset.mem_toList.1 hi)).smul (c i)]
    show _ = (s.toList.map _).foldr (· ⊞₂ ·) 0
    rw [Core.foldrIdentity_2]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [Cone.matrixMatrixMembershipMem (w.sys P h7) (ha i (Finset.mem_toList.1 hi)) (c i) hE, Core.isometryDistEqEq]
  · simp only [dif_neg h7, ArithmeticProofFramework.RadialMetricAction.valueEqZero_10]
    exact (foldrEqZero_4 s.toList).symm

theorem PairMemDomUpperData.spanEqZero_2 {ι : Type} (s : Finset ι) (c : ι → ℝ≥0) (y : ι → w.A.M.F) (hy : ∀ i ∈ s, (y i).firstMoment = 0) :
    (boxSum s fun i => c i • y i).firstMoment = 0 := by
  show ((s.toList.map fun i => c i • y i).foldr (· ⊞₂ ·) 0).firstMoment = 0
  have key : ∀ l : List ι, (∀ i ∈ l, (y i).firstMoment = 0) → ((l.map fun i => c i • y i).foldr (· ⊞₂ ·) 0).firstMoment = 0 := by
    intro l
    induction l with
    | nil => intro _; exact valueEqZero_162
    | cons i l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons, L2Filtration.addIdentity, L2Filtration.mulIdentity_2, hl i List.mem_cons_self,
        ih fun j hj => hl j (List.mem_cons_of_mem _ hj)]
      simp
  exact key _ fun i hi => hy i (Finset.mem_toList.1 hi)

end ZeroFreeHalfPlane
