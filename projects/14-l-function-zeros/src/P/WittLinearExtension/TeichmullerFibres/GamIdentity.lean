module
public import P.WittLinearExtension.TeichmullerWords.EvalEqZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {U : Set ℝ} {n r : ℕ} {c : Fin (r + 1) → ℕ → ℝ≥0}

omit [Fact p.Prime] in
private lemma unfoldIndicatorOfMemEq_2 (hUI : U ⊆ windowRange p) {f : ℝ → ℝ≥0} (hf : ∀ μ ∉ U, f μ = 0) :
    ZeroFreeHalfPlane.aevalEqRange p f = f := by
  funext μ
  unfold ZeroFreeHalfPlane.aevalEqRange
  by_cases h : μ ∈ windowRange p
  · exact Set.indicator_of_mem h f
  · rw [Set.indicator_of_notMem h, hf μ fun hu => h (hUI hu)]

omit [Fact p.Prime] in
private lemma gamEqZero_13 (x : ℝ≥0) : ∀ μ ∉ U, (x • gam U) μ = 0 := by
  intro μ hμ
  simp [gam, Set.indicator_of_notMem hμ]

private lemma measurePrimeIdentity_44 (hUI : U ⊆ windowRange p) (a b : ℝ≥0) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a • gam U)) (ZeroFreeHalfPlane.aevalEqRange p (b • gam U)) =
      (a : ℝ) * b * weightInner p (gam U) (gam U) := by
  rw [unfoldIndicatorOfMemEq_2 hUI (gamEqZero_13 a), unfoldIndicatorOfMemEq_2 hUI (gamEqZero_13 b), weightInner, weightInner,
    ← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private lemma measurePrimeIdentity_47 (hUI : U ⊆ windowRange p) (b : ℝ≥0) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p (b • gam U)) (ZeroFreeHalfPlane.aevalEqRange p fun μ => μ.toNNReal) =
      (b : ℝ) * weightInner p (gam U) (gam U) := by
  rw [unfoldIndicatorOfMemEq_2 hUI (gamEqZero_13 b), weightInner, weightInner, ← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ U
  · have hI : μ ∈ windowRange p := hUI hμ
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hI, gam,
      Set.indicator_of_mem hμ]
    ring
  · simp [gam, Set.indicator_of_notMem hμ]

theorem gamIdentity_31 (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) (hc : AntitoneCondition n c) :
    coneInProof_3 p n (coneInProof_6 r n (gam U)) (gam_2 c U) -
        coneInProof_3 p n (fun i : Fin (r + 1) => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 n (gam U)) (gam_2 c U) =
      matrixZModRange p n (gam_2 c U) := by
  set I : ℝ := weightInner p (gam U) (gam U) with hI
  unfold coneInProof_3 ZeroFreeHalfPlane.Cone.cardEqT coneInProof_6 gam_2 matrixZModRange
  have h1 : ∀ (k : ℕ) (i : Fin (r + 1)), ∑ j ∈ Finset.range n,
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p ((k • ZeroFreeHalfPlane.Cone.coneInProof_2 n (gam U)) j)) (ZeroFreeHalfPlane.aevalEqRange p (c i j • gam U)) =
        (k : ℝ) * ∑ j ∈ Finset.range n, ((c i j : ℝ) * I) := by
    intro k i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j < n := Finset.mem_range.mp hj
    have hk : (k • ZeroFreeHalfPlane.Cone.coneInProof_2 n (gam U)) j = (k : ℝ≥0) • gam U := by
      simp [ZeroFreeHalfPlane.Cone.coneInProof_2, hjn, Nat.cast_smul_eq_nsmul]
    rw [hk, measurePrimeIdentity_44 hUI]
    push_cast
    ring
  have h2 : ∀ i : Fin (r + 1), ∑ j ∈ Finset.range n,
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c i j • gam U)) (ZeroFreeHalfPlane.aevalEqRange p fun μ => μ.toNNReal) =
        ∑ j ∈ Finset.range n, ((c i j : ℝ) * I) := by
    intro i
    exact Finset.sum_congr rfl fun j _ => measurePrimeIdentity_47 hUI (c i j)
  simp only [h1, h2]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hir : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.is_lt
  rw [Nat.cast_sub hir, matrixZMod]
  ring

end ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory_2
