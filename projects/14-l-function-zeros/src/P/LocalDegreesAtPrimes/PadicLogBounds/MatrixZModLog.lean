module

public import P.BinaryFormInterpolation.NodeTaylorMatrices.SumIdentity
public import P.LocalDegreesAtPrimes.PadicLogBounds.RangeFilter
public import P.RationalPointApproximation.TruncationBounds.ZilberPinkHeightsIdentity
public import P.LocalDegreesAtPrimes.FinrankAndSaturationBounds.IsSaturatedLeMatrix

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.NodeSumRangeReflectTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction ArtinLSeries.NodeInterpolation

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

theorem logIdentity_154 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : ℕ) :
    Real.log (F.rangeFilter_28 a c n) = ((2 * n + 1 - n / k : ℕ) : ℝ) * Real.log a +
      ∑ m ∈ (Finset.range n).filter (fun m => F.mvPolynomialNeZero_3 c m ≠ F.mvPolynomialNeZero_3 c n),
        Real.log |((F.node (F.mvPolynomialNeZero_3 c n) - F.node (F.mvPolynomialNeZero_3 c m) : ℤ) : ℝ)| -
      ((2 * F.intermediateFieldFrame : ℕ) : ℝ) * ∑ v, Real.log |((F.u a (F.mvPolynomialNeZero_3 c n) v : ℤ) : ℝ)| := by
  have hne1 : ∀ m ∈ (Finset.range n).filter (fun m => F.mvPolynomialNeZero_3 c m ≠ F.mvPolynomialNeZero_3 c n),
      |((F.node (F.mvPolynomialNeZero_3 c n) - F.node (F.mvPolynomialNeZero_3 c m) : ℤ) : ℝ)| ≠ 0 := fun m hm => by
    have h := (Finset.mem_filter.1 hm).2
    have : F.node (F.mvPolynomialNeZero_3 c n) ≠ F.node (F.mvPolynomialNeZero_3 c m) := fun e => h (F.inj e).symm
    exact abs_ne_zero.2 (Int.cast_ne_zero.2 (sub_ne_zero.2 this))
  have hne2 : ∀ v, |((F.u a (F.mvPolynomialNeZero_3 c n) v : ℤ) : ℝ)| ≠ 0 := fun v =>
    abs_ne_zero.2 (Int.cast_ne_zero.2 (hu _ v))
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold NodeInjInjectiveNodeData.rangeFilter_28
  rw [Real.log_mul (mul_ne_zero (pow_ne_zero _ ha0) (Finset.prod_ne_zero_iff.2 hne1))
      (Finset.prod_ne_zero_iff.2 fun v _ => zpow_ne_zero _ (hne2 v)),
    Real.log_mul (pow_ne_zero _ ha0) (Finset.prod_ne_zero_iff.2 hne1), Real.log_pow,
    Real.log_prod hne1, Real.log_prod (fun v _ => zpow_ne_zero _ (hne2 v))]
  simp only [Real.log_zpow, Finset.mul_sum]
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

theorem matrixZModBound_9 (d : ArakelovDegree A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.intermediateFieldFrame))) :
    ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) * Real.log a +
        F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) * ∑ m ∈ (Finset.range n).filter (fun m => F.mvPolynomialNeZero_3 c m ≠ F.mvPolynomialNeZero_3 c n),
          Real.log |((F.node (F.mvPolynomialNeZero_3 c n) - F.node (F.mvPolynomialNeZero_3 c m) : ℤ) : ℝ)| -
        ∑ v, Real.log |((F.u a (F.mvPolynomialNeZero_3 c n) v : ℤ) : ℝ)| * F.zilberPinkHeightsIdentity v n ≤
      F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) * Real.log (F.rangeFilter_28 a c n) +
        A.globalImageDefect (monomialRow (F.mvPolynomialEqAeval a (F.mvPolynomialNeZero_3 c n)) (k * (2 * F.intermediateFieldFrame) - n)) (F.E.sections (k * (2 * F.intermediateFieldFrame) - n)) := by
  have he1 : 1 ≤ k * (2 * F.intermediateFieldFrame) - (n : ℕ) := by have := n.2; omega
  have he2Impl : k * (2 * F.intermediateFieldFrame) - (n : ℕ) ≤ 2 * F.E.sumR :=
    calc k * (2 * F.intermediateFieldFrame) - (n : ℕ) ≤ k * (2 * F.intermediateFieldFrame) := Nat.sub_le _ _
      _ = 2 * F.E.sumR := by rw [mulIdentity_120]; ring
  obtain ⟨cc, hc1, -, hc3⟩ := isSaturatedLeMatrix d F.E (isCoprimeInProof_11 F a (F.mvPolynomialNeZero_3 c n))
    (nodeInProof_3 F ha hu (F.mvPolynomialNeZero_3 c n)) he1 he2Impl
  have hρ : (F.E.saturatedHull (k * (2 * F.intermediateFieldFrame) - n)).rank = F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) :=
    F.E.toData.isSaturatedEqMatrixZMod _
  have hlu : ∀ v, 0 ≤ Real.log |((F.u a (F.mvPolynomialNeZero_3 c n) v : ℤ) : ℝ)| := fun v =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (hu _ v))
  have hcvImpl : ∀ v, ((2 * F.intermediateFieldFrame : ℕ) : ℝ) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) - F.zilberPinkHeightsIdentity v n ≤ cc v := fun v => by
    have h := hc1 v
    rw [F.arrIdentityIdentity v, hρ] at h
    simp only [NodeInjInjectiveNodeData.zilberPinkHeightsIdentity]
    rw [hρ]
    push_cast
    linarith
  have hsum : ∑ v, Real.log |((F.u a (F.mvPolynomialNeZero_3 c n) v : ℤ) : ℝ)| *
      (((2 * F.intermediateFieldFrame : ℕ) : ℝ) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) - F.zilberPinkHeightsIdentity v n) ≤
      A.globalImageDefect (monomialRow (F.mvPolynomialEqAeval a (F.mvPolynomialNeZero_3 c n)) (k * (2 * F.intermediateFieldFrame) - n)) (F.E.sections (k * (2 * F.intermediateFieldFrame) - n)) := by
    refine le_trans (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hcvImpl v) (hlu v)) ?_
    simpa only [nodeZModEq] using hc3
  have hsplit : ∑ v, Real.log |((F.u a (F.mvPolynomialNeZero_3 c n) v : ℤ) : ℝ)| *
      (((2 * F.intermediateFieldFrame : ℕ) : ℝ) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) - F.zilberPinkHeightsIdentity v n) =
      ((2 * F.intermediateFieldFrame : ℕ) : ℝ) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) * ∑ v, Real.log |((F.u a (F.mvPolynomialNeZero_3 c n) v : ℤ) : ℝ)| -
        ∑ v, Real.log |((F.u a (F.mvPolynomialNeZero_3 c n) v : ℤ) : ℝ)| * F.zilberPinkHeightsIdentity v n := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [logIdentity_154 F ha hu c n]
  rw [hsplit] at hsum
  linarith

def matrixZModLog (a n : ℕ) (w : Fin k) : ℝ :=
  ((2 * n + 1 - n / k : ℕ) : ℝ) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) * Real.log a +
    ((n : ℝ) / k - 1) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) * F.submoduleRatFunc w -
    ∑ v ∈ Finset.univ.erase w, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
      1 / |((F.node w - F.node v : ℤ) : ℝ)|) * F.zilberPinkHeightsIdentity v n

theorem matrixZModBound_5 (d : ArakelovDegree A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.intermediateFieldFrame))) :
    matrixZModLog F a n (F.mvPolynomialNeZero_3 c n) ≤
      F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) * Real.log (F.rangeFilter_28 a c n) +
        A.globalImageDefect (monomialRow (F.mvPolynomialEqAeval a (F.mvPolynomialNeZero_3 c n)) (k * (2 * F.intermediateFieldFrame) - n)) (F.E.sections (k * (2 * F.intermediateFieldFrame) - n)) := by
  have mulLeAdd := matrixZModBound_9 F d ha hu c n
  set w := F.mvPolynomialNeZero_3 c n with hw
  have kInProof : 0 ≤ F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) := matrixZModNonneg F (nodeInProof_3 F ha hu w) _
  have hi : ((n : ℝ) / k - 1) * F.submoduleRatFunc w ≤ ∑ m ∈ (Finset.range n).filter (fun m => F.mvPolynomialNeZero_3 c m ≠ w),
      Real.log |((F.node w - F.node (F.mvPolynomialNeZero_3 c m) : ℤ) : ℝ)| := by
    rw [univIdentity, Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.erase w)
      (g := fun m => F.mvPolynomialNeZero_3 c m) (fun m hm => Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hm).2, Finset.mem_univ _⟩)]
    refine Finset.sum_le_sum fun y hy => ?_
    have hyw : y ≠ w := Finset.ne_of_mem_erase hy
    have hNeInProof : F.node w ≠ F.node y := fun h => hyw (F.inj h).symm
    have hl : 0 ≤ Real.log |((F.node w - F.node y : ℤ) : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hNeInProof))
    rw [Finset.sum_congr rfl (g := fun _ => Real.log |((F.node w - F.node y : ℤ) : ℝ)|)
      (fun m hm => by rw [(Finset.mem_filter.1 hm).2]), Finset.sum_const, nsmul_eq_mul]
    have hcard : (((Finset.range n).filter (fun m => F.mvPolynomialNeZero_3 c m ≠ w)).filter (fun m => F.mvPolynomialNeZero_3 c m = y)).card =
        ((Finset.range n).filter (fun m => F.mvPolynomialNeZero_3 c m = y)).card := by
      congr 1
      ext m
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, fun e => hyw (h3.symm.trans e)⟩, h3⟩
    rw [hcard]
    exact mul_le_mul_of_nonneg_right (F.subLeRange c n y) hl
  have hii : ∑ v, Real.log |((F.u a w v : ℤ) : ℝ)| * F.zilberPinkHeightsIdentity v n ≤
      ∑ v ∈ Finset.univ.erase w, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|) * F.zilberPinkHeightsIdentity v n := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h1 : F.u a w w = 1 := by simp [NodeInjInjectiveNodeData.u]
    rw [h1]
    simp only [Int.cast_one, abs_one, Real.log_one, zero_mul, zero_add]
    exact Finset.sum_le_sum fun v hvImpl =>
      mul_le_mul_of_nonneg_right (F.logBound_275 ha (Finset.ne_of_mem_erase hvImpl).symm) (F.valueNonneg_23 v n)
  have hi' := mul_le_mul_of_nonneg_left hi kInProof
  unfold matrixZModLog
  linarith

end ArtinLSeries.NodeInterpolation.NodeSumRangeReflectTheory
