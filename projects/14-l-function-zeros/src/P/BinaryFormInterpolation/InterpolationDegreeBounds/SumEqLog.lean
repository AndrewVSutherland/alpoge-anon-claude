module

public import P.LocalDegreesAtPrimes.PadicLogBounds.MatrixZModLog

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.NodeSumRangeReflectTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction ArtinLSeries.NodeInterpolation

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

theorem sumIdentity_428 (M : ℕ) (f : ℕ → Fin k → ℝ) :
    ∑ c : Fin k, ∑ n : Fin M, f n (F.mvPolynomialNeZero_3 c n) = ∑ w, ∑ n : Fin M, f n w :=
  calc ∑ c : Fin k, ∑ n : Fin M, f n (F.mvPolynomialNeZero_3 c n) = ∑ n : Fin M, ∑ c : Fin k, f n (F.mvPolynomialNeZero_3 c n) :=
        Finset.sum_comm
    _ = ∑ n : Fin M, ∑ w, f n w := Finset.sum_congr rfl fun n _ => sumIdentity_303 F (fun w => f n w) n
    _ = ∑ w, ∑ n : Fin M, f n w := Finset.sum_comm

theorem sumEqLog_4 (a : ℕ) :
    ∑ w, ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), matrixZModLog F a n w =
      k * (Real.log a * ∑ n : Fin (k * (2 * F.intermediateFieldFrame)),
          ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n)) +
        (∑ w, F.submoduleRatFunc w) * (∑ n : Fin (k * (2 * F.intermediateFieldFrame)), (((n : ℕ) : ℝ) / k - 1) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n)) -
        ∑ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
          1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), F.zilberPinkHeightsIdentity v n := by
  have e : ∑ w, ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), matrixZModLog F a n w =
      ∑ _w : Fin k, ∑ n : Fin (k * (2 * F.intermediateFieldFrame)),
          ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) * Real.log a +
        ∑ w : Fin k, ∑ n : Fin (k * (2 * F.intermediateFieldFrame)),
          (((n : ℕ) : ℝ) / k - 1) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) * F.submoduleRatFunc w -
        ∑ w : Fin k, ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), ∑ v ∈ Finset.univ.erase w,
          (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
            F.zilberPinkHeightsIdentity v n := by
    simp only [matrixZModLog, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ _w : Fin k, ∑ n : Fin (k * (2 * F.intermediateFieldFrame)),
      ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) * Real.log a =
      k * (Real.log a * ∑ n : Fin (k * (2 * F.intermediateFieldFrame)),
        ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  have h2 : ∑ w : Fin k, ∑ n : Fin (k * (2 * F.intermediateFieldFrame)),
      (((n : ℕ) : ℝ) / k - 1) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) * F.submoduleRatFunc w =
      (∑ w, F.submoduleRatFunc w) * ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), (((n : ℕ) : ℝ) / k - 1) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun n _ => by ring
  have h3 : ∑ w : Fin k, ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), ∑ v ∈ Finset.univ.erase w,
      (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
        F.zilberPinkHeightsIdentity v n =
      ∑ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
          1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), F.zilberPinkHeightsIdentity v n := by
    calc _ = ∑ w : Fin k, ∑ v ∈ Finset.univ.erase w,
          (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
            ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), F.zilberPinkHeightsIdentity v n :=
          Finset.sum_congr rfl fun w _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ v : Fin k, ∑ w ∈ Finset.univ.erase v,
          (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
            ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), F.zilberPinkHeightsIdentity v n :=
          Finset.sum_comm' fun w v => by simp [Finset.mem_erase, ne_comm]
      _ = _ := Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
  rw [e, h1, h2, h3]

end ArtinLSeries.NodeInterpolation.NodeSumRangeReflectTheory
