module

public import P.BinaryFormInterpolation.NodeTaylorMatrices.DegLeRange
public import P.BinaryFormInterpolation.NodeTaylorMatrices.DegBound
public import P.BinaryFormInterpolation.NodeTaylorMatrices.DegBound2

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ResidueGeometry

variable {A : ArithmeticGaussianGeometry} {k : ℕ}

theorem degBoundInProof_4 (d : ArakelovDegree A) (hk : 1 ≤ k) (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (h₀ : E.subalgebraMvPolynomial (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : PrimeNeZeroCondition_2 E s W) (n : ℤ) :
    d.deg (subInProof_20 E s n (2 * ∑ v, s v + 1)) +
        ∑ v, ∑ i ∈ Finset.range (s v), d.deg ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) -
        12 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (FiniteMassSubmoduleSystem.rank (W (n - 3)) - FiniteMassSubmoduleSystem.rank (W (n + 2))) -
        36 * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ)) ≤
      d.deg (subInProof_20 E s (n + 1) (3 * ∑ v, s v + 1)) := by
  have h := ValuationSubringOverCondition_2.degBoundInProof_15 d hk E h₀ hW n
  rw [show 2 * ∑ v, s v + 1 + ∑ v, s v = 3 * ∑ v, s v + 1 by ring] at h
  have hsum : ∑ p : (Σ v, Fin (s v)), d.deg ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) =
      ∑ v, ∑ i ∈ Finset.range (s v), d.deg ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i => d.deg ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ))) (s v)]
    refine Finset.sum_congr rfl fun i _ => ?_
    norm_num
  rw [hsum] at h
  exact h

end ZeroFreeHalfPlane
