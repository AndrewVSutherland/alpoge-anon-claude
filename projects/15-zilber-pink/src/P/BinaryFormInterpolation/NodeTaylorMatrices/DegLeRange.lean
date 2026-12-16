module

public import P.BinaryFormInterpolation.NodeTaylorMatrices.SupportMonomialData
public import P.BinaryFormInterpolation.NodeTaylorMatrices.SubIdentity

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ResidueGeometry

variable {A : ArithmeticGaussianGeometry} {k : ℕ}

theorem matrixEqSupportMonomial_8 (e : ℕ) : intMatrixCast ℚ (BinaryForms.coordImpl ℤ e 0) = BinaryForms.monomialRow ((0 : ℚ), (1 : ℚ)) e := by
  ext u j
  by_cases h : (j : ℕ) = 0
  · simp [BinaryForms.coordImpl, BinaryForms.monomialRow, h]
  · simp [BinaryForms.coordImpl, BinaryForms.monomialRow, h, zero_pow h]

theorem submoduleSystemFin (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : A.IsStepGenerated (subInProof_20 E s n e) :=
  ArithmeticGaussianGeometry.submoduleSystemSub fun v => ArithmeticGaussianGeometry.subInProof_16 _ (ArithmeticGaussianGeometry.submoduleSystem fun _ => (E.fin v).2 _)

theorem degLeRange (d : ArakelovDegree A) (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (h₀ : E.subalgebraMvPolynomial (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : PrimeNeZeroCondition_2 E s W) {N : ℕ} (hN : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) (N * s v)) (t : ℕ) :
    d.deg (subInProof_20 E s ((N : ℤ) - t) (3 * ∑ v, s v + 1)) -
        ((3 * ∑ v, s v + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * ∑ v, s v + 1) : ℝ)) * Real.log 2 ≤
      ∑ i ∈ Finset.range (∑ v, s v),
          d.deg ((E.ringHomBound (0, 1)).step ((((N : ℤ) - t - 3) * (∑ v, s v : ℕ) + i : ℤ) : ℝ)) +
        d.deg (subInProof_20 E s ((N : ℤ) - t) (2 * ∑ v, s v + 1)) := by
  set sg := ∑ v, s v with hsg
  have key := degLeRange_2 d (q := sg) (r := 3 * sg + 1) (by omega)
    (submoduleSystemFin E s ((N : ℤ) - t) (3 * sg + 1))
  have htail := subIdentity_31 E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := sg) (by omega)
  have h3 : 3 * sg + 1 - sg = 2 * sg + 1 := by omega
  have hdegImpl : d.deg (subInProof_59 sg (subInProof_20 E s ((N : ℤ) - t) (3 * sg + 1))) =
      d.deg (subInProof_20 E s ((N : ℤ) - t) (2 * sg + 1)) := by
    rw [htail, h3]
  have hgr : ∀ i ∈ Finset.range sg, d.deg (subInProof_27 i (subInProof_20 E s ((N : ℤ) - t) (3 * sg + 1))) =
      d.deg ((E.ringHomBound (0, 1)).step ((((N : ℤ) - t - 3) * (sg : ℕ) + i : ℤ) : ℝ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hte := subIdentity_31 E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := i) (by omega)
    have logHeightLeFinrank := submoduleSystemEqStep E h₀ hW hN t (e := 3 * sg + 1 - i) (by omega)
    simp only [subInProof_27, ArithmeticGaussianGeometry.rationalImage, hte, matrixEqSupportMonomial_8, logHeightLeFinrank]
    congr 2
    simp only [← hsg]
    push_cast [Nat.cast_sub (show i ≤ 3 * sg + 1 by omega)]
    ring
  rw [hdegImpl, Finset.sum_congr rfl hgr] at key
  push_cast at key ⊢
  linarith

end ZeroFreeHalfPlane
