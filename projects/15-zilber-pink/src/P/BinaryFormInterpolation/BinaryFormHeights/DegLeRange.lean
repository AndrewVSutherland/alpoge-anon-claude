module
public import P.BinaryFormInterpolation.BinaryFormHeights.ClogClogMonoRight
public import P.BinaryFormInterpolation.BinaryFormHeights.SubIdentity
public import P.BinaryFormInterpolation.BinaryFormHeights.SubmoduleSystemEqStep
public import P.BinaryFormInterpolation.BinaryFormHeights.SupportMonomialData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry
namespace IsGaloisSubTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {k : ℕ}

theorem degLeRange {c : ℝ}
    (hG : ∀ {r q : ℕ}, q ≤ r → ∀ {G : h.W.M.Sub (Fin r)}, h.W.IsStepGenerated G →
      h.onePoint G - c * ((r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2) ≤
        ∑ i ∈ Finset.range q, h.onePoint (subInProof_27 h i G) + h.onePoint (subInProof_59 h q G))
    (E : h.SupportMonomialDataMatrixExtData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit} (hW : h.SubAntiAntitoneErrData E s W)
    {N : ℕ} (hN : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) (N * s v)) (t : ℕ) :
    h.onePoint (subInProof_20 E s ((N : ℤ) - t) (3 * ∑ v, s v + 1)) -
        c * (((3 * ∑ v, s v + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * ∑ v, s v + 1) : ℝ)) * Real.log 2) ≤
      ∑ i ∈ Finset.range (∑ v, s v),
          h.onePoint ((E.ringHomBound (0, 1)).step ((((N : ℤ) - t - 3) * (∑ v, s v : ℕ) + i : ℤ) : ℝ)) +
        h.onePoint (subInProof_20 E s ((N : ℤ) - t) (2 * ∑ v, s v + 1)) := by
  set sg := ∑ v, s v with hsg
  have key := hG (r := 3 * sg + 1) (q := sg) (by omega) (submoduleSystemFin E s ((N : ℤ) - t) (3 * sg + 1))
  have htail := subIdentity_31 E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := sg) (by omega)
  have h3 : 3 * sg + 1 - sg = 2 * sg + 1 := by omega
  have hdegImpl : h.onePoint (subInProof_59 h sg (subInProof_20 E s ((N : ℤ) - t) (3 * sg + 1))) =
      h.onePoint (subInProof_20 E s ((N : ℤ) - t) (2 * sg + 1)) := by
    rw [htail, h3]
  have hgr : ∀ i ∈ Finset.range sg, h.onePoint (subInProof_27 h i (subInProof_20 E s ((N : ℤ) - t) (3 * sg + 1))) =
      h.onePoint ((E.ringHomBound (0, 1)).step ((((N : ℤ) - t - 3) * (sg : ℕ) + i : ℤ) : ℝ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hte := subIdentity_31 E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := i) (by omega)
    have logHeightLeFinrank := submoduleSystemEqStep E h₀ hW hN t (e := 3 * sg + 1 - i) (by omega)
    simp only [subInProof_27, hte, toFEqSupportMonomial, logHeightLeFinrank]
    congr 3
    simp only [← hsg]
    push_cast [Nat.cast_sub (show i ≤ 3 * sg + 1 by omega)]
    ring
  rw [hdegImpl, Finset.sum_congr rfl hgr] at key
  exact key

end IsGaloisSubTheory
end ZeroFreeHalfPlane.Field
