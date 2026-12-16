module
public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub
public import P.BinaryFormInterpolation.BinaryFormHeights.LogLeToF
public import P.BinaryFormInterpolation.BinaryFormHeights.SumBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry
namespace SubIsGaloisTheory
open IsGaloisSubTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {k : ℕ}

theorem directSumSubmodulesLeSum (hk : 1 ≤ k) (E : h.SupportMonomialDataMatrixExtData k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.SubAntiAntitoneErrData E s W) (n : ℤ) :
    FiniteMassSubmoduleSystem.rank ((subInProof_20 E s n (2 * ∑ v, s v + 1)).directSum
        (BinaryForms.piSubspace fun p : (Σ v, Fin (s v)) => (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ))) ≤
      ((3 * ∑ v, s v + 1 : ℕ) : ℝ) * FiniteMassSubmoduleSystem.rank (W (n - 3)) := by
  have hstepImpl : ∀ p : (Σ v, Fin (s v)),
      (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ) ≤ W (n - 3) := by
    intro p
    have h1 : (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ) ≤ (E.z p.1).step ((n : ℝ) * s p.1) := by
      refine (E.z p.1).anti ?_
      have hp : ((p.2 : ℕ) : ℝ) + 1 ≤ s p.1 := by exact_mod_cast p.2.isLt
      push_cast
      linarith
    exact h1.trans ((hW.ge p.1 n).trans (hW.anti (by omega)))
  rw [FiniteMassSubmoduleSystem.rank_directSum, BinaryForms.sumIdentity_7]
  have h1 := SumUnivOneIInfLeTheory.sumBound_63 E hW hk n
  have h2 : ∑ p : (Σ v, Fin (s v)), FiniteMassSubmoduleSystem.rank ((E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)) ≤
      ∑ _p : (Σ v, Fin (s v)), FiniteMassSubmoduleSystem.rank (W (n - 3)) :=
    Finset.sum_le_sum fun p _ => FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (hstepImpl p)
  have h3 : ∑ _p : (Σ v, Fin (s v)), FiniteMassSubmoduleSystem.rank (W (n - 3)) = (∑ v, s v : ℕ) * FiniteMassSubmoduleSystem.rank (W (n - 3)) := by
    simp [Finset.sum_const, Fintype.card_sigma]
  push_cast at h1 h2 h3 ⊢
  linarith

end SubIsGaloisTheory
end ZeroFreeHalfPlane.Field
