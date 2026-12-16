module
public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub
import P.BinaryFormInterpolation.BinaryFormHeights.EraseSub

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.SubIsGaloisTheory.SumUnivOneIInfLeTheory
open ArithmeticProofFramework RadialMetricAction ResidueGeometry
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {k : ℕ}

theorem sumBound_63 (E : h.SupportMonomialDataMatrixExtData k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.SubAntiAntitoneErrData E s W) (hk : 1 ≤ k) (n : ℤ) :
    FiniteMassSubmoduleSystem.rank (IsGaloisSubTheory.subInProof_20 E s n (2 * ∑ v, s v + 1)) ≤ (2 * ∑ v, s v + 1) * FiniteMassSubmoduleSystem.rank (W (n - 3)) := by
  classical
  have hstepImpl : ∀ (v : Fin k) (m : ℤ) (i : ℕ), i < s v →
      FiniteMassSubmoduleSystem.rank ((E.z v).step ((m : ℝ) * s v - i)) ≤ FiniteMassSubmoduleSystem.rank (W (m - 2)) := by
    intro v m i hi
    apply FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe
    have h1 : (E.z v).step ((m : ℝ) * s v - i) ≤ (E.z v).step (((m - 1 : ℤ) : ℝ) * s v) := by
      apply (E.z v).anti
      have : (i : ℝ) ≤ s v := by exact_mod_cast hi.le
      push_cast
      nlinarith
    have h2 := hW.ge v (m - 1)
    rw [show m - 1 - 1 = m - 2 by ring] at h2
    exact h1.trans h2
  have hsum : ∀ m : ℤ, n - 1 ≤ m →
      ∑ v, ∑ i ∈ Finset.range (s v), FiniteMassSubmoduleSystem.rank ((E.z v).step ((m : ℝ) * s v - i)) ≤
        (∑ v, (s v : ℝ)) * FiniteMassSubmoduleSystem.rank (W (n - 3)) := by
    intro m hm
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    calc ∑ i ∈ Finset.range (s v), FiniteMassSubmoduleSystem.rank ((E.z v).step ((m : ℝ) * s v - i))
        ≤ ∑ i ∈ Finset.range (s v), FiniteMassSubmoduleSystem.rank (W (n - 3)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact (hstepImpl v m i (Finset.mem_range.mp hi)).trans (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (hW.anti (by omega)))
      _ = (s v : ℝ) * FiniteMassSubmoduleSystem.rank (W (n - 3)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbot : FiniteMassSubmoduleSystem.rank (IsGaloisSubTheory.subInProof_20 E s (n - 2) 1) ≤ FiniteMassSubmoduleSystem.rank (W (n - 3)) := by
    let v0 : Fin k := ⟨0, hk⟩
    have hle : IsGaloisSubTheory.subInProof_20 E s (n - 2) 1 ≤ IsGaloisSubTheory.subInProof_26 E v0 ((n - 2) * s v0) 1 := iInf_le _ v0
    refine (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe hle).trans ?_
    unfold IsGaloisSubTheory.subInProof_26
    rw [BinaryForms.ComapEqTruncTheory.subInfBotEq (BinaryForms.ComapEqTruncTheory.comapSubmoduleEqBot_2 (BinaryForms.matrixNeZero_2 (E.det v0) 1)), BinaryForms.sumIdentity_7,
      Fin.sum_univ_one]
    apply FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe
    have h2 := hW.ge v0 (n - 2)
    rw [show n - 2 - 1 = n - 3 by ring] at h2
    convert h2 using 2
    push_cast
    simp
  have h1 := IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory.sumLeRange E s (n - 1) (∑ v, s v + 1)
  have h2 := IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory.sumLeRange E s (n - 2) 1
  rw [show n - 1 + 1 = n by ring] at h1
  rw [show n - 2 + 1 = n - 1 by ring, show 1 + ∑ v, s v = ∑ v, s v + 1 by ring] at h2
  rw [show 2 * ∑ v, s v + 1 = ∑ v, s v + 1 + ∑ v, s v by ring]
  have h3 := hsum n (by omega)
  have h4 := hsum (n - 1) le_rfl
  push_cast at h1 h2 h3 h4 ⊢
  nlinarith

end ZeroFreeHalfPlane.Field.SubIsGaloisTheory.SumUnivOneIInfLeTheory
