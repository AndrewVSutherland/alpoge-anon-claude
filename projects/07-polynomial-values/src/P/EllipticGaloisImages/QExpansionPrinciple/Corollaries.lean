module
public import P.EllipticGaloisImages.QExpansionPrinciple.ZModPeriodPairCondition

@[expose] public section

namespace Corollaries

open UpperHalfPlane ModularGroup
open scoped MatrixGroups

def corollariesInProof_17 (c : ℕ) : Finset SL(2, ℤ) :=
  if c = 0 then {1, -1, S * T, -(S * T), T⁻¹ * S, -(T⁻¹ * S)} else {1, -1, S, -S}

theorem upperHalfPlaneIdentity_2 : upperHalfPlane 0 = UpperHalfPlane.ρ := by
  apply UpperHalfPlane.ext
  simp [upperHalfPlane, UpperHalfPlane.ρ, Complex.ext_iff]

theorem iffReduceIteModularGroup (c : ℕ) (U : SL(2, ℤ)) :
    U • upperHalfPlane c = upperHalfPlane c ↔ U ∈ corollariesInProof_17 c := by
  by_cases hc : c = 0
  · subst hc
    rw [upperHalfPlaneIdentity_2]
    simp only [corollariesInProof_17, ↓reduceIte]
    exact ModularGroup.stabilizer_ρ
  · have h : upperHalfPlane c = UpperHalfPlane.I := by simp [upperHalfPlane, hc]
    rw [h]
    simp only [corollariesInProof_17, hc, ↓reduceIte]
    exact ModularGroup.stabilizer_I

theorem cardBound_25 (c : ℕ) : (corollariesInProof_17 c).card ≤ 6 := by
  unfold corollariesInProof_17
  split_ifs
  · exact Finset.card_le_six
  · exact Finset.card_le_four.trans (by norm_num)

theorem oneMembership (c : ℕ) : 1 ∈ corollariesInProof_17 c := by
  unfold corollariesInProof_17
  split_ifs <;> simp

end Corollaries
