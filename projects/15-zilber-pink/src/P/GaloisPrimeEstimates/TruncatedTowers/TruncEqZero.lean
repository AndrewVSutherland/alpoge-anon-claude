module
public import P.GaloisPrimeEstimates.TruncatedTowers.Trunc

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

namespace ZeroFreeHalfPlane

variable {g : TendstoFinsetSumCondition} {Lp : ℕ}

theorem TowerConstantsImpl.truncIdentity_7 (t : TowerConstantsImpl g Lp) {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ t.n) :
    ∃ l : ℕ, (∀ i, l ≤ i → i < l + Lp → (t.trunc r).f i = (t.trunc (r - 1)).f i + 1) ∧
      ∀ i, (i < l ∨ l + Lp ≤ i) → (t.trunc r).f i = (t.trunc (r - 1)).f i := by
  classical
  have hex : ∃ i, t.finiteTypeEqSpec i < r := ⟨g.K, by rw [t.zero g.K le_rfl]; omega⟩
  have hlt : ∀ i, i < Nat.find hex → r ≤ t.finiteTypeEqSpec i := fun i hi => not_lt.mp (Nat.find_min hex hi)
  have hgeImpl : ∀ i, Nat.find hex ≤ i → t.finiteTypeEqSpec i < r := fun i hi =>
    lt_of_le_of_lt (t.anti hi) (Nat.find_spec hex)
  have hn : t.n = t.finiteTypeEqSpec 0 := rfl
  have hLp : Lp ≤ Nat.find hex := by
    by_contra h
    push_neg at h
    have h1 := hgeImpl (Nat.find hex) le_rfl
    have h2 := t.flat (Nat.find hex) h
    omega
  refine ⟨Nat.find hex - Lp, fun i h1 h2 => ?_, fun i h => ?_⟩
  · have a1 := hlt i (by omega)
    have a2 := hgeImpl (i + Lp) (by omega)
    simp only [TowerConstantsImpl.trunc, Nat.min_def]
    split_ifs <;> omega
  · rcases h with h | h
    · have a1 := hlt i (by omega)
      have a2 := hlt (i + Lp) (by omega)
      simp only [TowerConstantsImpl.trunc, Nat.min_def]
      split_ifs <;> omega
    · have a1 := hgeImpl i (by omega)
      have a2 : t.finiteTypeEqSpec (i + Lp) ≤ t.finiteTypeEqSpec i := t.anti (by omega)
      simp only [TowerConstantsImpl.trunc, Nat.min_def]
      split_ifs <;> omega

theorem TowerConstantsImpl.truncLeR (t : TowerConstantsImpl g Lp) (r i : ℕ) : (t.trunc r).f i ≤ r := by
  simp only [TowerConstantsImpl.trunc]
  omega

theorem TowerConstantsImpl.truncEqZero (t : TowerConstantsImpl g Lp) (i : ℕ) : (t.trunc 0).f i = 0 := by
  simp only [TowerConstantsImpl.trunc]
  omega

end ZeroFreeHalfPlane
