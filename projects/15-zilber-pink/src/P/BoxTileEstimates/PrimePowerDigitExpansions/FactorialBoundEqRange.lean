module
public import P.BoxTileEstimates.PrimePowerDigitExpansions.Small

@[expose] public section

open scoped BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

namespace PrimesSubmoduleZModTopData
variable (L : PrimesSubmoduleZModTopData)

theorem valueNonneg_245 {q : ℕ} [NeZero q] (X : MixedSampleSpace → ZMod q) (ω : MixedSampleSpace) : 0 ≤ lieLeNorm X ω ∧ lieLeNorm X ω < q := by
  simp only [lieLeNorm]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt (X ω)⟩

private theorem addEqSum_4 {k : ℕ} (hk : k < L.n) : (L.M k : ℤ) = (L.s : ℤ) * (L.M (k + 1) : ℤ) := by
  simp only [M, s]
  push_cast
  rw [← pow_add]
  congr 1
  have : L.n - k = (L.n - (k + 1)) + 1 := by omega
  rw [this]
  ring

theorem rangeIdentity_301 (j : ℕ) (hj : j ≤ L.n) (ω : MixedSampleSpace) :
    L.submoduleInProof_125 j ω = (∑ i ∈ Finset.range j, (L.s : ℤ) ^ i * lieLeNorm (L.X (L.n - j + i)) ω +
      (L.s : ℤ) ^ j * lieLeNorm L.Z ω) % (L.M (L.n - j) : ℤ) := by
  induction j with
  | zero =>
    simp only [submoduleInProof_125, Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add, Nat.sub_zero]
    have h1 : (L.M L.n : ℤ) = (((L.q₀ : ℕ) ^ L.b₀ : ℕ) : ℤ) := by simp [M]
    rw [h1]
    have h2 := valueNonneg_245 L.Z ω
    exact (Int.emod_eq_of_lt h2.1 h2.2).symm
  | succ j ih =>
    have hj' : j ≤ L.n := by omega
    have hlt : L.n - (j + 1) < L.n := by omega
    simp only [submoduleInProof_125]
    rw [ZMod.val_intCast, ih hj']
    have hM : (L.M (L.n - (j + 1)) : ℤ) = (L.s : ℤ) * (L.M (L.n - j) : ℤ) := by
      rw [L.addEqSum_4 hlt]
      congr 3
      omega
    rw [hM]
    set S := ∑ i ∈ Finset.range j, (L.s : ℤ) ^ i * lieLeNorm (L.X (L.n - j + i)) ω + (L.s : ℤ) ^ j * lieLeNorm L.Z ω
    have hreImpl : lieLeNorm (L.X (L.n - (j + 1))) ω + (L.s : ℤ) * (S % (L.M (L.n - j) : ℤ)) =
        (lieLeNorm (L.X (L.n - (j + 1))) ω + (L.s : ℤ) * S) +
          ((L.s : ℤ) * (L.M (L.n - j) : ℤ)) * (-(S / (L.M (L.n - j) : ℤ))) := by
      rw [Int.emod_def]
      ring
    rw [hreImpl, Int.add_mul_emod_self_left]
    congr 1
    rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.add_zero]
    have hidx : ∀ i ∈ Finset.range j, (L.s : ℤ) ^ (i + 1) * lieLeNorm (L.X (L.n - (j + 1) + (i + 1))) ω =
        (L.s : ℤ) * ((L.s : ℤ) ^ i * lieLeNorm (L.X (L.n - j + i)) ω) := by
      intro i _
      rw [show L.n - (j + 1) + (i + 1) = L.n - j + i by omega]
      ring
    rw [Finset.sum_congr rfl hidx, ← Finset.mul_sum]
    simp only [S, Nat.add_zero]
    ring

theorem addMulEmodSelfLeftEq {a a' : ℕ} (h : a = a') (ω : MixedSampleSpace) : lieLeNorm (L.X a) ω = lieLeNorm (L.X a') ω := by
  subst h
  rfl

theorem factorialBoundEqRange (ω : MixedSampleSpace) :
    L.factorialBound 0 ω = (∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * lieLeNorm (L.X k) ω + (L.s : ℤ) ^ L.n * lieLeNorm L.Z ω) %
      (L.M 0 : ℤ) := by
  unfold factorialBound
  rw [Nat.sub_zero, L.rangeIdentity_301 L.n le_rfl ω]
  have hM : L.M (L.n - L.n) = L.M 0 := by rw [Nat.sub_self]
  rw [hM]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L.addMulEmodSelfLeftEq (show L.n - L.n + i = i by omega) ω]

end PrimesSubmoduleZModTopData
end ZeroFreeHalfPlane
