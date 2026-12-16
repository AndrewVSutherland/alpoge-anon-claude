module
public import P.Framework.PrimePowerFiltrations.EquivariantRules.Box

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

structure PrimesSubmoduleZModTopData where
  q₀ : Nat.Primes
  b : ℕ
  b₀ : ℕ
  b₁ : ℕ
  n : ℕ
  N : ℕ
  oneLeB : 1 ≤ b
  hMulBound_13 : 2 * b * n ≤ b₁
  hAddBound_2 : b₁ + 2 * b * n + b ≤ b₀
  hAddBound_10 : 2 * b * n + n + 4 * b ≤ b₀
  X : (k : ℕ) → MixedSampleSpace → ZMod ((q₀ : ℕ) ^ (b + 2 * b * (n - k - 1) + b₀))
  Z : MixedSampleSpace → ZMod ((q₀ : ℕ) ^ b₀)
  R : MixedSampleSpace → ZMod ((q₀ : ℕ) ^ b₁)
  unpairPair : ℕ → MixedSampleSpace → ZMod ((q₀ : ℕ) ^ b₁)
  ZcImpl : ℕ → MixedSampleSpace → ZMod ((q₀ : ℕ) ^ b₀)
  valuationIdentity_2 : IsUniformLocal fun ω => ((fun k : Fin n => X k ω), Z ω, R ω, fun j : Fin N => (unpairPair j ω, ZcImpl j ω))

namespace PrimesSubmoduleZModTopData
variable (L : PrimesSubmoduleZModTopData)

abbrev u : ℕ := (L.q₀ : ℕ) ^ L.b
abbrev s : ℕ := (L.q₀ : ℕ) ^ (2 * L.b)
abbrev B₀ : ℕ := (L.q₀ : ℕ) ^ L.b₀
abbrev M (k : ℕ) : ℕ := (L.q₀ : ℕ) ^ (2 * L.b * (L.n - k) + L.b₀)
abbrev submoduleInProof_18 (k : ℕ) : ℕ := (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)

def submoduleInProof_125 : ℕ → MixedSampleSpace → ℤ
  | 0 => lieLeNorm L.Z
  | j + 1 => fun ω => (((lieLeNorm (L.X (L.n - (j + 1))) ω + (L.s : ℤ) * submoduleInProof_125 j ω : ℤ) :
      ZMod (L.M (L.n - (j + 1)))).val : ℤ)

def factorialBound (k : ℕ) : MixedSampleSpace → ℤ := L.submoduleInProof_125 (L.n - k)

def submoduleInProof_124 (top : MixedSampleSpace → ℤ) : ℕ → MixedSampleSpace → ℤ
  | 0 => top
  | j + 1 => fun ω => (((lieLeNorm (L.X (L.n - (j + 1))) ω + (L.q₀ : ℤ) * submoduleInProof_124 top j ω : ℤ) :
      ZMod (L.submoduleInProof_18 (L.n - (j + 1)))).val : ℤ)

def small (top : MixedSampleSpace → ℤ) (k : ℕ) : MixedSampleSpace → ℤ := L.submoduleInProof_124 top (L.n - k)

def submoduleInProof_84 (k j : ℕ) : MixedSampleSpace → ℤ := if j < k then lieLeNorm (L.X j) else L.factorialBound j

def submoduleInProof_73 (c : ℤ) : MixedSampleSpace → ℤ := fun ω => c * lieLeNorm L.R ω

def submoduleInProof_97 (c : ℤ) (k j : ℕ) : MixedSampleSpace → ℤ :=
  if j < k then lieLeNorm (L.X j) else if j = L.n then lieLeNorm L.R else L.small (L.submoduleInProof_73 c) j

end PrimesSubmoduleZModTopData
end ZeroFreeHalfPlane
