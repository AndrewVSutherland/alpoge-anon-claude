module
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData
public import P.Framework.PrimePowerFiltrations.EquivariantRules.Box

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

structure BasisPrimesNeZeroData (b : Module.Basis D ℤ (𝓞 L)) (c : ℝ) where
  q₀ : Nat.Primes
  e : ℕ
  n : ℕ
  N : ℕ
  B₀ : ℕ
  R' : ℕ
  [neZeroInProof_15 : NeZero B₀]
  [neZeroInProof_16 : NeZero R']
  π : ℕ → 𝓞 L
  realInProof_12 : ℝ
  law : BasisOneLeCardLeHouseData b c
  oneBound_16 : 1 ≤ e
  hOneLeReal : 1 ≤ realInProof_12
  normLeHeight : ∀ k, NumberField.house (π k : L) ≤ realInProof_12
  le_u : c ^ 4 * realInProof_12 ≤ (((q₀ : ℕ) ^ e : ℕ) : ℝ)
  hRealBound_3 : c ^ 4 * realInProof_12 * (((q₀ : ℕ) ^ (2 * e * n) * R' : ℕ) : ℝ) ≤ (B₀ : ℝ)
  hPowDivisibility : (q₀ : ℕ) ^ e ∣ B₀
  X : (k : ℕ) → MixedSampleSpace → expIdentity D ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀)
  Z : MixedSampleSpace → expIdentity D B₀
  R : MixedSampleSpace → expIdentity D ((q₀ : ℕ) ^ (2 * e * n) * R')
  unpairPair : ℕ → MixedSampleSpace → expIdentity D ((q₀ : ℕ) ^ (2 * e * n) * R')
  ZcImpl : ℕ → MixedSampleSpace → expIdentity D B₀
  valuationIdentity_2 : IsUniformLocal fun ω => ((fun k : Fin n => X k ω), Z ω, R ω, fun j : Fin N => (unpairPair j ω, ZcImpl j ω))

namespace BasisPrimesNeZeroData
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c)

attribute [instance] BasisPrimesNeZeroData.neZeroInProof_15 BasisPrimesNeZeroData.neZeroInProof_16

abbrev u : ℕ := (G.q₀ : ℕ) ^ G.e
abbrev s : ℕ := (G.q₀ : ℕ) ^ (2 * G.e)
abbrev S : ℕ := (G.q₀ : ℕ) ^ (2 * G.e * G.n)
abbrev M (k : ℕ) : ℕ := (G.q₀ : ℕ) ^ (2 * G.e * (G.n - k)) * G.B₀
abbrev submoduleInProof_18 (k : ℕ) : ℕ := (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀
abbrev MatrixTraceCondition : ℕ := (G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R'

instance instNeZero (k : ℕ) : NeZero (G.M k) := ⟨Nat.mul_ne_zero (pow_ne_zero _ G.q₀.2.ne_zero) (NeZero.ne _)⟩
instance instNeZeroSubmodule (k : ℕ) : NeZero (G.submoduleInProof_18 k) := ⟨Nat.mul_ne_zero (pow_ne_zero _ G.q₀.2.ne_zero) (NeZero.ne _)⟩
instance instNeZero_4 : NeZero G.MatrixTraceCondition := ⟨Nat.mul_ne_zero (pow_ne_zero _ G.q₀.2.ne_zero) (NeZero.ne _)⟩

theorem valuePos_25 : 0 < G.B₀ := Nat.pos_of_ne_zero (NeZero.ne _)

def icoInProof (k : ℕ) : 𝓞 L := ∏ j ∈ Finset.Ico k G.n, G.π j

def equivPerm_2 : 𝓞 L := ∑ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * G.icoInProof k

def submoduleInProof_125 : ℕ → MixedSampleSpace → 𝓞 L
  | 0 => fun ω => lieLeNorm b (G.Z ω)
  | j + 1 => fun ω => lieLeNorm b (expIdentity_2 b (G.M (G.n - (j + 1)))
      (lieLeNorm b (G.X (G.n - (j + 1)) ω) + (G.s : 𝓞 L) * submoduleInProof_125 j ω))

def factorialBound (k : ℕ) : MixedSampleSpace → 𝓞 L := G.submoduleInProof_125 (G.n - k)

def submoduleInProof_124 (top : MixedSampleSpace → 𝓞 L) : ℕ → MixedSampleSpace → 𝓞 L
  | 0 => top
  | j + 1 => fun ω => lieLeNorm b (expIdentity_2 b (G.submoduleInProof_18 (G.n - (j + 1)))
      (lieLeNorm b (G.X (G.n - (j + 1)) ω) + G.π (G.n - (j + 1)) * submoduleInProof_124 top j ω))

def small (top : MixedSampleSpace → 𝓞 L) (k : ℕ) : MixedSampleSpace → 𝓞 L := G.submoduleInProof_124 top (G.n - k)

def submoduleInProof_84 (k j : ℕ) : MixedSampleSpace → 𝓞 L := if j < k then fun ω => lieLeNorm b (G.X j ω) else G.factorialBound j

def submoduleInProof_73 (c₀ : ℤ) : MixedSampleSpace → 𝓞 L := fun ω => (c₀ : 𝓞 L) * lieLeNorm b (G.R ω)

def submoduleInProof_97 (c₀ : ℤ) (k j : ℕ) : MixedSampleSpace → 𝓞 L :=
  if j < k then fun ω => lieLeNorm b (G.X j ω) else if j = G.n then fun ω => lieLeNorm b (G.R ω) else G.small (G.submoduleInProof_73 c₀) j

end BasisPrimesNeZeroData
end ZeroFreeHalfPlane.Field
