module
public import P.GaloisPrimeEstimates.PrimeDigitElements.SignIdentityWittVectorCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData.ZeroHomSizeLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c)

def comapDistinct (k : ℕ) : Fin k ⊕ Fin (G.n - k) → ℕ := Sum.elim (fun a => a) (fun j => k + 1 + j)

abbrev ZModCarrier_2 (k : ℕ) : Type := (a : {i : Fin G.n // (i : ℕ) < k}) → expIdentity D (G.submoduleInProof_18 a.1)

abbrev ZModCarrier_3 (k : ℕ) : Type :=
  ((a : {i : Fin G.n // k < (i : ℕ)}) → expIdentity D (G.submoduleInProof_18 a.1)) × expIdentity D G.B₀ × expIdentity D G.MatrixTraceCondition

def low (k : ℕ) (ω : MixedSampleSpace) : ZModCarrier_2 G k := fun a => G.X a.1 ω

def high (k : ℕ) (ω : MixedSampleSpace) : ZModCarrier_3 G k := (fun a => G.X a.1 ω, G.Z ω, G.R ω)

def elimSubmodule_3 (k : ℕ) : Fin k ⊕ Fin (G.n - k) → ℕ := Sum.elim (fun a => G.submoduleInProof_18 a) (fun j => G.M (k + 1 + j))

instance instNeZeroElimSubmodule (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : NeZero (elimSubmodule_3 G k γ) := by
  rcases γ with a | j
  · exact G.instNeZeroSubmodule _
  · exact G.instNeZero _

def submoduleZMod_28 (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : MixedSampleSpace → expIdentity D (elimSubmodule_3 G k γ) :=
  fun ω => expIdentity_2 b (elimSubmodule_3 G k γ) (G.submoduleInProof_84 k (comapDistinct G k γ) ω)

def elimSubmodule_2 (k : ℕ) : Fin k ⊕ Fin (G.n - k) → ℕ :=
  Sum.elim (fun a => G.submoduleInProof_18 a) (fun j => if k + 1 + (j : ℕ) < G.n then G.submoduleInProof_18 (k + 1 + j) else G.MatrixTraceCondition)

instance instNeZeroElimSubmodule_2 (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : NeZero (elimSubmodule_2 G k γ) := by
  rcases γ with a | j
  · exact G.instNeZeroSubmodule _
  · simp only [elimSubmodule_2, Sum.elim_inr]
    split_ifs
    · exact G.instNeZeroSubmodule _
    · exact G.instNeZero_4

def submoduleZMod_32 (c₀ : ℤ) (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : MixedSampleSpace → expIdentity D (elimSubmodule_2 G k γ) :=
  fun ω => expIdentity_2 b (elimSubmodule_2 G k γ) (G.submoduleInProof_97 c₀ k (comapDistinct G k γ) ω)

end ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData.ZeroHomSizeLeTheory
