import P.SmallPlaneModels.DifferentialsAndResidues.Submodule2

section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField
open scoped WithZero

namespace ExplicitBounds.FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

def algebraMapInProof_26 (P : valuationSubringInProof k F) (g : F) : ℕ → F
  | 0 => g
  | n + 1 => (algebraMapInProof_26 P g n - algebraMap k F (P.ev (algebraMapInProof_26 P g n))) / P.u

def valuationIdentityToNat (P : valuationSubringInProof k F) (g : F) : k :=
  let N : ℕ := (-P.valuationIdentity g).toNat + 1
  P.ev (algebraMapInProof_26 P (g * P.u ^ N) (N - 1))

variable (k) in
def existsPresheafStalk (x : F) (P : valuationSubringInProof k F) (h : F) : k := valuationIdentityToNat P (h * derivationRatFunc k P.u x)

end ExplicitBounds.FunctionFieldDifferentials
