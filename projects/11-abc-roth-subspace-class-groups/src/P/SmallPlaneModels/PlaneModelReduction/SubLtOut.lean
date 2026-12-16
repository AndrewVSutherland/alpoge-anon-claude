import P.SmallPlaneModels.PlaneModelReduction.ExistsExpChar

section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField
open scoped WithZero

namespace ExplicitBounds.FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
open Classical in
def subLt (x h : F) : Fin p → F :=
  if hu : ∃! c : Fin p → F, h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ) then hu.exists.choose else 0

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
def subLtOut (x h : F) : F := subLt p x h ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩

end ExplicitBounds.FunctionFieldDifferentials
