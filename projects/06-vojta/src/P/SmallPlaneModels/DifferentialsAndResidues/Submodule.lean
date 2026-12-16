module
public import P.SmallPlaneModels.DifferentialsAndResidues.Canon2
public import P.SmallPlaneModels.DifferentialsAndResidues.Canon
public import P.SmallPlaneModels.DifferentialsAndResidues.KOfEquivEquiv

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField
open scoped WithZero

namespace FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
variable (k) in
def CoeffSubfieldCondition (x : F) : Prop := Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
variable (k) in
open Classical in
def derivationRatFunc (x : F) : Derivation k F F :=
  if h : ∃ d : Derivation k F F, d x = 1 then h.choose else 0

variable (k) in
def valuationIdentity_12 (x : F) (P : valuationSubringInProof k F) : ℤ := P.valuationIdentity (derivationRatFunc k P.u x)

variable (k) in
open Classical in
def supportValuationSubring (x : F) : Dv k F :=
  if h : (Function.support fun P : valuationSubringInProof k F => valuationIdentity_12 k x P).Finite then Finsupp.ofSupportFinite _ h
  else 0

variable (k) in
def submoduleInProof_62 (x : F) (n : ℕ) : Submodule k F := pImpl ((n : ℤ) • supportValuationSubring k x)

end FunctionFieldDifferentials
