module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ']

def subInProof_33 (t : Matrix κ' κ O) (S : T.Sub (κ × D)) : T.Sub (κ' × D) := S.map (idealMemAdjoin ω t)

def subInProof_70 (t : Matrix κ' κ O) (S : T.Sub (κ' × D)) : T.Sub (κ × D) := S.comap (idealMemAdjoin ω t)

def subInProof_36 [DecidableEq κ] (a : O) (S : T.Sub (κ × D)) : T.Sub (κ × D) :=
  subInProof_33 T ω (a • (1 : Matrix κ κ O)) S

def SubCondition_2 [DecidableEq κ] (S : T.Sub (κ × D)) : Prop := ∀ a : O, subInProof_36 T ω a S ≤ S

def matrixInProof_337 {α β : Type} [DecidableEq β] (e : α ≃ β) : Matrix β α ℤ := fun b a => if e a = b then 1 else 0

def IdealSpanCondition_2 (P : ℕ) (ε : ℕ → O) : Prop :=
  ∀ N : ℕ, ε N * ε N - ε N ∈ Ideal.span {(P : O) ^ N} ∧ ε (N + 1) - ε N ∈ Ideal.span {(P : O) ^ N}

def SubCondition (ε : ℕ → O) (u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ], u κ ∈ T.C (κ × D) ∧ ∀ N : ℕ,
    u κ ⊔ T.scale N (T.o.pow (κ × D)) = subInProof_36 T ω (ε N) (T.o.pow (κ × D)) ⊔ T.scale N (T.o.pow (κ × D))

end ZeroFreeHalfPlane.Field
