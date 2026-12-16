import P.NumberFieldAbc.DenominatorBounds.LogHeight
import P.AbcPolynomialMethod.WittCoordinatePolynomials.Point

section

noncomputable section
namespace Arithmetic.V.valuationInProof
open IsWeightedHomogeneousLogHeightTheory AbcStatement NumberField Height MvPolynomial Module

structure System : Type 1 where
  σ : Type
  ν : Type
  B : Type
  [leadInProof_10 : Fintype σ]
  [leadInProof_12 : DecidableEq σ]
  [leadInProof_11 : Fintype ν]
  [leadInProof_15 : DecidableEq ν]
  [leadInProof_13 : Fintype B]
  [leadInProof_14 : DecidableEq B]
  β : σ ⊕ ν → B
  ρ : ν → MvPolynomial (σ ⊕ ν) ℤ
  homogeneous : ∀ i, ∃ k : B → ℕ, (ρ i).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k

attribute [instance] System.leadInProof_10 System.leadInProof_12 System.leadInProof_11 System.leadInProof_15 System.leadInProof_13
    System.leadInProof_14

namespace System
variable (S : System)

abbrev LeadInlCarrier (lead : S.B → S.σ) : Type := {s : S.σ // lead (S.β (.inl s)) ≠ s}

structure ModelInProof (lead : S.B → S.σ) : Type 1 where
  P : Pair
  X : S.σ ⊕ S.ν → P.K
  zero : ∀ i, aeval X (S.ρ i) = 0
  jacobian : (Matrix.of fun i j => aeval X (pderiv (.inr j) (S.ρ i))).det ≠ 0
  leadEqSubmatrix : ∀ s, X (.inl (lead (S.β (.inl s)))) = 1
  inlEqValueNonpos_2 : ∀ b, P.x b = 1 ∨ ∃ l, P.x b = X l
  coord : ∀ l, X l = 0 ∨ ∃ b, P.x b = X l
  free : Fin P.n ≃ S.LeadInlCarrier lead
  dual : ∀ j s, P.aevalEqPolynomial j (X (.inl s)) = if (free j).1 = s then 1 else 0

def ModelInProof.gen {S : System} {lead : S.B → S.σ} (M : S.ModelInProof lead) (l : S.σ ⊕ S.ν) :
    Algebra.adjoin ℚ (Set.range M.X) :=
  ⟨M.X l, Algebra.subset_adjoin (Set.mem_range_self l)⟩

end System

open System

end Arithmetic.V.valuationInProof
