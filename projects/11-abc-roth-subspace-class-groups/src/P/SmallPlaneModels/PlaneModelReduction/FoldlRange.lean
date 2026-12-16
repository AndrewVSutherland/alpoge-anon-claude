import P.SmallPlaneModels.PlaneModelReduction.OverModel

noncomputable section
namespace ExplicitBounds.PlaneModelReduction
open Arithmetic Arithmetic.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

def sumMonomial_2 (P : (𝓞 K)[X][X]) : (𝓞 K)[X][X] := P.sum fun j p => monomial j (derivative p)

def sumMonomialDerivative (M : ModelInProof K δ Λ) (e c k : ℕ) (A : (𝓞 K)[X][X]) : (𝓞 K)[X][X] :=
  (e : (𝓞 K)[X][X]) * C M.R * (C M.Δ * sumMonomial_2 A - sumMonomial_2 M.g * M.B * derivative A -
    ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A) + (c : (𝓞 K)[X][X]) * C
        (derivative M.R) * C M.Δ * A

def foldlInProof (M : ModelInProof K δ Λ) (l : List (ℕ × ℕ)) (A : (𝓞 K)[X][X]) (k : ℕ) : (𝓞 K)[X][X] :=
  (l.foldl (fun q p => (sumMonomialDerivative M p.1 p.2 q.2 q.1, q.2 + 1)) (A, k)).1

def foldlRange (M : ModelInProof K δ Λ) (N m : ℕ) (A : (𝓞 K)[X][X]) : (𝓞 K)[X][X] :=
  foldlInProof M ((List.range N).flatMap fun e => (List.range m).map fun i => (e + 1, m - i)) A 0

end ExplicitBounds.PlaneModelReduction
