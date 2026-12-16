import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Field

namespace ExplicitBounds.NatRecIntEquivNatTheory.EncodablePrimcodableTheory

open Encodable
variable {α : Type*} [Primcodable α]

def subringInProof_83 (b : ℕ) : List ℤ := (List.range (2 * b + 1)).map fun n : ℕ => (n : ℤ) - (b : ℤ)

end ExplicitBounds.NatRecIntEquivNatTheory.EncodablePrimcodableTheory

namespace ExplicitBounds.ThetaFunctions

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev FactorialCarrier (n : Type) (m : ℕ) : Type := (n → Fin m) × (n → Fin m)

end ExplicitBounds.ThetaFunctions

namespace QExpansionSystems

open Complex Module

variable {σ : Type} [Fintype σ]

def systemInProof (B : ℕ) : ℕ := (B + 1) * (B * (B ^ 2 * (B + 1) + 1) ^ B + 1)

def systemInProof_5 (B : ℕ) : ℕ := (systemInProof B + 1) ^ (B + 1)

def systemInProof_3 (B : ℕ) : ℕ :=
  (2 * (B ^ 2 * systemInProof B + 2) ^ (2 * B * systemInProof B) *
    (systemInProof_5 B + 1)) ^ 3 ^ systemInProof_5 B

def systemInProof_2 (B : ℕ) : ℕ := systemInProof_5 B + systemInProof_3 B * B

end QExpansionSystems

section
open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

def phaseInProof_4 (g : ℕ) : ℕ := 4 * 4 ^ g

def phaseInProof_5 (g : ℕ) : ℕ := (g + 3) * phaseInProof_4 g + 1

variable {g : ℕ}

def phaseInProof_7 (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M)) ^ (2 * M ^ (2 * g))

def factorialInProof_63 (g : ℕ) : ℕ := phaseInProof_5 g * ((g + 1).factorial + 10 * (g + 2) ^ 3)

def factorialInProof_13 (g M R : ℕ) : ℕ :=
  ((g + 1).factorial * (M * (10 * R) ^ (g + 1)) ^ (g + 1)) ^ phaseInProof_5 g

def factorialInProof_20 (g M R : ℕ) : ℕ :=
  phaseInProof_7 g M + factorialInProof_63 g + 2 ^ phaseInProof_5 g * factorialInProof_13 g M R +
  M ^ 2 * (2 * g + 2) * R + M ^ (2 * g * (g + 2)) + (g + 1) ^ 2

end ExplicitAbelianVarieties

end

section
open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex

variable {g : ℕ}

def factorialInProof (g : ℕ) : ℕ := 2 ^ (g + 4) * (g + 2).factorial

end ExplicitAbelianVarieties

end

namespace ExplicitBounds.ThetaFunctions

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

section
section
omit [Fintype n] [DecidableEq n]

def valuationInteger (b : FactorialCarrier n m) : (n → ℤ) × (n → ℤ) :=
  (fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ))

end

end

end ExplicitBounds.ThetaFunctions

namespace IsLeftHeightTheory

open Module Function Set

def polynomialIdentity_2 (e : ℕ → ℕ) (n : ℕ) : ℕ := n + 1 + e n ^ (e n + 1) + e n * (2 * e n + 1) ^ (e n + 1) ^ n

def bound (e : ℕ → ℕ) (n : ℕ) : ℕ := (polynomialIdentity_2 e)^[n + 1] n

end IsLeftHeightTheory

section
open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def factorialInProof_24 (g : ℕ) : ℕ :=
  8 * (g + 1).factorial + 8 * g * ((4 * (g + 1).factorial * g ^ 2 + 1) ^ g) ^ 2

end ExplicitAbelianVarieties

end

section
open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex QExpansionSystems

def towerConstantsGt (g N : ℕ) : ℕ :=
  (N ^ (2 * g) * (4 * N ^ 2)) ^ (2 * N ^ (2 * g)) + N ^ (2 * g * (g + 1)) + g * N ^ 2 +
  4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) + N ^ 2 *
    (4 * g + 8) * factorialInProof_24 g +
  N ^ (8 * (g + 1)) * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * factorialInProof_24 g)) * 4 ^ g) ^ (g +
    1)) ^ 4

end ExplicitAbelianVarieties

end

namespace QExpansionSystems

def domainInProof (A k m e : ℕ) : ℕ := (48 ^ (A + 1) * (A + 1)) ^ ((k + m + 1) * e + 5)

end QExpansionSystems

section
open ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Module

def denseInProof (g N : ℕ) : ℕ := (g + 1) * ((g + 1) * N ^ 2) ^ g

def denseInProof_4 (g N : ℕ) : ℕ :=
  N ^ g * N ^ g * ((g + 2) ^ denseInProof g N *
    ((g + 2) ^ denseInProof g N + denseInProof g N)) +
    denseInProof g N

end ExplicitAbelianVarieties

end

section
open ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open IsLeftHeightTheory Module Function Set

def depthBoundDepth (k g N : ℕ) : ℕ := N ^ (2 * g) * (g + 2) ^ k

def existsMatrixDiagonal (k g N : ℕ) : ℕ := (depthBoundDepth k g N + 1) * k + 2

def factorialInProof_75 (k g N : ℕ) : ℕ :=
  depthBoundDepth k g N + existsMatrixDiagonal k g N * N ^ (2 * g) + existsMatrixDiagonal k g N + k + 1

def transcendentalEqFinrank (e : ℕ → ℕ) (k g N : ℕ) : ℕ :=
  bound e (factorialInProof_75 k g N) + existsMatrixDiagonal k g N * N ^ (2 * g) * k + k

end ExplicitAbelianVarieties

end

section
open ExplicitBounds.NatRecIntEquivNatTheory
namespace ExplicitBounds.BotLtDvdMulTheory

open Module Real Finset

def towerConstImpl (n : ℕ) : ℕ := ((n ^ n + 1) * (2 * (n ^ n) ^ 2) + n) * (n ^ n + 1)

end ExplicitBounds.BotLtDvdMulTheory

end

section
open ExplicitBounds.NatRecIntEquivNatTheory
namespace ExplicitAbelianVarieties

open QExpansionSystems

def factorialInProof_47 (e : ℕ → ℕ) (g : ℕ) : ℕ :=
  factorialInProof g * (transcendentalEqFinrank e (denseInProof_4 g (factorialInProof g)) g (factorialInProof g)).factorial

def boundSize (e : ℕ → ℕ) (g : ℕ) : ℕ :=
  IsLeftHeightTheory.bound e (factorialInProof_75 (denseInProof_4 g (factorialInProof g)) g (factorialInProof g))

def boundSizeFactorial (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g M d : ℕ) : ℕ :=
  boundSize e g * (systemInProof_2 (factorialInProof_20 g M (4 * (g + 1).factorial)) + 1) * d +
    ∑ n ∈ Finset.range (boundSize e g), C n d

def factorialInProof_62 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := boundSizeFactorial e C g (factorialInProof_47 e g) d

end ExplicitAbelianVarieties

end

section
open ExplicitBounds.ThetaFunctions
namespace ExplicitBounds.BotLtDvdMulTheory

open Matrix Module

def factorialInProof_4 (n : ℕ) : ℕ :=
  ((2 * n ^ 2) ^ (2 * (8 * n))).factorial * (((8 * n) ^ (2 * n)).factorial * (n * (2 * n ^ 2))) + n

end ExplicitBounds.BotLtDvdMulTheory

end

section
open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open QExpansionSystems

def factorialInProof_107 (g M : ℕ) : ℕ :=
  (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) + 2 * 12 ^ (4 * (g + 1).factorial * g) +
  M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) + (g + 2) ^ 2

end ExplicitAbelianVarieties

end
