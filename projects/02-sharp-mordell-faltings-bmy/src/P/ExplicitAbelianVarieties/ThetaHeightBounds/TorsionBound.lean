import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.NumberTheory.NumberField.Basic
import P.ExplicitAbelianVarieties.ThetaConstants.TowerConst

section
open ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open NumberField Matrix Module Polynomial Real

variable {g M H n : ℕ} {K : Type} [Field K] [NumberField K]

def flatMapComputableGt (b k : ℕ) : List (List ℤ) :=
  (fun L => L.flatMap fun l => (EncodablePrimcodableTheory.subringInProof_83 b).map (· :: l))^[k] [[]]

end ExplicitAbelianVarieties

end

section
open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

def factorialInProof_26 (d : ℕ) : ℕ := 2 * (d + 1) ^ 2 * (d + 1).factorial

def factorialInProof_15 (g k N : ℕ) : ℕ := ((2 * (N ^ 2 * k ^ 2) ^ 2 * k) ^ (2 * g)).factorial

def boundInProof (e : ℕ → ℕ) (n r : ℕ) : ℕ := IsLeftHeightTheory.bound e (n * (n + 2) ^ n + r * n + r + n + 1)

def formInProof_2 (n : ℕ) : ℕ := (n * (n + 2) ^ n + 1) * (n * ((n + 2) ^ n * ((n + 2) ^ n + n))) + 1

end ExplicitAbelianVarieties

end

section
open ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Module

def denseInProof_7 (g k N d : ℕ) : ℕ :=
  2 * d * (N ^ (2 * g)) ^ d + denseInProof g (2 * k * (d * N ^ 2)) + g

def boundInProof_3 (e : ℕ → ℕ) (N d n : ℕ) : ℕ :=
  (boundInProof e n (formInProof_2 n * d + 1) + n * n) * (d * N ^ 2)

def factorialInProof_58 (g d n c s : ℕ) : ℕ :=
  d * ((formInProof_2 n * d + 1) * (c + (g + 1) * (3 * d * factorialInProof_26 d)) +
  formInProof_2 n * ((4 ^ g + 1) * d + d * factorialInProof_26 d + 1) + s) +
    ((4 ^ g + 1) * d + d * factorialInProof_26 d)

end ExplicitAbelianVarieties

end

namespace ExplicitAbelianVarieties

open Finset QExpansionSystems

def systemInProof_4 (g N : ℕ) : ℕ := systemInProof_2 (domainInProof (towerConstantsGt g N) 8 (4 * (g + 1)) (4 ^ g))

def factorialInProof_11 (t : ℕ) : ℕ := denseInProof t (2 * (t * t)) ^ 2

def factorialInProof_50 (t : ℕ) : ℕ := (8 ^ (2 * t)).factorial * (t * 16)

variable (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ)

def rangeFactorial_6 (t : ℕ) : ℕ := 2 * (∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * factorialInProof g
  let d := factorialInProof_15 g k N
  boundInProof_3 e N d (denseInProof_7 g k N d)).factorial

def rangeFactorial_2 (t : ℕ) : ℕ := ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * factorialInProof g
  let d := factorialInProof_15 g k N
  let n := denseInProof_7 g k N d
  (2 * 3 ^ factorialInProof_58 g d n (systemInProof_4 g N) (∑ m ∈ range (boundInProof e n (formInProof_2 n * d + 1)),
    C m 1) + 1) ^ n *
    (k * N * k) ^ (2 * g)

def descendedBlowupData (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  let c := (factorialInProof_11 (G + x.1 + rangeFactorial_6 e (G + x.1))).factorial
  (x.1 * x.1 * c, x.2 * (rangeFactorial_2 e C (G + x.1) + (c * x.1) ^ G * (c * x.1) ^ G + 1))

def torsionBoundImpl (g d : ℕ) : ℕ :=
  let G := 8 * g * factorialInProof_50 (g + d)
  ((descendedBlowupData e C G)^[G + 1] (1, 1)).2

end ExplicitAbelianVarieties

section
open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

def factorialInProof_6 (g : ℕ) : ℕ := 2 * ((4 ^ g + 1) * denseInProof_4 g 2).factorial

end ExplicitAbelianVarieties

end

section
open ExplicitBounds.NatRecIntEquivNatTheory
namespace ExplicitAbelianVarieties

open QExpansionSystems

def evalIdentityFixCut (e : ℕ → ℕ) (g : ℕ) : ℕ := factorialInProof_47 e g * factorialInProof_6 g

end ExplicitAbelianVarieties

end

section
open ExplicitBounds ExplicitBounds.ThetaFunctions ExplicitBounds.BotLtDvdMulTheory
namespace ExplicitAbelianVarieties

open Matrix Module NumberField

def factorialInProof_21 (n : ℕ) : ℕ :=
  (32 ^ (2 * (32 * n))).factorial * ((8 ^ (2 * n)).factorial * (n * 16)) + (32 * n + 2)

end ExplicitAbelianVarieties

end

section
open ExplicitBounds
namespace ExplicitAbelianVarieties

open NumberField IntermediateField Finset

def factorialRange_2 (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  let D := BotLtDvdMulTheory.factorialInProof_4 (factorialInProof_21 b + ∑ g ∈ range (32 * b + 1), M g)
  D + ∑ g ∈ range (32 * b + 1), (M g ^ g * M g ^ g * (M g ^ g * M g ^ g) + ∑ d ∈ range (D + 1),
    C g d)

def factorialRange (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  factorialRange_2 (evalIdentityFixCut e) fun g => boundSizeFactorial e C g (evalIdentityFixCut e g)

end ExplicitAbelianVarieties

end

section
open ExplicitBounds ExplicitBounds.ThetaFunctions ExplicitBounds.BotLtDvdMulTheory
namespace ExplicitAbelianVarieties

open NumberField Module Real

def factorialTowerConst (n : ℕ) : ℕ :=
  BotLtDvdMulTheory.factorialInProof_4 n + BotLtDvdMulTheory.towerConstImpl (BotLtDvdMulTheory.factorialInProof_4 n)

end ExplicitAbelianVarieties

end

namespace RealInnerProductSpaceRealInnerSmulTheory

open RealInnerProductSpace Module Matrix

def factorialInProof_25 (t : ℕ) : ℕ := (t.factorial * (t * t + 1) ^ t).factorial

def linearIndependentFintypeCardLe (t : ℕ) : ℕ := (2 * t * (t + 2) ^ t + 1) ^ t

def factorialInProof_10 (t : ℕ) : ℕ := 2 * linearIndependentFintypeCardLe t * (linearIndependentFintypeCardLe t).factorial

def factorialInProof_17 (t : ℕ) : ℕ :=
  t.factorial * (factorialInProof_10 t * (t * (factorialInProof_25 t * (factorialInProof_10 t * (t + 2) ^ t) *
    (t + 2) ^ t)) + 1) ^ t

end RealInnerProductSpaceRealInnerSmulTheory

namespace RealInnerProductSpaceRealInnerSmulTheory

open RealInnerProductSpace Module Matrix

variable {R V : Type} [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
  {t c : ℕ}

def factorialInProof_54 (t : ℕ) : ℕ := t.factorial *
  (factorialInProof_10 t * (t * (factorialInProof_25 t * t * (factorialInProof_10 t * (t + 2) ^ t) *
    (t + 2) ^ t)) + 1) ^ t

end RealInnerProductSpaceRealInnerSmulTheory

section
open ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Module NumberField

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {g M H : ℕ}
  {P : Matrix (Fin g) κ ℂ}

def sumInProof_5 (g M H : ℕ) : ℕ :=
  ((flatMapComputableGt ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum ^
  (M ^ g * M ^ g * (M ^ g * M ^ g))

end ExplicitAbelianVarieties

end

namespace ExplicitAbelianVarieties

open Matrix RealInnerProductSpaceRealInnerSmulTheory Polynomial

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
  {j' : Matrix κ' κ' ℝ} {E : Matrix κ κ ℤ} {E' : Matrix κ' κ' ℤ} {g h : ℕ}

def factorialInProof_56 (t : ℕ) : ℕ :=
  t * t * (factorialInProof_25 (t * t) * t.factorial * factorialInProof_10 (t * t)) ^ 2 + t

end ExplicitAbelianVarieties

section
open ExplicitBounds ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.BotLtDvdMulTheory
namespace ExplicitAbelianVarieties

open NumberField Module
open scoped IntermediateField

def factorialInProof_33 (n : ℕ) : ℕ := (2 ^ n).factorial * n

def factorialInProof_38 (n : ℕ) : ℕ := factorialInProof_33 n + (n.factorial ^ ((factorialInProof_33 n ^ factorialInProof_33 n + 1) *
  (2 * (factorialInProof_33 n ^ factorialInProof_33 n) ^ 2)) * 2 ^ factorialInProof_33 n + 2) ^ factorialInProof_33 n

end ExplicitAbelianVarieties

end

section
open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

def actionInProof_2 (B B' : ℕ) : ℕ := B * (B * B + B' + 1)

end ExplicitAbelianVarieties

end

section
open ExplicitBounds
namespace ExplicitAbelianVarieties

open Module

def framesInProof (b k : ℕ) : ℕ := 16 * k * denseInProof b (16 * k) * k

def framesInProof_2 (b n k B : ℕ) : ℕ :=
  (((16 * k) ^ (2 * b) * B + 1) ^ denseInProof b (16 * k)) ^ 2 *
    (actionInProof_2 B (denseInProof b (16 * k) * actionInProof_2 B B) + 1) * n +
      (16 * k) ^ (2 * b) * B + denseInProof b (16 * k) + actionInProof_2 B B * n + n

end ExplicitAbelianVarieties

end

namespace StarRingStarSubalgebraTheory

open Matrix

variable {R : Type} [Ring R] [StarRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

def toRowsInProof (N : ℕ) : ℕ := ((2 ^ 2 ^ (N + 1) + 1) ^ 2 * (N + 1)) ^ 2 ^ N ^ 2

end StarRingStarSubalgebraTheory

section
open ExplicitBounds ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.ThetaFunctions ExplicitBounds.BotLtDvdMulTheory
namespace ExplicitAbelianVarieties

section
open Matrix Module NumberField

def towerConstFactorial_2 (b n : ℕ) : ℕ :=
  factorialInProof_21 b + n + 3 ^ (BotLtDvdMulTheory.towerConstImpl (factorialInProof_21 b) * (n * n.factorial + n + 1))

end

end ExplicitAbelianVarieties

end

section
open ExplicitBounds
namespace ExplicitAbelianVarieties.AckCondition

open NumberField RealInnerProductSpaceRealInnerSmulTheory StarRingStarSubalgebraTheory

def sumInProof_2 (H : ℕ) : ℕ :=
  ((flatMapComputableGt ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum

def towerConstFactorial (b n E : ℕ) : ℕ :=
  let Y := BotLtDvdMulTheory.towerConstImpl E * (towerConstFactorial_2 b n * (towerConstFactorial_2 b n).factorial + towerConstFactorial_2 b n +
    1)
  toRowsInProof ((sumInProof_2 (3 ^ (E * (1 + Y) + E)) + 1) ^ E + 16 * b) + 3 ^ (E * (1 + Y) + E)

def factorialInProof_30 (t : ℕ) : ℕ := (t * t).factorial * (t * t * (t * t) + 1) ^ (t * t) +
  (factorialInProof_17 (t * t)).factorial * (factorialInProof_17 (t * t)).factorial

def factorialInProof_52 (t : ℕ) : ℕ :=
  t * t.factorial * t.factorial * t.factorial * factorialInProof_10 (t * t * (t * t)) +
    (t * t * (t * t) + t * t.factorial)

def factorialInProof_42 (t : ℕ) : ℕ := (factorialInProof_54 (factorialInProof_52 t)).factorial * t.factorial * t.factorial

def factorialInProof_43 (t : ℕ) : ℕ := factorialInProof_42 (t + (16 ^ t) ^ t * 16)

def factorialInProof_12 (b S : ℕ) : ℕ := factorialInProof_43 (factorialInProof_30 (S + 16 * b) + 2 * b)

def ackCondition_2 (t : ℕ) : ℕ := ((2 * t + 1) ^ t) ^ (t + 2)

def ackConditionFactorial (t : ℕ) : ℕ := ackCondition_2 (factorialInProof_56 t) + t * t

def ackCondition (n : ℕ) : ℕ := n * ((2 * n) ^ n * (2 * n) ^ n + n * (2 ^ n * 2 ^ n + n))

def ackCondition_7 (n : ℕ) : ℕ := 3 ^ (ackCondition (n + 8) + n)

def factorialInProof_44 (b S k : ℕ) : ℕ :=
  ackCondition_7 (factorialTowerConst (b + 8 + k.factorial) + S +
    (9 * b + (ackConditionFactorial (S + 16 * b + k)).factorial))

def factorialTowerConst_2 (b n S t : ℕ) : ℕ :=
  let D := (((16 * t) ^ 2) ^ (2 * b)).factorial * b + (16 * t) ^ 2
  let B := D + 3 ^ (BotLtDvdMulTheory.towerConstImpl D * (n * n.factorial + n + 1)) + (BotLtDvdMulTheory.factorialInProof_4
    (b + t) +
    3 ^ (BotLtDvdMulTheory.towerConstImpl (BotLtDvdMulTheory.factorialInProof_4 (b + t)) * (n * n.factorial + n + 1))) +
      (factorialInProof_44 b S t + (b + b + 1 + t))
  B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + ackCondition B

def factorialInProof_22 (b n S : ℕ) : ℕ :=
  let k := (factorialInProof_12 b S).factorial
  let B := factorialTowerConst_2 b n S (framesInProof b k)
  let D := framesInProof_2 b n k B + n * B * (2 * framesInProof b k ^ 2) + B
  let H := 3 ^ (D * D)
  (H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)

def rangeFactorial_4 (b S k : ℕ) : ℕ := ∑ g ∈ .range (b + 1),
  let Y := factorialTowerConst (b + 8 * factorialInProof_6 g + k.factorial) + factorialInProof_44 b S k +
    (g + g + 1 + 8 * factorialInProof_6 g)
  sumInProof_5 g (8 * factorialInProof_6 g) (3 ^ (ackCondition Y + Y)) * 2 ^ k.factorial ^ (g + g)

def sumInProof_8 (n : ℕ) : ℕ := sumInProof_2 (factorialInProof_38 n) * n ^ sumInProof_2 (factorialInProof_38 n)

def rangeFactorialFactorial (b n S : ℕ) : ℕ :=
  rangeFactorial_4 b S (factorialInProof_12 b S) * sumInProof_8 (3 ^ (2 * b * (2 * b)) + n + 3)

end ExplicitAbelianVarieties.AckCondition

end

section
open ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.ThetaFunctions ExplicitBounds.BotLtDvdMulTheory
namespace ExplicitAbelianVarieties

open NumberField Module

variable {g M d m B : ℕ} {C : ℕ → ℕ}

def rangeSum_3 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g n : ℕ) : ℕ :=
  factorialTowerConst n + factorialTowerConst n * ((List.range (factorialTowerConst n + 1)).map
    (factorialInProof_62 e C g)).sum

def rangeSum (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (x : ℕ × ℕ × ℕ) : ℕ :=
  rangeSum_3 e C (8 * x.1) (x.1 + factorialInProof_47 e (8 * x.1) + x.2.1) +
    rangeSum_3 e C x.1 (x.1 + factorialInProof_47 e x.1 + x.2.1 + x.2.2)

end ExplicitAbelianVarieties

end

namespace PosDefSeparatedTheory

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ]

def adjInProof_2 (t : ℕ) : ℕ := (t + 2) ^ (2 * t)

def adjInProof (t ρ : ℕ) : ℕ := (t * (ρ + 1) * (2 * (2 * t * (ρ + 1) + 1) ^ t)) ^ 2

end PosDefSeparatedTheory

section
open ExplicitBounds.NatRecIntEquivNatTheory
namespace PosDefSeparatedTheory

open Matrix

def posDefInProof_14 (t : ℕ) : ℕ := t * t * (t + adjInProof_2 t)

def posDefInProof_4 (t : ℕ) : ℕ :=
  adjInProof t ((1 + t ^ 2 + (2 + adjInProof t (2 * t * (t + adjInProof_2 t)))) *
    posDefInProof_14 t)

def posDefInProof_3 (t : ℕ) : ℕ := (t * posDefInProof_4 t + 1) ^ (2 * posDefInProof_4 t + 1) ^ (t * (t * t))

def posDefInProof_6 (t : ℕ) : ℕ :=
  adjInProof t (posDefInProof_14 t + t * t * (posDefInProof_3 t * posDefInProof_3 t * posDefInProof_14 t))

end PosDefSeparatedTheory

end

namespace RealInnerProductSpaceRealInnerSmulTheory

open RealInnerProductSpace Module

def factorialInProof_84 (t : ℕ) : ℕ := PosDefSeparatedTheory.posDefInProof_6 (t + (t * factorialInProof_10 t) ^ 2)

end RealInnerProductSpaceRealInnerSmulTheory

section
open ExplicitBounds.NatRecIntEquivNatTheory
namespace ExplicitAbelianVarieties

open Matrix RealInnerProductSpaceRealInnerSmulTheory RealInnerProductSpace

def factorialInProof_19 (t : ℕ) : ℕ :=
  t * t + t * t + (t.factorial ^ 4 + t.factorial ^ 4 * factorialInProof_10 (t * t))

def factorialInProof_94 (t : ℕ) : ℕ := factorialInProof_84 (factorialInProof_19 t) * t

end ExplicitAbelianVarieties

end

namespace ExplicitAbelianVarieties

open Matrix

def factorialInProof_98 (t : ℕ) : ℕ := factorialInProof_94 (t + ((16 ^ t) ^ t) ^ 2 * t.factorial)

end ExplicitAbelianVarieties

section
open ExplicitBounds.NatRecIntEquivNatTheory
namespace ExplicitAbelianVarieties

open Matrix


def factorialInProof_112 (t : ℕ) : ℕ :=
  factorialInProof_98 t + t.factorial * (t.factorial * factorialInProof_98 t + 1) ^ t

end ExplicitAbelianVarieties

end

namespace ExplicitAbelianVarieties

variable {β D S : ℕ → ℕ}

namespace AckCondition

def factorialInProof_86 (b S k : ℕ) : ℕ := factorialInProof_112 (factorialInProof_30 (S + 16 * b) + k + 2 * b)

end AckCondition

end ExplicitAbelianVarieties
