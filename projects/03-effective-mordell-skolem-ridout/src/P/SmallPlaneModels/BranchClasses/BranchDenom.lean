module
public import P.SmallPlaneModels.ChartEquations.NumMapRingHom
public import P.SmallPlaneModels.ChartEquations.LogConditionLeafData
public import P.SmallPlaneModels.ChartEquations.IrredProxyEquiv

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

abbrev ValuationSubringNeZeroUnitGermData (g : ℕ) : Type := {k : ℕ // k ∈ Finset.Icc 4 (8 * (8 * g - 8) + 2)}

abbrev branchInProof (g k : ℕ) : ℕ := (2 * k - 1) * (g - 1)

abbrev BranchCarrier (g : ℕ) : Type := Σ k : ValuationSubringNeZeroUnitGermData g, Fin (branchInProof g k.1)

abbrev BranchCarrierCarrier (g : ℕ) : Type := BranchCarrier g ⊕ Bool

structure BasisBranchData : Type 1 where
  σ : DepTauCardDepData
  β : DPosEtaTopIrredData σ
  basis : BranchCarrier σ.g → σ.mvPowerSeries_2
  hBasisIdentity : ∀ i, σ.wt (basis i) = i.1.1

namespace BasisBranchData

variable (s : BasisBranchData)

abbrev ArithmeticCarrierCarrier : Type := s.σ.Γ ⊕ ArithmeticCarrier_5 (Fin s.β.r)

abbrev branchInProof_2 : ℕ := s.σ.irredInProof * s.β.d + 1

def opensInProof_2 : s.ArithmeticCarrierCarrier → s.σ.Γ := Sum.elim id fun _ => s.σ.chartSize

def elimInProof_23 : s.ArithmeticCarrierCarrier → ℕ := Sum.elim (fun _ => 1) fun _ => s.β.d

def elimInProof_83 : BranchCarrierCarrier s.σ.g → ℕ := Sum.elim (fun i => i.1.1) fun _ => 0

end BasisBranchData

structure CoreBranchComputableGtBranchData (s : BasisBranchData) (R : Type) [CommRing R] where
  core : s.σ.EqnNumUnitIrredCases → R
  branch : s.β.CoeffValueInverseIrredCases → R
  left : ∀ k : ValuationSubringNeZeroUnitGermData s.σ.g, Fin (branchInProof s.σ.g k.1) → ArithmeticCarrier_4 (k.1 * s.σ.irredInProof ^ 2) → R
  U : R
  hSizeLeN : R
  q : R
  computableGt_4 : R
  polynomialMvPolynomial_7 : s.ArithmeticCarrierCarrier → R[X][Y]
  denom : s.ArithmeticCarrierCarrier → R[X]
  hSizeLeN_5 : s.ArithmeticCarrierCarrier → R[X]
  hNBound_2 : s.ArithmeticCarrierCarrier → ℕ

namespace CoreBranchComputableGtBranchData

variable {s : BasisBranchData} {R S : Type} [CommRing R] [CommRing S] (b : CoreBranchComputableGtBranchData s R)

def toFunAdditive (f : R →+* S) : CoreBranchComputableGtBranchData s S where
  core l := f (b.core l)
  branch l := f (b.branch l)
  left k a c := f (b.left k a c)
  U := f b.U
  hSizeLeN := f b.hSizeLeN
  q := f b.q
  computableGt_4 := f b.computableGt_4
  polynomialMvPolynomial_7 η := (b.polynomialMvPolynomial_7 η).map (mapRingHom f)
  denom η := (b.denom η).map f
  hSizeLeN_5 η := (b.hSizeLeN_5 η).map f
  hNBound_2 := b.hNBound_2

abbrev kerEqIdeal (c : s.σ.Γ) : R[X][Y] := DepTauCardDepData.kerEqIdeal b.core c

abbrev polynomialMvPolynomial_4 (c : s.σ.Γ) (t : s.σ.mvPowerSeries_2) : R[X][Y] := DepTauCardDepData.polynomialMvPolynomial_4 b.core c t

abbrev valueImpl (i : Fin s.β.r) : R := DPosEtaTopIrredData.valueInProof b.branch i

def matrixIdentity_3 (q : arithmeticAbelianHeights_3 (Fin s.β.r)) : R := (b.valueImpl q.1 - b.valueImpl q.2.1) * b.branch (.inverse q.2.2.1 q.2.2.2)

def mvPolynomialZMod : s.ArithmeticCarrierCarrier → R[X] := Sum.elim (fun _ => X) fun _ => DPosEtaTopIrredData.monomialCoeff b.branch

def valuationLtOne_4 : s.ArithmeticCarrierCarrier → R := Sum.elim (fun _ => 0) fun v => b.valueImpl v.1.2.1

def finrankExp_2 : s.ArithmeticCarrierCarrier → R := Sum.elim (fun _ => 1) fun v => b.valueImpl v.1.2.2 - b.valueImpl v.1.2.1

def elimBranch : s.ArithmeticCarrierCarrier → R := Sum.elim (fun _ => 1) fun v => b.branch (.inverse v.1.2.2 v.1.2.1)

def toAffinePoint_8 (η : s.ArithmeticCarrierCarrier) : R[X] := C (b.elimBranch η) * (b.mvPolynomialZMod η - C (b.valuationLtOne_4 η))

def inlDerivative : s.ArithmeticCarrierCarrier → R[X][Y]
  | .inl c => derivative (b.kerEqIdeal c) ^ s.σ.irredInProof
  | .inr v => C ((arithmeticInProof_43 b.matrixIdentity_3 v).comp (b.toAffinePoint_8 (.inr v)))

def fieldIdentity (sc : BranchCarrierCarrier s.σ.g → R) (η : s.ArithmeticCarrierCarrier) : SubgroupZModOnePointZModPairAddData (BranchCarrierCarrier s.σ.g) R where
  G := b.kerEqIdeal (s.opensInProof_2 η)
  π := b.mvPolynomialZMod η
  b := b.valuationLtOne_4 η
  ρ := b.finrankExp_2 η
  numInProof := b.elimBranch η
  D := b.denom η
  num c := C (C (sc c)) * match c with
    | .inl i => b.polynomialMvPolynomial_4 (s.opensInProof_2 η) (s.basis i) * b.polynomialMvPolynomial_7 η ^ i.1.1
    | .inr true => b.inlDerivative η
    | .inr false => Y
  wt := s.elimInProof_83

structure LeadingDenominatorCondition : Prop where
  core : DepTauCardDepData.Core b.core
  branch : DPosEtaTopIrredData.AnalyticOnNhdSubfieldCondition b.branch b.core
  independent : ∀ k, DepTauCardDepData.LinearIndependentAdjoinCondition b.core (fun a => s.basis ⟨k, a⟩) (b.left k)
  hMulEqOne : b.U * b.hSizeLeN = 1
  hComputableGtEqOne : b.q * b.computableGt_4 = 1
  nonzero : ∀ η, CoeffCondition_11 (b.hNBound_2 η) (b.hSizeLeN_5 η) (b.denom η)
  polynomialMvPolynomial_7 : ∀ η, b.kerEqIdeal (s.opensInProof_2 η) ∣
    b.polynomialMvPolynomial_7 η * (derivative (b.kerEqIdeal (s.opensInProof_2 η)) ^ s.σ.irredInProof * C (derivative (b.mvPolynomialZMod η))) -
      C (C (b.finrankExp_2 η)) * b.inlDerivative η * C ((b.denom η).comp (b.toAffinePoint_8 η))

end CoreBranchComputableGtBranchData

structure LinesBranchData (s : BasisBranchData) (φ : Type) where
  lines : φ → Set s.ArithmeticCarrierCarrier
  ε : φ → ℕ
  cardDepLe : ∀ f, ε f ≤ 1
  A : ℕ

structure PadicValNatData (s : BasisBranchData) (φ : Type) (R : Type) [CommRing R] where
  scale : φ → BranchCarrierCarrier s.σ.g → R
  table : φ → s.ArithmeticCarrierCarrier → NumData (BranchCarrierCarrier s.σ.g) s.branchInProof_2 R

namespace PadicValNatData

variable {s : BasisBranchData} {φ R S : Type} [CommRing R] [CommRing S] (t : PadicValNatData s φ R)

def toFunAdditive (f : R →+* S) : PadicValNatData s φ S where
  scale c i := f (t.scale c i)
  table c η := (t.table c η).toFunAdditive f

def LeadingDenominatorCondition (c : LinesBranchData s φ) (b : CoreBranchComputableGtBranchData s R) : Prop :=
  ∀ f, ∀ η ∈ c.lines f, (t.table f η).MonicEqnRangeNumData (b.fieldIdentity (t.scale f) η) s.σ.irredInProof (s.elimInProof_23 η)

def cardLeN (c : LinesBranchData s φ) (b : CoreBranchComputableGtBranchData s R) (f : φ) : Set R :=
  insert (b.computableGt_4 ^ c.ε f) (⋃ η ∈ c.lines f, (t.table f η).matrixInProof_74)

end PadicValNatData

end Arithmetic.CurveReduction
