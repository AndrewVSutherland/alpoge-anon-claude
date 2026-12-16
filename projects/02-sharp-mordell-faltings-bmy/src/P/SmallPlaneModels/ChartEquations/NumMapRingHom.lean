module
public import P.SmallPlaneModels.ChartEquations.RangeCoeff

@[expose] public section

noncomputable section

open Polynomial IntermediateField
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

structure SubgroupZModOnePointZModPairAddData (κ : Type) (R : Type) [CommRing R] where
  G : R[X][Y]
  π : R[X]
  b : R
  ρ : R
  numInProof : R
  D : R[X]
  num : κ → R[X][Y]
  wt : κ → ℕ

structure NumData (κ : Type) (N : ℕ) (R : Type) [CommRing R] where
  χ : κ → R[X][Y]
  τ : (κ → Fin N) → R[X]

variable {κ : Type} {N : ℕ} {R S : Type} [CommRing R] [CommRing S]

namespace SubgroupZModOnePointZModPairAddData

variable (L : SubgroupZModOnePointZModPairAddData κ R)

def toFunAdditive (f : R →+* S) : SubgroupZModOnePointZModPairAddData κ S where
  G := L.G.map (mapRingHom f)
  π := L.π.map f
  b := f L.b
  ρ := f L.ρ
  numInProof := f L.numInProof
  D := L.D.map f
  num c := (L.num c).map (mapRingHom f)
  wt := L.wt

def toAffinePoint_8 : R[X] := C L.numInProof * (L.π - C L.b)

def coordImpl {K : Type} [Field K] [Algebra R K] (x : K) : K := aeval x L.toAffinePoint_8

def valueImpl {K : Type} [Field K] [Algebra R K] (x y : K) (c : κ) : K :=
  aevalAeval x y (L.num c) / aeval (L.coordImpl x) L.D ^ L.wt c

structure UnitNumData (n m : ℕ) : Prop where
  numInProof_2 : CoeffNatDegreeCondition n L.G
  numInProof_3 : CoeffNatDegreeCondition m L.π
  unit : L.ρ * L.numInProof = 1

end SubgroupZModOnePointZModPairAddData

namespace NumData

variable (t : NumData κ N R)

def toFunAdditive (f : R →+* S) : NumData κ N S where
  χ c := (t.χ c).map (mapRingHom f)
  τ γ := (t.τ γ).map f

def matrixInProof_74 : Set R := (⋃ c, rangeCoeff_4 (t.χ c)) ∪ ⋃ γ, biUnionSupport (t.τ γ)

structure MonicEqnRangeNumData [Fintype κ] (L : SubgroupZModOnePointZModPairAddData κ R) (n m : ℕ) : Prop where
  monic : ∀ c, CoeffNatDegreeCondition (n * m) (t.χ c)
  eqn : ∀ c, L.G ∣ ∑ j ∈ Finset.range (n * m + 1), C (((t.χ c).coeff j).comp L.toAffinePoint_8) * L.num c ^ j *
    C (L.D.comp L.toAffinePoint_8) ^ (L.wt c * (n * m - j))
  trace : ∀ γ, t.τ γ * L.D ^ (∑ c, L.wt c * γ c) =
    (rangeCoeff_5 n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)

structure ValuationConditionConjCondition [Fintype κ] {k K : Type} [Field k] [Field K] [Algebra k K] (t : NumData κ N k) (T : K)
    (u : κ → K) : Prop where
  eqn : ∀ c, aevalAeval T (u c) (t.χ c) = 0
  trace : ∀ γ : κ → Fin N, Algebra.trace k⟮T⟯ K (∏ c, u c ^ (γ c : ℕ)) = aeval (AdjoinSimple.gen k T) (t.τ γ)

end NumData

end Arithmetic.CurveReduction
