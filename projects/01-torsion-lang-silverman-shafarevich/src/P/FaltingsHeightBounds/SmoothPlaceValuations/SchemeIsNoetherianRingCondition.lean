module
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Topology.KrullDimension
public import Mathlib.RingTheory.DedekindDomain.Basic

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces.NumberFieldAbelianVarietyCondition_5
open AlgebraicGeometry

def SchemeIsNoetherianRingCondition : Prop := ∀ (X : Scheme.{0}) (R : Type) [CommRing R] [IsNoetherianRing R] [Ring.DimensionLEOne R]
  (h : X ⟶ Spec (.of R)), LocallyOfFiniteType h → CompactSpace X → topologicalKrullDim X < ⊤

end Arithmetic.AbelianHeights.SmoothPlaces.NumberFieldAbelianVarietyCondition_5
