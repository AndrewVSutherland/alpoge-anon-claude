module
public import P.EntropyEstimates.ShiftedEntropyInequality.SqrtPolynomial
public import P.WittLinearExtension.TeichmullerWords.EvalEqZero

@[expose] public section

noncomputable section

namespace ArtinLSeries.Filter

open ArtinLSeries.ProjectiveLineCones

open Classical in
def onePointZMod_16 (p : ℕ) : Finset (OnePoint (ZMod p)) := Finset.univ.image fun v : Fin 3 => SpecAlgebraicClosureCarrier.idealInclusion p (mulEqZero v)

open Classical in
def idealInclusion_2 (p : ℕ) (x : OnePoint (ZMod p)) : Fin 3 :=
  if x = SpecAlgebraicClosureCarrier.idealInclusion p (mulEqZero 0) then 0 else if x = SpecAlgebraicClosureCarrier.idealInclusion p (mulEqZero 1) then 1 else 2

end ArtinLSeries.Filter
