import P.EffectiveAbelianVarieties.EtaleCoordinates.FoundationsLemmas
import P.EffectiveAbelianVarieties.EtaleCoordinates.AlgSmulPointsData
import P.EffectiveAbelianVarieties.EtaleCoordinates.ProductMapOfId
import P.EffectiveAbelianVarieties.EtaleCoordinates.RangeIdentity
import P.EffectiveAbelianVarieties.EtaleCoordinates.MvPolynomialEqAeval
import P.EffectiveAbelianVarieties.EtaleCoordinates.OpensDimCondition
import P.EffectiveAbelianVarieties.EtaleCoordinates.AllData
import P.EffectiveAbelianVarieties.EtaleCoordinates.PullbackAssoc
import P.EffectiveAbelianVarieties.EtaleCoordinates.SubmoduleCondition

namespace TotalDegreeMatrixCondition.DiffNegOneZsmulTheory

open AllData Matrix Complex Filter Topology Polynomial
open submoduleInProof_12 (SubmoduleCondition_40)
variable {ν ι A : Type} [Fintype ν] [Fintype ι] [AddCommGroup A]

structure RankMatrixCondition (π : (ν → ℂ) →+ A) (f : (ν → ℂ) → ι → ℂ) : Prop where
  gEqInl : Function.Surjective π
  diff : Differentiable ℂ f
  ne : ∀ z, f z ≠ 0
  inj : ∀ z w, SubmoduleCondition_40 (f z) (f w) ↔ π z = π w
  imm : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  existsValuationSubringAlgebraMap : ∃ K, IsCompact K ∧ ∀ z, ∃ w ∈ K, π z = π w

def MatrixFrameCondition (π : (ν → ℂ) →+ A) : Prop := ∀ᶠ z in 𝓝[≠] 0, π z ≠ 0

end TotalDegreeMatrixCondition.DiffNegOneZsmulTheory
