import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ExistsPrime
import P.EffectiveAbelianVarieties.ThetaCharacteristics.XMemRange
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SurjectiveIffValuation2
import P.EffectiveAbelianVarieties.ComplexTori.SymEvenTwo
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ExistsDotProduct
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SmulSndSmulFst
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.NormedField
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.MatrixGtEval
import P.EffectiveAbelianVarieties.ComplexUniformization.InjDiff
import P.EffectiveAbelianVarieties.ComplexTori.LawMvPolynomialIsWeightedData

namespace ComplexTori.T

open CategoryTheory AlgebraicGeometry Matrix AlgebraicNumberSetting ThetaCharacteristics.K ChartsAndUniformization Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : snocLast} {e : AlgebraicNumbers →+* ℂ} {B : OverSpecGrpGaloisData M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ AllData.Pt B (e.comp (algebraMap M AlgebraicNumbers))} {σ : RingAut ℂ}
namespace RingAutSumUpdateOfMemTheory

section
open MvPolynomial AddSubAssocZsmulOneTheory

end

open SpanBoundArithmeticActionCondition

end RingAutSumUpdateOfMemTheory

open RingAutSumUpdateOfMemTheory

theorem ringAut {k : Type} [Field k] {r : ℕ} {E : ℚ → k} {θ : ZmultiplesCarrier (Fin g) → k} (h : EvenSubmoduleCardZmultiplesData r E θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : ElimCondition r θ) : LawMvPolynomialIsWeightedData r (subIffIdeal (r ^ 2) E θ) := powNeZeroNeZero h hr h₀ hs

end ComplexTori.T
