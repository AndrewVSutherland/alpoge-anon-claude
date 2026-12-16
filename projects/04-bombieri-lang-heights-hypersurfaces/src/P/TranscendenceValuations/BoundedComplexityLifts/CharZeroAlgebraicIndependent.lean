import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.ProjectiveEndomorphisms.ContainsSpecialLinear2
import P.TranscendenceValuations.ProjectiveEndomorphisms.NumberFieldFinrankCondition
import P.ArithmeticDynamics.UniformPreperiodicity.ProjectiveEndomorphisms
import P.TranscendenceValuations.ProjectiveEndomorphisms.BindAssociated
import P.TranscendenceValuations.MordellLangCurves.FoundationsLemmas
import P.TranscendenceValuations.UltraproductPlaces.Trans
import P.TranscendenceValuations.MordellLangCurves.Cone
import P.TranscendenceValuations.MordellLangCurves.MvPolynomial2
import P.TranscendenceValuations.MordellLangCurves.AddSubmonoidSquarefreeCondition
import P.TranscendenceValuations.ProjectiveEndomorphisms.SubmoduleSystem
import P.TranscendenceValuations.ProjectiveEndomorphisms.ForallFinTwoSmulNeZeroIff
import P.TranscendenceValuations.ProjectiveEndomorphisms.GeneralPosition
import P.ArithmeticDynamics.UniformPreperiodicity.ProjectiveLineStatements
import P.TranscendenceValuations.ProjectiveEndomorphisms.UNeFinrank
import P.TranscendenceValuations.ProjectiveEndomorphisms.IsHomogeneousHomogeneousComponent2
import P.TranscendenceValuations.ProjectiveEndomorphisms.LengthSingletonLengthAppend
import P.TranscendenceValuations.ProjectiveEndomorphisms.ArithmeticAction
import P.TranscendenceValuations.ProjectiveEndomorphisms.Step
import P.TranscendenceValuations.ProjectiveEndomorphisms.ExistsCardGen2
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveElimination.B
open MvPolynomial IntermediateField Module ValuationHeightToolkit FunctionFieldHeights ProjectiveDynamics DynamicalSmallPoints.ContainsSpecialLinearImpl EffectiveEliminationInputs.EffectiveForm EffectiveEliminationInputs.PolynomialElimination Height
open Fintype (card)
noncomputable section

def MvPolynomialCardCondition : Prop := ∀ (γ ι κ : Type) [Fintype ι] [Fintype κ] (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ M →
  (∀ i, Bounded g (Y i)) → (∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), AevalElimCondition Y c → ¬ AlgebraicIndependent ℚ c) →
  ∃ μ : MvPolynomial γ ℤ, μ ≠ 0 ∧ Bounded (arithmeticInProof_13 M g) μ ∧
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), AevalElimCondition Y c → aeval c μ = 0
def CharZeroExceptionalCondition : Prop := ∀ (F τ : Type) [Field F] [CharZero F] (t : τ → F) (a : F) (k : ℕ), ¬ Exceptional k t → AlgOfSize k t a →
  ∃ ρ : MvPolynomial (Option τ) ℤ, Bounded (2 ^ k * k) ρ ∧ aeval (fun o => o.elim a t) ρ = 0 ∧
    aeval (fun o : Option τ => o.elim a t) (pderiv none ρ) ≠ 0
def MvPolynomialBoundedDegreeCondition_8 : Prop := ∀ (σ : Type) [Fintype σ] (e : ℕ), {H : MvPolynomial σ ℤ | Bounded e H}.encard ≤ (T 8 (e + card σ) : ℕ)
def FamImpl {L τ κ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) : Prop :=
  AlgebraicIndependent ℚ y ∧ card τ + card κ ≤ g ∧ ∀ l, AlgOfSize g y (w l)
def CharZeroFamCondition : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) (a : L),
  FamImpl g y w → QuotOfSize g w a → AlgOfSize (T 8 g) y a
def CharZeroFamCondition_2 : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L), FamImpl g y w →
  (∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) → ∃ l, 1 ≤ O.valuation (w l)) →
    ∃ R : MvPolynomial κ ℤ, Bounded (T 20 g) R ∧ aeval w R = 0 ∧ R.coeff 0 ≠ 0

end
end EffectiveElimination.B
