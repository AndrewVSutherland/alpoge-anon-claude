import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.BoundedComplexityLifts.AckEqns
import P.TranscendenceValuations.BoundedComplexityLifts.RatFuncAdjoinX
import P.TranscendenceValuations.BoundedComplexityLifts.CharZeroAlgebraicIndependent
set_option autoImplicit false
open IntermediateField FunctionFieldHeights GrpAlgebraicClosureTheory EquationIffNonsingularOfEventuallyTheory EffectiveEliminationInputs.EffectiveForm
open Fintype (card)
open scoped Classical
noncomputable section
namespace GrpLeadingCoeffNeZeroTheory

@[irreducible] def A : ℕ → ℕ → ℕ
  | 0 => fun x => EffectiveElimination.T 99 x
  | j + 1 => fun x => (A j)^[x + 99] x
def matrixInProof_2 (g : ℕ) (a : AlgebraicNumbersImpl) : Prop := Exceptional g fun _ : Unit => a
def intermediateFieldAlgebraicNumbers_2 (g : ℕ) : IntermediateField ℚ AlgebraicNumbersImpl := adjoin ℚ {a | matrixInProof_2 g a}
def TotalDegreeCondition {Ω τ : Type} [Field Ω] [Fintype τ] (y : τ → Ω) (g : ℕ) (u : Ω) : Prop := card τ ≤ g ∧ AlgOfSize g y u
def proveClosedDistanceConstraints {Ω : Type} [Field Ω] [Algebra AlgebraicNumbersImpl Ω] (s : Set Ω) : IntermediateField AlgebraicNumbersImpl Ω :=
  (algebraicClosure (adjoin AlgebraicNumbersImpl s) Ω).restrictScalars AlgebraicNumbersImpl
def ringHomEqSupport (K : Type) {Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (u v : Ω) : ℕ := (minpoly K⟮u⟯ v).natDegree

structure distLeAdd (Ω τ : Type) [Field Ω] [Algebra AlgebraicNumbersImpl Ω] (G : ℕ) where
  y : τ → Ω
  ind : AlgebraicIndependent AlgebraicNumbersImpl y
  O : ValuationSubring Ω
  coeffEqSupport : ∀ c, algebraMap AlgebraicNumbersImpl Ω c ∈ O
  val : Ω → AlgebraicNumbersImpl
  spec : ∀ u c, O.valuation (u - algebraMap AlgebraicNumbersImpl Ω c) < 1 → val u = c
  pt : ∀ t, O.valuation (y t - algebraMap AlgebraicNumbersImpl Ω (val (y t))) < 1
  gen : ¬ Exceptional G fun t => val (y t)
def subringInProof_3 (P : ∀ (Ω τ : Type) [Field Ω] [Algebra AlgebraicNumbersImpl Ω] [Fintype τ] (G : ℕ), distLeAdd Ω τ G → Prop) : Prop :=
  ∀ (Ω τ : Type) [Field Ω] [Algebra AlgebraicNumbersImpl Ω] [IsAlgClosed Ω] [Fintype τ] (G : ℕ) (M : distLeAdd Ω τ G), P Ω τ G M

section
variable {Ω τ : Type} [Field Ω] [Algebra AlgebraicNumbersImpl Ω] [Fintype τ] {G : ℕ} (M : distLeAdd Ω τ G)
def distLeAdd.SrcCompatAevalIffTgtData (u : Ω) : Prop := M.O.valuation (u - algebraMap AlgebraicNumbersImpl Ω (M.val u)) < 1
def distLeAdd.ht (u : Ω) : ℝ := affineHeightEqLogHeight (M.val u)
end

end GrpLeadingCoeffNeZeroTheory
