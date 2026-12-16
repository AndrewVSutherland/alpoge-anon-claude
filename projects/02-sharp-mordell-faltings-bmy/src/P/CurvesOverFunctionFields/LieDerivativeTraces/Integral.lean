import P.CurvesOverFunctionFields.LieDerivativeTraces.OfSupportFiniteCoeEnd
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct
import P.CurvesOverFunctionFields.PlacesAndReductionData.ParRed

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open Module
open scoped NNReal Classical

section MvPolynomialPolynomialConstBallData
variable {k F : Type} [Field k] [Field F] [Algebra k F] (X : Frame k F) {r : ℕ}

def prodGt (n : ℤ) (z : F) (P : PlaceImpl k F) (i : ℤ) (q : F) : k := P.aevalEqZero_4 z i (q / X.D z ^ n)

def lieSub (n : ℤ) (a : Derivation ℤ F F) (q : F) : F := a q + n * X.D (a X.x) * q

def valuationIdentity_11 (f : F) : Derivation ℤ F F := f • X.D.restrictScalars ℤ

def ValuationConditionCondition (a : Derivation ℤ F F) (D : Finset (PlaceImpl k F)) (z : PlaceImpl k F → F) (N : ℕ) : Prop :=
  (∀ P ∈ D, P.valuationIdentity (z P) = 1 ∧ P.oneLeFinrank (1 - N) (a (z P))) ∧ ∀ P ∉ D, P.oneLeFinrank 0 (a P.aevalIff_4)

def ValuationSubringSubfieldDerivation (n : ℤ) (P : PlaceImpl k F) (z : F) (e : ℕ → F) : Prop :=
  ∀ j : ℕ, e j ∈ X.R n (Finsupp.single P ((j : ℤ) + 1)) ∧ ∀ i, prodGt X n z P (valuationSubringInProof_2 i) (e j) = if i = j then 1 else 0

def ProdGtLieSubCondition (n : ℤ) (a : Derivation ℤ F F) (D : Finset (PlaceImpl k F)) (z : PlaceImpl k F → F) (N : ℕ)
    (e : PlaceImpl k F → ℕ → F) (q : Fin r → F) (τ : k) : Prop :=
  MatrixRangeCondition_2 (fun P => prodGt X n (z P) P) (lieSub X n a) n (fun P => P.aevalEqZero_4 (z P) 1 (a (z P))) D N e q τ

def SrcCompatAevalIffTgtData (n : ℤ) (a : Derivation ℤ F F) (D : Finset (PlaceImpl k F)) (z : PlaceImpl k F → F) (N : ℕ) (q : Fin r → F)
    (τ : k) : Prop := ∃ e, (∀ P ∈ D, ValuationSubringSubfieldDerivation X n P (z P) (e P)) ∧ ProdGtLieSubCondition X n a D z N e q τ

end MvPolynomialPolynomialConstBallData

section NodalReduction
variable {L ι : Type} [Field L] (S : FintFieldAlgRedData L) {r : ℕ}

def lieSubValuationIdentity (n : ℤ) (f q : ∀ i, S.K i) : ∀ i, S.K i := fun i => lieSub (S.X i) n (valuationIdentity_11 (S.X i) (f i)) (q i)

def prodGt_12 (n : ℤ) (z : ∀ β : S.endInProof, S.K β.1) (β : S.endInProof) (i : ℤ) (q : ∀ i, S.K i) : L :=
  prodGt (S.X β.1) n (z β) β.2 i (q β.1)

def hkjInProof (f : ∀ i, S.K i) (z : ∀ β : S.endInProof, S.K β.1) (β : S.endInProof) : L := β.2.aevalEqZero_4 (z β) 1 (f β.1 * (S.X β.1).D (z β))

def InjOnRangeBoundCondition (π : ι → S.endInProof) (D : Finset ι) : Prop :=
  Set.InjOn π D ∧ (∀ x ∈ D, π x ∉ S.rangeBound) ∧ ∀ i, ∃ x ∈ D, (π x).1 = i

def ValuationIdentityImageCondition (f : ∀ i, S.K i) (π : ι → S.endInProof) (D : Finset ι) (z : ∀ β : S.endInProof, S.K β.1) (N : ℕ) : Prop :=
  ∀ β : S.endInProof, β.2.valuationIdentity (z β) = 1 ∧
    β.2.oneLeFinrank (if β ∈ D.image π then 1 - N else if β ∈ S.rangeBound then 1 else 0) (f β.1 * (S.X β.1).D (z β))

def SingleFinsuppCondition (n : ℤ) (β : S.endInProof) (z : ∀ β : S.endInProof, S.K β.1) (e : ℕ → ∀ i, S.K i) : Prop :=
  ∀ j : ℕ, e j ∈ S.mvPowerSeries_2 n (Pi.single β.1 (Finsupp.single β.2 ((j : ℤ) + 1))) ∧
    ∀ i, prodGt_12 S n z β (valuationSubringInProof_2 i) (e j) = if i = j then 1 else 0

def ProdGtCondition (n : ℤ) (f : ∀ i, S.K i) (π : ι → S.endInProof) (D : Finset ι) (z : ∀ β : S.endInProof, S.K β.1) (N : ℕ)
    (e : ι → ℕ → ∀ i, S.K i) (q : Fin r → ∀ i, S.K i) (τ : L) : Prop :=
  MatrixRangeCondition_2 (fun x => prodGt_12 S n z (π x)) (lieSubValuationIdentity S n f) n (fun x => hkjInProof S f z (π x)) D N e q τ

end NodalReduction

section Model
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S)

def cenImpl (x : PlaceImpl Ω F) : F := M.par (M.sp x) - algebraMap Ω F (x.val (M.par (M.sp x)))

def redPar (β : S.endInProof) : S.K β.1 := M.red β.1 (M.par β)

def redInProof_2 (a : Derivation ℤ F F) (i : S.ι) : S.K i := M.red i (a (M.z i))

def ParTopCondition_2 (β : S.endInProof) (c : Ω) : Prop := M.par β * M.par (S.topInProof β) = algebraMap Ω F c

def IntegrableLogCondition_2 (b : Valuation Ω ℝ≥0) (d : Derivation ℤ Ω Ω) : Prop := ∀ c, b (d c) ≤ b c

variable (L) in
def Flat (b : Valuation Ω ℝ≥0) (d : Derivation ℤ Ω Ω) : Prop := ∀ c : L, b (d (algebraMap L Ω c)) < 1

structure Integral (b : Valuation Ω ℝ≥0) (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F) (D : Finset (PlaceImpl Ω F))
    (N : ℕ) : Prop where
  log : IntegrableLogCondition_2 b d
  lift : RedAlgebraMapMapAlgebraMapOnFunData d a
  marks : InjOnRangeBoundCondition S M.sp D
  rangeMemNonunits : ValuationConditionCondition a D (cenImpl M) N
  size : ∀ i, M.v i (a (M.z i)) ≤ 1

def CondSuccCondition (b : Valuation Ω ℝ≥0) (c : Ω) (l : L) : Prop := b (c - algebraMap L Ω l) < 1

def AlgebraMapCondition_18 {t : Ω} (b : FieldPointAbsoluteValueStrictData L t) (τ : Ω) (ρ : ℚ) : Prop := (logLeNatAbs (b.1 t) = -1 → b.1 (-t * τ - ρ) < 1) ∧
  ∀ c : L, logLeNatAbs (b.1 (t - algebraMap L Ω c)) = 1 → b.1 ((t - algebraMap L Ω c) * τ - ρ) < 1

end Model

def AlgebraMapCondition (p : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F], Frame k F → Prop) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (X : Frame k F), p k F X

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
