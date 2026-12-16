import P.CurvesOverFunctionFields.ChernInequality.AffineHeight

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

variable (L Ω : Type) {K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]

def logHeightLeFinrank_2 (D : IsPrimeTrdegCondition K) (V : ValuationSubring K) : V.ValueGroup := V.valuation (Classical.epsilon (GeneralPositionImpl D V))

def ReadCondition (D D' : IsPrimeTrdegCondition K) : Prop := ∀ V, Over L Ω V → logHeightLeFinrank_2 D V = logHeightLeFinrank_2 D' V

def ProjectiveVarietiesCondition_3 (D D' : IsPrimeTrdegCondition K) : Prop := ∃ s : K, s ≠ 0 ∧ ∀ V, Over L Ω V → logHeightLeFinrank_2 D V = V.valuation s * logHeightLeFinrank_2 D' V

def rootsInProof (S : Finset F) : Prop := ∃ s ∈ S, s ≠ 0

abbrev monomialOrder (σ : Type) := MonomialOrder.{0, 0} σ

section Lattice

variable {W σ : Type} [AddCommGroup W] [Module K W]

def zModIff (V : ValuationSubring K) (γ : V.ValueGroup) (G : Set W) : AddSubgroup W :=
  .closure {w | ∃ c : K, ∃ g ∈ G, V.valuation c ≤ γ ∧ w = c • g}

def MatrixTranslateIsSymmPhaseCases (G : Finset W) (A : Submodule K W) (w : W) (M : IsPrimeTrdegCondition K) : Prop := w ∉ A ∧ ∀ V, Over L Ω V → ∀ a : K,
  (∃ z ∈ A, a • w + z ∈ zModIff V 1 (G : Set W)) ↔ V.valuation a ≤ logHeightLeFinrank_2 M V

def FinsuppSingleCondition (o : monomialOrder σ) (i j : σ) : Prop := Finsupp.single i 1 ≺[o] Finsupp.single j 1

def MvPolynomialReflMoveIntegerCases (o : monomialOrder σ) (G : Finset W) (e : Basis σ K W) (M : σ → IsPrimeTrdegCondition K) : Prop :=
  ∀ i, MatrixTranslateIsSymmPhaseCases L Ω G (.span K (e '' {j | FinsuppSingleCondition o j i})) (e i) (M i)

structure submoduleResidueField (B : IsPrimeTrdegCondition K →ₗ[ℚ] IsPrimeTrdegCondition K →ₗ[ℚ] ℝ) (G : Finset W) (D : IsPrimeTrdegCondition K) (c : Submodule K W → IsPrimeTrdegCondition K)
    (ch : Submodule K W → ℝ) : Prop where
  span : Submodule.span K (G : Set W) = ⊤
  bot : c ⊥ = 0 ∧ ch ⊥ = 0
  step : ∀ A w M, MatrixTranslateIsSymmPhaseCases L Ω G A w M →
    ProjectiveVarietiesCondition_3 L Ω (c (A ⊔ K ∙ w) - c A) (M - D) ∧ ch (A ⊔ K ∙ w) - ch A = B (M - D) (M - D)

def natDegreeNeEval (e : Basis σ K W) : W →ₗ[K] MvPolynomial σ K := e.constr K X

def SubmoduleFinrankBoundCondition_2 (G : Finset W) (e : Basis σ K W) (m : ℕ) (D : IsPrimeTrdegCondition K) (V : ValuationSubring K) (φ : MvPolynomial σ K) : Prop :=
  φ ∈ zModIff V (logHeightLeFinrank_2 D V) ((natDegreeNeEval e '' (G : Set W)) ^ m)

def mono [Fintype σ] (M : σ → IsPrimeTrdegCondition K) (α : σ →₀ ℕ) : IsPrimeTrdegCondition K := ∑ i, (α i : ℚ) • M i

def NumberFieldAddSubmonoidCondition [Fintype σ] (o : monomialOrder σ) (m : ℕ) (I : Finset (σ →₀ ℕ)) : Prop :=
  ∀ α ∈ I, ∑ i, α i = m ∧ ∀ β : σ →₀ ℕ, ∑ i, β i = m → β ≺[o] α → β ∈ I

end Lattice

variable (K) in
def isAlgClosedIsLocalRing [Algebra F K] (S : Finset F) : IsPrimeTrdegCondition K := idealInclusion (algebraMap F K ∘ fun s : S => (s : F))

variable (K) in
def sumInProof_7 [Algebra F K] (l : List F) : IsPrimeTrdegCondition K := (l.map fun u => isAlgClosedIsLocalRing K {1, u}).sum

def AlgebraMapCondition_6 [Algebra Ω F] (l : List F) : Prop := ∀ u ∈ l, ∀ c : Ω, u ≠ algebraMap Ω F c

def ValuationValuationSubringIsLocalData {W σ : Type} [AddCommGroup W] [Module K W] [Algebra F K] (o : monomialOrder σ) (G : Finset W)
    (e : Basis σ K W) (M : σ → IsPrimeTrdegCondition K) (E : IsPrimeTrdegCondition K) (H : σ → Finset (σ →₀ F)) : Prop := ∀ i,
  (∀ h ∈ H i, (∀ j, FinsuppSingleCondition o i j → h j = 0) ∧ ∀ V, Over L Ω V →
    h.sum (fun j a => algebraMap F K a • e j) ∈ zModIff V (logHeightLeFinrank_2 E V) (G : Set W)) ∧
  rootsInProof ((H i).image (· i)) ∧ ReadCondition L Ω (isAlgClosedIsLocalRing K ((H i).image (· i))) (M i + E)

variable (F) in
def submoduleInProof_43 [Algebra F K] (N : IsPrimeTrdegCondition K) : Prop := ∃ S T : Finset F, rootsInProof S ∧ rootsInProof T ∧ ReadCondition L Ω N (isAlgClosedIsLocalRing K S - isAlgClosedIsLocalRing K T)

variable (F) in
def aevalNeIdeal [Algebra F K] (N : IsPrimeTrdegCondition K) (V : ValuationSubring K) : Set F := {a | V.valuation (algebraMap F K a) ≤ logHeightLeFinrank_2 N V}

variable {L Ω}

def AlgebraMapCondition_2 (b : Valuation Ω ℝ≥0) (V : ValuationSubring K) : Prop := ∀ a, b a ≤ 1 → algebraMap Ω K a ∈ V

variable {t : Ω} {Y : Type} [AddCommGroup Y] [Module Ω Y]

def ValuationBoundUltrafilterCarrier (Λ : ValuationSubring K → Set Y) (ν : FieldPointAbsoluteValueStrictData L t → Y → ℝ≥0) (U : Submodule Ω Y) : Prop :=
  SubmoduleSpanCondition_2 ν U ∧ ∀ (b : FieldPointAbsoluteValueStrictData L t) V, AlgebraMapCondition_2 b.1 V → ∀ φ ∈ U, ν b φ ≤ 1 → φ ∈ Λ V

def ValuationConditionConjCondition (ν : FieldPointAbsoluteValueStrictData L t → Y → ℝ≥0) (U : Submodule Ω Y) (S : Set Y) : Prop := ∀ s ∈ S, s ∈ U ∧ ∀ b, ν b s ≤ 1

variable (Ω) in
def ClosedImpl (Λ : ValuationSubring K → Set Y) : Prop := ∀ V, 0 ∈ Λ V ∧ (∀ φ ∈ Λ V, ∀ ψ ∈ Λ V, φ + ψ ∈ Λ V) ∧
  ∀ c : Ω, algebraMap Ω K c ∈ V → ∀ φ ∈ Λ V, c • φ ∈ Λ V

def wittVector_3 {J : Type} [Fintype J] (l : J → FieldPointAbsoluteValueStrictData L t → ℝ≥0) (b : FieldPointAbsoluteValueStrictData L t) (z : J → Ω) : ℝ≥0 :=
  Finset.univ.sup fun j => b.1 (z j) / l j b

def CardNatAbsCondition (l : FieldPointAbsoluteValueStrictData L t → ℝ≥0) : Prop := (∀ b, ∃ c : Ω, c ≠ 0 ∧ b.1 c = l b) ∧ SubmoduleColIdentityCondition fun b => logLeNatAbs (l b)

variable [Algebra Ω F] [Algebra F K]

variable (L) in
def IsLocalRingIdealCondition {ι : Type} [LinearOrder ι] (Λ : ValuationSubring K → Set Y) (p : ι → Y →ₗ[Ω] F) (N : ι → IsPrimeTrdegCondition K) : Prop :=
  ∀ V, Over L Ω V → ∀ φ ∈ Λ V, ((∀ i, p i φ = 0) → φ = 0) ∧ ∀ i, (∀ j, i < j → p j φ = 0) → p i φ ∈ aevalNeIdeal F (N i) V

variable (L Ω F) in
structure CharZeroInjectiveCondition [Module F Y] {ι : Type} (Λ : IsPrimeTrdegCondition K → ValuationSubring K → Set Y) (N : ι → IsPrimeTrdegCondition K) : Prop where
  statement_eq_proof_type : ∀ D D', ReadCondition L Ω D D' → ∀ V, Over L Ω V → Λ D V = Λ D' V
  down : ∀ D (u : F) V φ, φ ∈ Λ (D + isAlgClosedIsLocalRing K {1, u}) V → u • φ ∈ Λ (D + isAlgClosedIsLocalRing K {1, u}) V → φ ∈ Λ D V
  up : ∀ D (u : F) V, ∀ φ ∈ Λ D V, ∀ ψ ∈ Λ D V, φ + u • ψ ∈ Λ (D + isAlgClosedIsLocalRing K {1, u}) V
  submoduleIdentity : ∃ (_ : LinearOrder ι) (p : ι → Y →ₗ[Ω] F), ∀ D, IsLocalRingIdealCondition L (Λ D) p fun i => N i + D

variable (F) in
def freeAlgebraLePow {W σ : Type} [AddCommGroup W] [Module K W] (G : Finset W) (e : Basis σ K W) (m : ℕ) (I : Finset (σ →₀ ℕ))
    (D : IsPrimeTrdegCondition K) (V : ValuationSubring K) : Set (MvPolynomial σ F) :=
  {φ | φ.support ⊆ I ∧ SubmoduleFinrankBoundCondition_2 G e m D V (map (algebraMap F K) φ)}

@[reducible] def idealMvPowerSeries_8 {σ : Type} (o : monomialOrder σ) (I : Finset (σ →₀ ℕ)) : LinearOrder I :=
  LinearOrder.lift' (fun α => o.toSyn α.1) fun _ _ h => Subtype.ext (o.toSyn.injective h)

variable (K) in
def subMembership {J : Type} [Fintype J] (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) : IsPrimeTrdegCondition K :=
  isAlgClosedIsLocalRing K S₀ + mono (fun j => isAlgClosedIsLocalRing K (S j)) α

def prodsImpl {J : Type} [Fintype J] (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) : Finset F := S₀ * ∏ j, S j ^ α j

variable (Ω) in
def natDegreeBound (S : Finset F) : EqnLocallyOpensToBaseData Ω F := aMemB Ω fun s : S => (s : F)

variable (L) in
def CutOutInWeightImpl (S : Finset F) (a : F) (Z : Finset (PlaceImpl Ω F)) : Prop := a ≠ 0 ∧
  (∃ l : S → L, a = ∑ s : S, coeffEqSupport Ω (l s) * (s : F)) ∧ evalLePow Ω a + natDegreeBound Ω S = ∑ P ∈ Z, Finsupp.single P 1

variable (Ω) in
def SubringOrderExponentTestData (S₀ S : Finset F) : Prop := rootsInProof S₀ ∧ rootsInProof S ∧ Submodule.span Ω (S₀ : Set F) = pImpl Ω (natDegreeBound Ω S₀) ∧
  0 < (natDegreeBound Ω S).asIdealEqP ∧ 2 * (genusImpl Ω F : ℤ) + (natDegreeBound Ω S).asIdealEqP ≤ (natDegreeBound Ω S₀).asIdealEqP

variable (t) (y : F) (B : IsPrimeTrdegCondition K →ₗ[ℚ] IsPrimeTrdegCondition K →ₗ[ℚ] ℝ)

variable (Ω) in
def inlIdentity_2 (N N' : IsPrimeTrdegCondition K) : ℝ := finrank Ω⟮y⟯ F * B N N'

def rangeInclusion (N : IsPrimeTrdegCondition K) : ℝ := inlIdentity_2 Ω y B (ringHomBound K t) N + 1 - genusImpl Ω F

variable (L)

def ElimInrCondition_2 (N : IsPrimeTrdegCondition K) : Prop := submoduleInProof_43 L Ω F N ∧ 2 * (genusImpl Ω F : ℝ) ≤ inlIdentity_2 Ω y B (ringHomBound K t) N

def SrcCompatAevalIffTgtData {ι : Type} [Fintype ι] (Λ : ValuationSubring K → Set Y) (N : ι → IsPrimeTrdegCondition K) (a : ℝ) : Prop :=
  ∃ (ν : FieldPointAbsoluteValueStrictData L t → Y → ℝ≥0) (U : Submodule Ω Y), ValuationBoundUltrafilterCarrier Λ ν U ∧ (finrank Ω U : ℝ) = ∑ i, rangeInclusion t y B (N i) ∧
    ∑ i, inlIdentity_2 Ω y B (N i) (N i) / 2 - a ≤ integralIdentity_2 ν U

variable {L t}

structure Loc (E : IsPrimeTrdegCondition K → EqnLocallyOpensToBaseData Ω F) (l : IsPrimeTrdegCondition K → PlaceImpl Ω F → FieldPointAbsoluteValueStrictData L t → ℝ≥0) : Prop where
  add : ∀ N N' N'', submoduleInProof_43 L Ω F N → submoduleInProof_43 L Ω F N' → ReadCondition L Ω N'' (N + N') → E N'' = E N + E N' ∧ l N'' = l N * l N'
  cl : ∀ S, rootsInProof S → E (isAlgClosedIsLocalRing K S) = natDegreeBound Ω S ∧ ∀ P b, l (isAlgClosedIsLocalRing K S) P b = detLog (fun s : S => (s : F)) P b.1
  size : ∀ N, submoduleInProof_43 L Ω F N → ∀ P, CardNatAbsCondition (l N P)
  deg : ∀ N, submoduleInProof_43 L Ω F N → inlIdentity_2 Ω y B (ringHomBound K t) N = (E N).asIdealEqP
  val : ∀ N, submoduleInProof_43 L Ω F N → ∀ (b : FieldPointAbsoluteValueStrictData L t) a, (∀ V, AlgebraMapCondition_2 b.1 V → a ∈ aevalNeIdeal F N V) →
    a ∈ pImpl Ω (E N) ∧ ∀ P, b.1 (P.val (a * P.aevalIff_4 ^ E N P)) ≤ l N P b

def Base : Prop := CardInjectiveSupportMonomialPrimes ∧ NormValuationMeanVData

def ArithmeticCondition_49 (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω], Ω → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t → p L Ω t

def IsFormCondition (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K], Ω → K →
    (IsPrimeTrdegCondition K →ₗ[ℚ] IsPrimeTrdegCondition K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  ArithmeticCondition_27 fun L Ω K _ _ _ _ _ t x => ∀ B, FinEffectiveFormFinsuppBundleData L t x B → p L Ω K t x B

def AlgebraMapCondition (p : ∀ (L Ω K F : Type) [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
    [Algebra Ω F] [Algebra F K], Ω → F → (IsPrimeTrdegCondition K →ₗ[ℚ] IsPrimeTrdegCondition K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  IsFormCondition fun L Ω K _ _ _ _ _ t x B => ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K]
    [IrreducibleSubmoduleCondition Ω F] (y : F), algebraMap F K y = x → p L Ω K F t y B

end Arithmetic.Parshin.LatticeChernInequality
