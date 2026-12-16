import P.ArithmeticMiyaokaYau.SearchProcedure.LamConditionCondition
import P.CurvesOverFunctionFields.PlacesAndReductionData.NormValuationMeanVData
import P.CurvesOverFunctionFields.PlacesAndReductionData.CardInjectiveSupportMonomialPrimes

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open MvPolynomial V.SchemeSetting SearchHeights Encodable Module FunctionFieldCurves
open scoped Classical

section
variable {k : Type} [Field k]

def MonicCondition (N : ℕ) (y : k) (z : ℕ → k) : Prop := ∃ M ≤ N, ∃ q : SearchProcedure, encode q ≤ N ∧ (M + 1 : ℕ) * y = q.val (logGtRec y⁻¹ z)

variable (r : ℕ) (x : ℕ → k)

def aevalEqRange (i : ℕ) : k := if i < 2 * r then x i else 0

def IntermediateFieldSubmoduleRangeData : Prop := (∃ i < r, x (2 * i) ≠ 0) ∧ ∃ i < r, x (2 * i + 1) ≠ 0

def ElimInrCondition_2 (m n N : ℕ) : Prop := ∃ f ≠ (0 : k), ∀ i < r, ∀ j ≤ 2 * r, ∀ l < r, x (2 * i) * logGtRec 1 x j = 0 ∨
  MonicCondition N (f * x (2 * l + 1) ^ (m * n + 1) / (x (2 * i) ^ (m * n) * logGtRec 1 x j ^ n)) fun u =>
    if u % 2 = 0 then aevalEqRange r x u / x (2 * i) else logGtRec 1 (aevalEqRange r x) (u / 2) / logGtRec 1 x j

def MonicConditionCondition (n N : ℕ) (γ : ℕ → k) (τ : k) : Prop := ∃ f ≠ (0 : k), ∀ l < r, ∀ i < r, ∀ e ≤ 1, x (2 * l + 1) = 0 ∨
  MonicCondition N (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n) fun u =>
    if u % 2 = 0 then γ (u / 2) else aevalEqRange r x u / x (2 * l + 1)

end

def valGt (L : Type) {Ω ι : Type} [Field L] [Field Ω] [Algebra L Ω] (τ : Ω) (a : ι → Ω) : ℝ :=
  eNNRealLeBall fun b : FieldPointAbsoluteValueStrictData L τ => Real.log (⨆ i, (b.1 (a i) : ℝ))

def Proj (E : List SearchProcedure) (r : ℕ) (x : ℕ → ℂ) : Prop := ∃ y : ℕ → ℂ, ArithmeticSearchHeightsCondition E fun i => if i < 2 * r then x i else y i

def SearchProcedureEncodeCondition_2 (E : List SearchProcedure) (r n N : ℕ) : Prop := ∃ (γ : ℕ → ℂ) (p : SearchProcedure), encode p ≤ N ∧
  (∃ τ, p.val (logGtRec τ γ) ≠ 0) ∧ ∀ τ, p.val (logGtRec τ γ) ≠ 0 → ∃ x, Proj E r x ∧ IntermediateFieldSubmoduleRangeData r x ∧ MonicConditionCondition r x n N γ τ

def ArithmeticCondition_49 (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω], Ω → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (τ : Ω), ElimInrCondition L τ → p L Ω τ

structure MonoMonicConditionCharZeroProjData : Prop where
  mono {k : Type} [Field k] {N N' : ℕ} {y : k} {z} : N ≤ N' → MonicCondition N y z → MonicCondition N' y z
  map {k k' : Type} [Field k] [Field k'] (σ : k →+* k') {N : ℕ} {y : k} {z} : MonicCondition N (σ y) (σ ∘ z) ↔ MonicCondition N y z
  ex {k : Type} [Field k] [CharZero k] (y : k) (z : ℕ → k) : IsIntegral (Algebra.adjoin ℚ (Set.range z)) y ↔
    ∃ N, MonicCondition N y z
  le {k : Type} [Field k] {N : ℕ} {y : k} {z} (v : AbsoluteValue k ℝ) : MonicCondition N y z → (∀ u, v (z u) ≤ 1) →
    v (N + 1).factorial * v y ≤ (N + 2).factorial ∧ (IsNonarchimedean v → v (N + 1).factorial * v y ≤ 1)

def ReadConditionValGtCondition : Prop := ∀ (r m : ℕ) (x : ℕ → ℂ), IntermediateFieldSubmoduleRangeData r x → (∃ n N, ElimInrCondition_2 r x m n N) ∨ ¬ArithmeticCondition_49 fun L Ω _ _ _ τ =>
  ∀ x' : ℕ → Ω, ReadCondition (aevalEqRange r x) x' → valGt L τ (fun i : Fin r => x' (2 * i + 1)) ≤ valGt L τ fun i : Fin r => x' (2 * i)

def ValGtAlgebraMapCondition : Prop := ArithmeticCondition_49 fun L Ω _ _ _ τ => ∀ (r : ℕ) (x : ℕ → Ω), IntermediateFieldSubmoduleRangeData r x →
  valGt L τ (fun i : Fin r => x (2 * i)) < valGt L τ (fun i : Fin r => x (2 * i + 1)) →
    ∃ (n N : ℕ) (γ : ℕ → L), MonicConditionCondition r x n N (fun i => algebraMap L Ω (γ i)) τ

def AlgebraMapValGtCondition : Prop := ArithmeticCondition_49 fun L Ω _ _ _ τ => ∀ (r n N : ℕ) (x : ℕ → Ω) (γ : ℕ → L), IntermediateFieldSubmoduleRangeData r x →
  MonicConditionCondition r x n N (fun i => algebraMap L Ω (γ i)) τ →
    valGt L τ (fun i : Fin r => x (2 * i)) < valGt L τ fun i : Fin r => x (2 * i + 1)

def MvPolynomialNatDegreeCondition_2 : Prop := ∀ (γ : ℕ → ℂ) (τ : ℂ), Transcendental (IntermediateField.adjoin ℚ (Set.range γ)) τ →
  ∃ L : Subfield ℂ, ElimInrCondition L τ ∧ ∀ i, γ i ∈ L

structure AddLeAddLeftCondition : Prop where
  proj : ComputableEncodeBoundCondition fun (a : List SearchProcedure × ℕ) x => Proj a.1 a.2 x
  inrInProof_2 : ComputableEncodeBoundCondition fun (r : ℕ) x => IntermediateFieldSubmoduleRangeData r x
  pos : ComputableEncodeBoundCondition fun (a : ℕ × ℕ × ℕ × ℕ) x => ElimInrCondition_2 a.1 x a.2.1 a.2.2.1 a.2.2.2
  neg : ComputableEncodeBoundCondition fun (a : List SearchProcedure × ℕ × ℕ × ℕ) z => ∃ x, Proj a.1 a.2.1 x ∧ IntermediateFieldSubmoduleRangeData a.2.1 x ∧
    MonicConditionCondition a.2.1 x a.2.2.1 a.2.2.2 (fun i => z (i + 1)) (z 0)
  hSearchProcedureGt : ComputableEncodeBoundCondition fun (a : List SearchProcedure × ℕ × ℕ × ℕ) _ => SearchProcedureEncodeCondition_2 a.1 a.2.1 a.2.2.1 a.2.2.2

def SearchProcedureProjCondition : Prop := ∀ (E : List SearchProcedure) (r m : ℕ) (x : ℕ → ℂ), Proj E r x → IntermediateFieldSubmoduleRangeData r x →
  ∃ n N, ElimInrCondition_2 r x m n N ∨ SearchProcedureEncodeCondition_2 E r n N

def LamSearchProcedureCondition : Prop := ∃ W : ℕ → ℕ, lamInProof W ∧ ∀ (E : List SearchProcedure) (r m : ℕ), (∀ (L : Subfield ℂ) (τ : ℂ), ElimInrCondition L τ →
  ∀ x, Proj E r x → IntermediateFieldSubmoduleRangeData r x → valGt L τ (fun i : Fin r => x (2 * i + 1)) ≤ valGt L τ fun i : Fin r => x (2 * i)) →
    ∀ x, Proj E r x → IntermediateFieldSubmoduleRangeData r x → ∃ n, ElimInrCondition_2 r x m n (W (encode E + r + m))

structure IsCompactContDiffCondition (V : Type) : Type 1 where
  k : Type
  [field : Field k]
  φ : V → k
  v : AbsoluteValue k ℝ

attribute [instance] IsCompactContDiffCondition.field

section
variable {P : Type} [CardNatAbsCondition P] (V : P → Type)

structure AlgImpl (φ : ∀ π (τ : IsCompactContDiffCondition (V π)), τ.k) : Prop where
  map : ∀ π (τ τ' : IsCompactContDiffCondition (V π)) (σ : τ.k →+* τ'.k), τ'.φ = σ ∘ τ.φ → φ π τ' = σ (φ π τ)
  matrixGtCoeff : SubmoduleAckBoundCondition ((EtaleCoordinates.algebraMapIdentity P).ackBound V) fun π x => φ π ⟨ℂ, x.2, .trivial⟩

def AlgCondition (I : P → Type) (φ : ∀ π (τ : IsCompactContDiffCondition (V π)), I π → τ.k) : Prop :=
  FormsNcardCondition I ∧ AlgImpl (fun p : Σ π, I π => V p.1) fun p τ => φ p.1 τ p.2

def ProjectiveVarietiesCondition (f : ∀ π, IsCompactContDiffCondition (V π) → ℝ) : Prop := ∃ I J S T, AlgCondition V I S ∧ AlgCondition V J T ∧ ∀ π τ, T π τ ≠ 0 ∧
  f π τ = (⨆ i, τ.v (S π τ i)) / ⨆ j, τ.v (T π τ j)

def EvenEvenData (f : ∀ π, IsCompactContDiffCondition (V π) → ℝ) : Prop := ∃ I J S T, ∃ n : P → ℕ, lamInProof n ∧ AlgCondition V I S ∧ AlgCondition V J T ∧ ∀ π τ,
  S π τ ≠ 0 ∧ T π τ ≠ 0 ∧ (n π + 1) * f π τ = Real.log (⨆ i, τ.v (S π τ i)) - Real.log (⨆ j, τ.v (T π τ j))

def ValFrameCondition {V κ : Type} (a : κ → V) (R : (V → ℂ) → Prop) : Prop := ∀ c, {y | R y ∧ y ∘ a = c}.Countable

end

def LamCondition_18 {P : Type} [CardNatAbsCondition P] (J : P → Type) (p : ∀ (P' : Type) [CardNatAbsCondition P'] (ρ : P' → P), (∀ π, J (ρ π)) → Prop) :
    Prop := ∀ (P' : Type) [CardNatAbsCondition P'] (ρ : P' → P), lamInProof ρ → ∀ j, p P' ρ j

structure PullAlgLamProjData : Prop where
  pull {P P' : Type} [CardNatAbsCondition P] [CardNatAbsCondition P'] {V : P → Type} {φ} {ρ : P' → P} : AlgImpl V φ → lamInProof ρ →
    AlgImpl (fun π => V (ρ π)) fun π => φ (ρ π)
  atom {P : Type} [CardNatAbsCondition P] {V : P → Type} (a : ∀ π, V π) : AlgImpl V fun π τ => τ.φ (a π)
  nat {P : Type} [CardNatAbsCondition P] {V : P → Type} {n : P → ℕ} : lamInProof n → AlgImpl V fun π _ => n π
  zero {P : Type} [CardNatAbsCondition P] {V : P → Type} : AlgImpl V fun _ _ => 0
  one {P : Type} [CardNatAbsCondition P] {V : P → Type} : AlgImpl V fun _ _ => 1
  add {P : Type} [CardNatAbsCondition P] {V : P → Type} {f g} : AlgImpl V f → AlgImpl V g → AlgImpl V fun π τ => f π τ + g π τ
  sub {P : Type} [CardNatAbsCondition P] {V : P → Type} {f g} : AlgImpl V f → AlgImpl V g → AlgImpl V fun π τ => f π τ - g π τ
  mul {P : Type} [CardNatAbsCondition P] {V : P → Type} {f g} : AlgImpl V f → AlgImpl V g → AlgImpl V fun π τ => f π τ * g π τ
  div {P : Type} [CardNatAbsCondition P] {V : P → Type} {f g} : AlgImpl V f → AlgImpl V g → AlgImpl V fun π τ => f π τ / g π τ
  pow {P : Type} [CardNatAbsCondition P] {V : P → Type} {f} {n : P → ℕ} : AlgImpl V f → lamInProof n → AlgImpl V fun π τ => f π τ ^ n π
  cases {P : Type} [CardNatAbsCondition P] {V : P → Type} {f : ∀ π (τ : IsCompactContDiffCondition (V π)), τ.k} (p : P → Prop) :
    (AlgImpl (fun π : {π // p π} => V π.1) fun π => f π.1) → (AlgImpl (fun π : {π // ¬p π} => V π.1) fun π => f π.1) → AlgImpl V f
  elim {P : Type} [CardNatAbsCondition P] {V I J : P → Type} {f : ∀ π (τ : IsCompactContDiffCondition (V π)), I π ⊕ J π → τ.k} (j : ∀ π, I π ⊕ J π) :
    (LamCondition_18 I fun _ _ ρ i => AlgImpl (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inl (i π))) →
    (LamCondition_18 J fun _ _ ρ i => AlgImpl (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inr (i π))) → AlgImpl V fun π τ => f π τ (j π)
  ite {P : Type} [CardNatAbsCondition P] {V I : P → Type} {S f g} : AlgCondition V I S → AlgImpl V f → AlgImpl V g →
    AlgImpl V fun π τ => if S π τ = 0 then f π τ else g π τ
  prod {P : Type} [CardNatAbsCondition P] {V I : P → Type} [∀ π, Fintype (I π)] {S} : AlgCondition V I S → AlgImpl V fun π τ => ∏ i, S π τ i
  det {P : Type} [CardNatAbsCondition P] {V : P → Type} {n : P → ℕ} {M : ∀ π (τ : IsCompactContDiffCondition (V π)), Matrix (Fin (n π)) (Fin (n π)) τ.k} :
    lamInProof n → (LamCondition_18 (fun π => Fin (n π) × Fin (n π)) fun _ _ ρ j =>
      AlgImpl (fun π => V (ρ π)) fun π τ => M (ρ π) τ (j π).1 (j π).2) → AlgImpl V fun π τ => (M π τ).det

structure PullLamAtomProjData : Prop where
  pull {P P' : Type} [CardNatAbsCondition P] [CardNatAbsCondition P'] {V : P → Type} {f} {ρ : P' → P} : ProjectiveVarietiesCondition V f → lamInProof ρ →
    ProjectiveVarietiesCondition (fun π => V (ρ π)) fun π => f (ρ π)
  atom {P : Type} [CardNatAbsCondition P] {V : P → Type} {f} : AlgImpl V f → ProjectiveVarietiesCondition V fun π τ => τ.v (f π τ)
  zero {P : Type} [CardNatAbsCondition P] {V : P → Type} : ProjectiveVarietiesCondition V fun _ _ => 0
  one {P : Type} [CardNatAbsCondition P] {V : P → Type} : ProjectiveVarietiesCondition V fun _ _ => 1
  mul {P : Type} [CardNatAbsCondition P] {V : P → Type} {f g} : ProjectiveVarietiesCondition V f → ProjectiveVarietiesCondition V g → ProjectiveVarietiesCondition V fun π τ => f π τ * g π τ
  inv {P : Type} [CardNatAbsCondition P] {V : P → Type} {f} : ProjectiveVarietiesCondition V f → ProjectiveVarietiesCondition V fun π τ => (f π τ)⁻¹
  pow {P : Type} [CardNatAbsCondition P] {V : P → Type} {f} {n : P → ℕ} : ProjectiveVarietiesCondition V f → lamInProof n → ProjectiveVarietiesCondition V fun π τ => f π τ ^ n π
  max {P : Type} [CardNatAbsCondition P] {V : P → Type} {f g} : ProjectiveVarietiesCondition V f → ProjectiveVarietiesCondition V g → ProjectiveVarietiesCondition V fun π τ => max (f π τ) (g π τ)
  elim {P : Type} [CardNatAbsCondition P] {V I J : P → Type} {f : ∀ π, IsCompactContDiffCondition (V π) → I π ⊕ J π → ℝ} (j : ∀ π, I π ⊕ J π) :
    (LamCondition_18 I fun _ _ ρ i => ProjectiveVarietiesCondition (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inl (i π))) →
    (LamCondition_18 J fun _ _ ρ i => ProjectiveVarietiesCondition (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inr (i π))) → ProjectiveVarietiesCondition V fun π τ => f π τ (j π)
  many {P : Type} [CardNatAbsCondition P] {V I : P → Type} {f : ∀ π, IsCompactContDiffCondition (V π) → I π → ℝ} : FormsNcardCondition I →
    (LamCondition_18 I fun _ _ ρ i => ProjectiveVarietiesCondition (fun π => V (ρ π)) fun π τ => f (ρ π) τ (i π)) → (ProjectiveVarietiesCondition V fun π τ => ⨆ i, f π τ i) ∧
      (ProjectiveVarietiesCondition V fun π τ => ⨅ i, f π τ i) ∧ ∀ s : ∀ π, Finset (I π), ProjectiveVarietiesCondition V fun π τ => ∏ i ∈ s π, f π τ i

structure PullLamLogProjData : Prop where
  pull {P P' : Type} [CardNatAbsCondition P] [CardNatAbsCondition P'] {V : P → Type} {f} {ρ : P' → P} : EvenEvenData V f → lamInProof ρ →
    EvenEvenData (fun π => V (ρ π)) fun π => f (ρ π)
  log {P : Type} [CardNatAbsCondition P] {V : P → Type} {f} : ProjectiveVarietiesCondition V f → EvenEvenData V fun π τ => Real.log (f π τ)
  zero {P : Type} [CardNatAbsCondition P] {V : P → Type} : EvenEvenData V fun _ _ => 0
  add {P : Type} [CardNatAbsCondition P] {V : P → Type} {f g} : EvenEvenData V f → EvenEvenData V g → EvenEvenData V fun π τ => f π τ + g π τ
  sub {P : Type} [CardNatAbsCondition P] {V : P → Type} {f g} : EvenEvenData V f → EvenEvenData V g → EvenEvenData V fun π τ => f π τ - g π τ
  neg {P : Type} [CardNatAbsCondition P] {V : P → Type} {f} : EvenEvenData V f → EvenEvenData V fun π τ => -f π τ
  smul {P : Type} [CardNatAbsCondition P] {V : P → Type} {f} {c : P → ℝ} (n : P → ℕ) : EvenEvenData V f → lamInProof c → lamInProof n →
    (∀ π, n π ≠ 0 ∧ ∃ a : ℤ, n π * c π = a) → EvenEvenData V fun π τ => c π * f π τ
  max {P : Type} [CardNatAbsCondition P] {V : P → Type} {f g} : EvenEvenData V f → EvenEvenData V g → EvenEvenData V fun π τ => max (f π τ) (g π τ)
  min {P : Type} [CardNatAbsCondition P] {V : P → Type} {f g} : EvenEvenData V f → EvenEvenData V g → EvenEvenData V fun π τ => min (f π τ) (g π τ)
  inf {P : Type} [CardNatAbsCondition P] {V I : P → Type} {f : ∀ π, IsCompactContDiffCondition (V π) → I π → ℝ} : FormsNcardCondition I →
    (LamCondition_18 I fun _ _ ρ i => EvenEvenData (fun π => V (ρ π)) fun π τ => f (ρ π) τ (i π)) → EvenEvenData V fun π τ => ⨅ i, f π τ i

def TopConditionCondition : Prop := BallEtaleSizedIteratesData → AddSubmonoidCoeffCondition → MonoMonicConditionCharZeroProjData
def TopConditionCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → MonoMonicConditionCharZeroProjData → ValGtAlgebraMapCondition
def TopConditionCondition_4 : Prop := CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → MonoMonicConditionCharZeroProjData → AlgebraMapValGtCondition
def ArithmeticCondition_30 : Prop := MvPolynomialNatDegreeCondition_2
def TopConditionCondition_7 : Prop := BallEtaleSizedIteratesData → NumberFieldMvPolynomialCondition_6 → AddLeAddLeftCondition
def TopConditionCondition_5 : Prop := BallEtaleSizedIteratesData → TopCondition_2 → IsAlgClosedCharZeroCondition → MonoMonicConditionCharZeroProjData → ReadConditionValGtCondition → ValGtAlgebraMapCondition → AddLeAddLeftCondition → SearchProcedureProjCondition
def TopConditionCondition_3 : Prop := BallEtaleSizedIteratesData → TopCondition_2 → AddSubmonoidCoeffCondition → NumberFieldMvPolynomialCondition_6 → ComputableConditionCondition → MonoMonicConditionCharZeroProjData → AlgebraMapValGtCondition → MvPolynomialNatDegreeCondition_2 → AddLeAddLeftCondition →
  SearchProcedureProjCondition → LamSearchProcedureCondition
def ArithmeticEffectiveFormCondition_8 : Prop := PureEtaleCoordinatesSubmoduleData → GraphEtaleCoordinatesSubmoduleData → PullAlgLamProjData
def ArithmeticEffectiveFormCondition_6 : Prop := PullAlgLamProjData → PullLamAtomProjData
def ArithmeticEffectiveFormCondition_7 : Prop := PullAlgLamProjData → PullLamAtomProjData → PullLamLogProjData

end Arithmetic.EffectiveFormImpl
