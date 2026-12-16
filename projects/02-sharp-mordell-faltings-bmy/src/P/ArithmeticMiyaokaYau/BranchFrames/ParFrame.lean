import P.ArithmeticMiyaokaYau.FunctionDegrees.ArithmeticEffectiveFormCondition
import P.ArithmeticMiyaokaYau.EffectiveFormEncoding.HeightTransfer
import P.ArithmeticMiyaokaYau.GaloisStablePoints.ArithmeticEffectiveFormCondition
import P.ArithmeticMiyaokaYau.BranchFrames.Box
import P.ArithmeticMiyaokaYau.FrameNormalForms.DimSubmatrix

noncomputable section

set_option linter.unusedVariables false

namespace Arithmetic.EffectiveFormImpl

open Module FunctionFieldCurves IntermediateField DynamicalSetting Parshin Parshin.DataImpl Parshin.UnivFilterCondition
open Parshin.SpecialisationHeights (submatrixDet maxTop idealMembership_2)
open scoped Classical

structure roleInProof : Prop where
  defs : PureEtaleCoordinatesSubmoduleData
  matrixGtCoeff : GraphEtaleCoordinatesSubmoduleData
  parInProof_20 : EtaleCoordinatesSubmoduleCondition
  toNatInProof : ArithmeticEffectiveFormCondition_2
  form : ArithmeticEffectiveFormCondition_4
  finsuppEqAdd : MvPolynomialAdjoinCondition_4
  mNePolynomial : MvPolynomialDegreeOfCoeffParData
  fn : ModelConditionSubmonoidEndLamParData
  pl : EtaleCoordinatesPlaceSubmonoidEnd
  cur : EtaleCoordinatesLamSubmoduleParData
  alg : PullAlgLamProjData
  mon : PullLamAtomProjData
  trop : PullLamLogProjData
  height : ArithmeticCondition_177
  clear : AvoidsCenters
  transfer : HeightTransferImpl

structure CramerGeneratesSolutionsGlobalData : Prop where
  evalEqPow : SchemeBranchSmoothCurveIntegralData
  spanBound_3 : GenusConditionCondition
  val : Val.ModelCondition
  place : PluricanonicalDegree.NumberFieldPlaceCondition
  term : SpecialisationHeights.ModelCondition
  cardBound : UnivFilterCondition.ModelCondition

instance : CardNatAbsCondition DepTauCardDepData := ⟨fun S => S.g + S.n₀ + S.n₁ + S.A + S.m + S.s + S.r + S.M + S.M' + S.M₁ + S.L + S.L' + S.L₁⟩

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def ModelInProof {n : ℕ} (a : Fin (n + 1) × Fin (n + 1) → k) (z : Fin 2 → K) : Prop :=
  a ≠ 0 ∧ ∑ t, a t • (z 0 ^ (t.1 : ℕ) * z 1 ^ (t.2 : ℕ)) = 0

def PlaceCondition_7 (N : ℕ) (X : Frame k K) {s : ℕ} (b : Fin s → k) : Prop :=
  ∀ i, (∃ n ≤ N, b i = (n : ℕ)) ∨ ∃ y : PlaceImpl k K, y.oneLeFinrank 0 X.x ∧ X.K y ≠ 0 ∧ y.val X.x = b i

end

abbrev IntermediateFieldAlgebraicClosure (g n₀ n₁ : ℕ) : Type := Σ w : toNNRealIdentity n₀ n₁, Fin (dim g w)

structure EtaleCoordinatesFrameCurParData (Γ : EtaleCoordinates) (C : ∀ π, Γ.X π → FieldAlgTopParData) (X : ∀ π x, Frame ℂ (C π x).K) (s : Γ.P → ℕ)
    (b : ∀ π, Γ.X π → Fin (s π) → ℂ) : Prop where
  cur : submonoidEnd Γ C
  x : LamToNatCondition Γ C fun π x => (X π x).x
  card : lamInProof s
  pts : ComapDistinctCondition Γ (fun π => Fin (s π)) b

structure SubCondition_3 : Prop where
  model {Γ : EtaleCoordinates} {C} {n : Γ.P → ℕ} {a} : submonoidEnd Γ C → lamInProof n → ComapDistinctCondition Γ (fun π => Fin (n π + 1) × Fin (n π + 1)) a →
    submoduleInProof_43 Γ fun π x => ModelInProof (a π x) (C π x).z
  branch {Γ C X s b} : EtaleCoordinatesFrameCurParData Γ C X s b → submoduleInProof_43 Γ fun π x => AnalyticOnNhdSubfieldCondition (X π x) (b π x)
  exact {Γ : EtaleCoordinates} {C X s b} {N : Γ.P → ℕ} : EtaleCoordinatesFrameCurParData Γ C X s b → lamInProof N → submoduleInProof_43 Γ fun π x => PlaceCondition_7 (N π) (X π x) (b π x)
  normLePow {Γ : EtaleCoordinates} {C X s b} {L M : Γ.P → ℕ} {Q} : EtaleCoordinatesFrameCurParData Γ C X s b → lamInProof L → lamInProof M →
    ComapDistinctCondition_3 Γ C (fun π => Fin (M π)) Q → submoduleInProof_43 Γ fun π x => Set.range (Q π x) = normLePow (X π x) (b π x) (L π)
  valuationBound_2 {Γ : EtaleCoordinates} {C X s b} {w L : Γ.P → ℕ} : EtaleCoordinatesFrameCurParData Γ C X s b → lamInProof L →
    submoduleInProof_43 Γ fun π x => AtTopMeasureCondition (X π x) (s π) (w π) (L π)
  basis {Γ : EtaleCoordinates} {C X s b} {w r : Γ.P → ℕ} {f} : EtaleCoordinatesFrameCurParData Γ C X s b → lamInProof w → lamInProof r →
    ComapDistinctCondition_2 Γ C (fun π => Fin (r π)) f → submoduleInProof_43 Γ fun π x => BijectiveOfRealCondition (X π x) (w π) (f π x)
  pair {Γ : EtaleCoordinates} {C X s b u φ} : EtaleCoordinatesFrameCurParData Γ C X s b → ComapDistinctCondition Γ (fun π => Fin (s π)) u → LamToNatCondition Γ C φ →
    (∀ π x, AnalyticOnNhdSubfieldCondition (X π x) (b π x) ∧ φ π x ∈ (X π x).R 2 0) → SubmoduleAckBoundCondition Γ fun π x => evalEqZero (X π x) (b π x) (u π x) (φ π x)
  fixed {Γ : EtaleCoordinates} {C X s b} {g n₀ n₁ N : Γ.P → ℕ} {e : ∀ π x w, Fin (dim (g π) w) → (C π x).K} :
    EtaleCoordinatesFrameCurParData Γ C X s b → lamInProof g → lamInProof n₀ → lamInProof n₁ → lamInProof N →
    (ComapDistinctCondition_2 Γ C (fun π => IntermediateFieldAlgebraicClosure (g π) (n₀ π) (n₁ π)) fun π x j => e π x j.1 j.2) →
      submoduleInProof_43 Γ fun π x => DistCondition (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z (X π x) (b π x) (e π x)
  submoduleGtDistCondition {Γ : EtaleCoordinates} {C} {s g n₀ n₁ N : Γ.P → ℕ} {b : ∀ π, Γ.X π → Fin (s π) → ℂ}
    {R : ∀ π x, Frame ℂ (C π x).K → (IntermediateFieldAlgebraicClosure (g π) (n₀ π) (n₁ π) → (C π x).K) → Prop} : submonoidEnd Γ C → lamInProof s →
    ComapDistinctCondition Γ (fun π => Fin (s π)) b → lamInProof g → lamInProof n₀ → lamInProof n₁ → lamInProof N → (∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ)
      (X : ∀ π x, Frame ℂ (ρ.expMemC C π x).K) (e : ∀ π x w, Fin (dim (g (ρ.par π)) w) → (ρ.expMemC C π x).K),
      (LamToNatCondition Γ' (ρ.expMemC C) fun π x => (X π x).x) → (ComapDistinctCondition_2 Γ' (ρ.expMemC C)
        (fun π => IntermediateFieldAlgebraicClosure (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π))) fun π x j => e π x j.1 j.2) →
      (∀ π x, DistCondition (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π)) (N (ρ.par π)) (N (ρ.par π)) (ρ.expMemC C π x).z (X π x)
        (b _ (ρ.pt x)) (e π x)) → submoduleInProof_43 Γ' fun π x => R _ (ρ.pt x) (X π x) fun j => e π x j.1 j.2) →
      submoduleInProof_43 Γ fun π x => ∃ X e, DistCondition (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z X (b π x) e ∧
        R π x X fun j => e j.1 j.2
  fderivEqZero_3 {Γ : EtaleCoordinates} {s r n' a : Γ.P → ℕ} {b} {u : ∀ π, Γ.X π → Fin (r π) → Fin (s π) → ℂ}
    (p : ∀ π, Fin (n' π) → MvPolynomial (Fin (s π)) ℤ) : lamInProof s → lamInProof r → lamInProof n' → lamInProof a →
    (∀ π j, primrecInProof_2 (p π j) ≤ a π) → ComapDistinctCondition Γ (fun π => Fin (s π)) b →
    (ComapDistinctCondition Γ (fun π => Fin (r π) × Fin (s π)) fun π x j => u π x j.1 j.2) → submoduleInProof_43 Γ fun π x => LinearIndependentAevalCondition (p π) (b π x) (u π x)

def CoeffFrameCondition : Prop := AlgebraMapCondition fun k K _ _ _ => ∀ (z : Fin 2 → K) (g n₀ n₁ N s : ℕ),
  {X : Frame k K | ∃ (j : Fin 2) (l l' : ℕ), X.x = l' + (z j - l)⁻¹}.Countable ∧ ∀ X : Frame k K,
    {b : Fin s → k | PlaceCondition_7 N X b}.Countable ∧ ∀ b : Fin s → k, {f : IntermediateFieldAlgebraicClosure g n₀ n₁ → K |
      ∃ e, DistCondition g n₀ n₁ N N z X b e ∧ f = fun j => e j.1 j.2}.Countable

def LamMvPolynomialCondition_2 : Prop := ∃ c : ℕ × ℕ × ℕ → ℕ, lamInProof c ∧ ∀ (K : Type) [Field K] [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K]
  (z : Fin 2 → K) (G : MvPolynomial (Fin 2) AlgebraicClosureCarrier) (g n n₀ n₁ N : ℕ), SmoothCurve.CoeffConditionCondition n z G → genusImpl AlgebraicClosureCarrier K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → c (n, n₀, n₁) ≤ N → ∃ (X : Frame AlgebraicClosureCarrier K) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier)
    (e : ∀ w, Fin (dim g w) → K), PlaceCondition_7 N X b ∧ DistCondition g n₀ n₁ N N z X b e

def ValFrameConditionCondition_2 : Prop := Val.FrameCondition_7 fun k K _ _ _ X s b => ∀ L, ∃ M ≤ s * s * (L + 1) * asIdealEqP X,
  ∃ Q : Fin M → PlaceImpl k K, Set.range Q = normLePow X b L

def Lift : Prop := ∀ (K : Type) [Field K] [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] (z : Fin 2 → K) (X : Frame AlgebraicClosureCarrier K),
  adjoin AlgebraicClosureCarrier (Set.range z) = ⊤ → ∃ (σ : AlgebraicClosureCarrier →+* ℂ) (C : FieldAlgTopParData) (j : K →+* C.K) (X' : Frame ℂ C.K)
    (sp : PlaceImpl AlgebraicClosureCarrier K → PlaceImpl ℂ C.K), C.z = j ∘ z ∧ X'.x = j X.x ∧
    subfieldInProof_3 (pure () : Ultrafilter Unit) (F := fun _ => C.K) (fun _ => σ) (fun _ => j) ∧
    SubringIsHomogeneousOneData (pure () : Ultrafilter Unit) (F := fun _ => C.K) (fun _ => σ) (fun _ => j) (fun _ => sp) ∧
    (∀ (n : ℕ) (a : Fin (n + 1) × Fin (n + 1) → AlgebraicClosureCarrier), ModelInProof a z → ModelInProof (σ ∘ a) C.z ∧ C.TotalDegreeTopCondition (2 * n)) ∧
    ∀ (N s : ℕ) (b : Fin s → AlgebraicClosureCarrier), PlaceCondition_7 N X b → PlaceCondition_7 N X' (σ ∘ b)

def MatrixLamCondition : Prop := ∀ (P : Type) [CardNatAbsCondition P] (V J : P → Type) (r : P → ℕ)
  (A : ∀ π (τ : IsCompactContDiffCondition (V π)), Matrix (Fin (r π)) (J π) τ.k) (ω : ∀ π, IsCompactContDiffCondition (V π) → J π → ℝ), lamInProof r → FormsNcardCondition J →
  (LamCondition_18 (fun π => Fin (r π) × J π) fun _ _ ρ j => AlgImpl (fun π => V (ρ π)) fun π τ => A (ρ π) τ (j π).1 (j π).2) →
  (LamCondition_18 J fun _ _ ρ j => ProjectiveVarietiesCondition (fun π => V (ρ π)) fun π τ => ω (ρ π) τ (j π)) →
    (ProjectiveVarietiesCondition V fun π τ => submatrixDet τ.v (A π τ) (ω π τ)) ∧ (ProjectiveVarietiesCondition V fun π τ => maxTop τ.v (A π τ) (ω π τ)) ∧
      ∀ p : ∀ π (τ : IsCompactContDiffCondition (V π)), Fin (r π) → τ.k, AlgCondition V (fun π => Fin (r π)) p →
        ProjectiveVarietiesCondition V fun π τ => idealMembership_2 τ.v (A π τ) (ω π τ) (p π τ)

def LamCondition_11 : Prop := ∀ (P : Type) [CardNatAbsCondition P] (V : P → Type) (s M w : P → ℕ) (b : ∀ π, Fin (s π) → V π)
  (ξ : ∀ π, Fin (M π) → V π) (j : ∀ π, Fin (M π)), lamInProof s → lamInProof w →
    ProjectiveVarietiesCondition V fun π τ => wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π) (j π)

def LamCondition_23 : Prop := ∀ (P : Type) [CardNatAbsCondition P] (V : P → Type) (S : P → DepTauCardDepData) (z : ∀ π, PowBoundAddBoundLamSqLeData (V π) (S π)) (J : P → ℕ),
  lamInProof S → lamInProof J → EvenEvenData V fun π τ => ((z π).map τ.φ).minIntegralIdentity (J π) τ.v

def MatrixLamCondition_3 : Prop := ∀ (P : Type) [CardNatAbsCondition P] (V : P → Type) (g s M : P → ℕ)
  (z : ∀ π, SlopeInequality.MatrixAddRightEmbeddingData.MatrixInProof (V π) (g π) (s π) (M π)), lamInProof g → lamInProof s → lamInProof M →
    (EvenEvenData V fun π τ => ((z π).map τ.φ).logInProof_16 τ.v) ∧ (EvenEvenData V fun π τ => ((z π).map τ.φ).logSubmatrixDet τ.v) ∧
      EvenEvenData V fun π τ => ((z π).map τ.φ).comapDistinct τ.v

def SubConditionLiftCondition_3 : Prop := CramerGeneratesSolutionsGlobalData → roleInProof → SubCondition_3
def FilterConditionFreeRingCondition : Prop := CramerGeneratesSolutionsGlobalData → roleInProof → CoeffFrameCondition
def SubConditionLiftCondition_2 : Prop := CramerGeneratesSolutionsGlobalData → roleInProof → SubCondition_3 → Lift → LamMvPolynomialCondition_2
def LiftLamConditionCondition : Prop := CramerGeneratesSolutionsGlobalData → roleInProof → ValFrameConditionCondition_2
def LiftConeConditionCondition : Prop := CramerGeneratesSolutionsGlobalData → Lift
def LamConditionSubConditionCondition : Prop := PullAlgLamProjData → PullLamAtomProjData → MatrixLamCondition ∧ LamCondition_11
def LamConditionSubConditionCondition_2 : Prop := PullAlgLamProjData → PullLamAtomProjData → PullLamLogProjData → MatrixLamCondition → LamCondition_11 → LamCondition_23
def LamConditionSubConditionCondition_3 : Prop := PullAlgLamProjData → PullLamAtomProjData → PullLamLogProjData → MatrixLamCondition → LamCondition_11 → MatrixLamCondition_3
def SubConditionLiftCondition : Prop := CramerGeneratesSolutionsGlobalData → roleInProof → SubCondition_3 → CoeffFrameCondition → LamMvPolynomialCondition_2 → ValFrameConditionCondition_2 → Lift → MatrixLamCondition → LamCondition_11 → DataImpl.LamGenusCondition
def SubConditionLiftCondition_4 : Prop := CramerGeneratesSolutionsGlobalData → roleInProof → GenusConditionCondition_5 → GenusConditionDerivationCondition_2 → SubCondition_3 → CoeffFrameCondition → ValFrameConditionCondition_2 → Lift → LamCondition_23 →
  DataImpl.SubringOrderExponentTestData.LamMvPolynomialCondition
def GenusConditionCardCarrierCondition : Prop := CramerGeneratesSolutionsGlobalData → roleInProof → GenusConditionMatrixCondition → SlopeInequality.GenusCondition_3 → SlopeInequality.FrameGenusCondition → SlopeInequality.CardCarrier → SubCondition_3 → CoeffFrameCondition → ValFrameConditionCondition_2 → Lift →
  MatrixLamCondition_3 → DataImpl.LamGenusCondition → SlopeInequality.LamNumberFieldCondition

end Arithmetic.EffectiveFormImpl
