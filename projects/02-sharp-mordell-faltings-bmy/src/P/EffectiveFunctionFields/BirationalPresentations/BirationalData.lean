module
public import P.EffectiveFunctionFields.BirationalPresentations.LiftCondition4
public import P.EffectiveFunctionFields.BirationalPresentations.IdealMvPolynomialCondition
public import P.EffectiveVojtaInequality.DegreeOneTransfer.EffectiveFormLiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction.EffectiveFormImpl
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.ModelProximityRelations
open Arithmetic.V.DegreeOneTransfer (NumberFieldMaxCondition NumberFieldIdealCondition NumberFieldLogCondition_2)
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier BallEtaleSizedIteratesData)
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Fintype (card)

def PrimeSubfieldCondition_38 {ι : Type} (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (u : ι) (k : ℕ) (τ : ι → ℝ)
    (γ : ℝ) : Prop := ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : Pt p ι (ResidueGeometry.PrimeFieldClosure p), AevalConditionAevalCondition S D x₀ →
  ∃ P R : MatrixCoeffCarrier (ResidueGeometry.PrimeFieldClosure p) 2 ι, P ∈ submoduleDep p _ _ τ γ ∧ P ∈ submoduleDep p _ _ 1 k ∧ R ∈ submoduleDep p _ _ 1 k ∧
    ev (ResidueGeometry.PrimeFieldClosure p) _ x₀ P ≠ 0 ∧ ∀ x : Pt p ι (ResidueGeometry.PrimeFieldClosure p), AevalConditionAevalCondition S D x →
      ev (ResidueGeometry.PrimeFieldClosure p) _ x P = (x u).coeff 0 ^ p * ev (ResidueGeometry.PrimeFieldClosure p) _ x R

variable (G : ℕ → ℕ)

def SizedNumberFieldCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : NormedAddCommGroupInnerProduct ι) (u : ι) (g : ℕ), 𝒟.SizedImpl g →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ (J γ : ℝ) (x : ι → 𝓞 F) (τ : ι → ℝ),
    G g * logDiscr F ≤ J → AevalCondition_7 (Set.range 𝒟.rel) x → aeval x 𝒟.E ≠ 0 → (∀ l, varLocalHeight (x l) ≤ τ l * J ∧ τ l ≤ g) → 0 ≤ γ →
    PrimeSubfieldCondition_38 (Set.range 𝒟.rel) 𝒟.E u g τ γ → intLogHeight (Algebra.norm ℤ (x u)) < (finrank ℚ F * γ + 1 / g) * J

def MvPolynomialCardCondition_56 : Prop := ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (S : Set (MvPolynomial (ι ⊕ ι') ℤ))
  (u : ι) (g : ℕ), card ι + card ι' ≤ g → BoundedDegreeCondition_7 g S →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ (J γ : ℝ) (x : ι → 𝓞 F) (t : ι' → F) (τ : ι → ℝ),
    G g * logDiscr F ≤ J → AevalCondition_7 S (Sum.elim (fun l => (x l : F)) t) → (∀ l, varLocalHeight (x l) ≤ τ l * J ∧ τ l ≤ g) → 0 ≤ γ →
    PrimeSubfieldCondition_30 (Ideal.span S) u g τ γ → intLogHeight (Algebra.norm ℤ (x u)) < (finrank ℚ F * γ + 1 / g) * J

def MvPolynomialCardCondition_11 : Prop :=
  ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι)
    (g : ℕ), card ι + card ζ + card φ ≤ g → BoundedDegreeCondition_7 g S → PrimeSubfieldCondition_8 (Ideal.span S) z β g →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), G g * logDiscr F ≤ J → AevalCondition_7 S t →
        (∀ f i, ht (t (z f i)) ≤ g * J) → (∀ f, t (β f) ≠ 0 ∧ ht (t (β f)) ≤ g * J) →
        (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, G g * Real.log (v (t (z (a v) i))) ≤ J) →
        g * infinitePlaceMult_2 (fun f => t (β f)) a b < J

def LiftCondition_214 : Prop := NumberFieldMaxCondition → BallEtaleSizedIteratesData → PrimeCharPCondition_42 → ∀ G G', Lift G G' → CardNumberFieldCondition_10 G →
  MvPolynomialBoundedDegreeCondition_2 G → SizedRelCondition G → ValuationNatAbsCondition G → MvPolynomialTotalDegreeCondition_53 G → SizedNumberFieldCondition G'
def LiftValuationConditionCondition_5 : Prop := NumberFieldMaxCondition → ∀ G G', Lift G G' → PolynomialMvPolynomialNumRelData G → ArithmeticConditionCondition_2 G →
  SizedNumberFieldCondition G → MvPolynomialCardCondition_56 G'
def LiftValuationConditionCondition_3 : Prop := NumberFieldMaxCondition → BallEtaleSizedIteratesData → ∀ G G', Lift G G' → CardNumberFieldCondition G → MvPolynomialCardCondition_56 G →
  MvPolynomialCardCondition_11 G'
def ValuationConditionCondition_47 : Prop := NumberFieldMaxCondition → ∀ G, ValuationCondition G → MvPolynomialCardCondition_11 G → IdealMvPolynomialCondition_17

structure BirationalData : Prop where
  bGt : ValuationConditionJumpCondition
  house : NumberFieldMaxCondition
  hGGIndepHspanHsize : BallEtaleSizedIteratesData
  finrankCastPos : NumberFieldIdealCondition
  denominator : NumberFieldLogCondition_2
  dual : WittVectorMethod.Core.AddSubgroupMatrixCondition_5
  wide : LiftSubmoduleMatrixCondition_2
  specialize : LiftSubmoduleMatrixCondition
  flowInProof_2 : SubmoduleMatrixCoreCondition_4
  merge : EffectiveFormLiftCondition_2
  power : PolynomialMvPolynomialCondition_16
  extract : CharZeroExceptionalCondition_2
  root : PrimeIsAlgClosedCondition_8
  componentsInProof : LiftHeightTransferCondition_8
  determinant : ArithmeticCondition_25
  birationalInProof_13 : ArithmeticHyperbolicCondition_10
  transfer : HeightTransferCondition
  mvPolynomialLeFinrank : LiftHeightTransferCondition_6
  step : WittVectorCondition_7
  chartImpl : ConeConditionCondition_2
  arithmeticEffectiveForm_2 : LiftCondition_50
  projection : LiftConditionCondition_2
  components : PrimeCharPCondition_42
  simple : IsAlgClosedPolynomialCondition
  reduced : PolynomialMvPolynomialCondition_17
  rootIff : LiftLiftConditionCondition_9
  retraction : LiftLiftConditionCondition_6
  one : LiftLiftConditionCondition_7
  zero : LiftCondition_20
  normal : LiftCondition_96
  kill : ArithmeticAllDegreesFormCondition_13
  algebra : LiftCondition_127
  diagonal : LiftCondition_214
  integral : LiftValuationConditionCondition_5
  point : LiftValuationConditionCondition_3

theorem jumpLift (bGt : ValuationConditionJumpCondition) {G : ℕ → ℕ} (hG : ValuationCondition G) (i j : ℕ) :
    ClosedConditionDimCondition 1 (jump^[i] G) (jump^[1 + j + i] G) ∧ Lift (jump^[i] G) (jump^[1 + j + i] G) := by
  have good : ∀ i, ValuationCondition (jump^[i] G) := fun i => by
    induction i with
    | zero => exact hG
    | succ i ih => rw [Function.iterate_succ_apply']; exact (bGt _ ih).2.2.1
  have h : ClosedConditionDimCondition 1 (jump^[i] G) (jump^[1 + j + i] G) := by
    rw [Function.iterate_add_apply]
    exact (bGt _ (good i)).2.2.2.2.2.2.2.2.2.1 1 j
  exact ⟨h, ((bGt _ (good i)).2.2.2.2.2.2.2.2.2.2 0 _ h).1⟩

theorem jumpInProof_13 (s : BirationalData) {G : ℕ → ℕ} (hG : ValuationCondition G) (maxInProof_9 : CardCondition_16 G) :
    MvPolynomialCardCondition_11 (jump^[7] G) := by
  have L := fun i j => (jumpLift s.bGt hG i j).2
  have J := fun i j => (jumpLift s.bGt hG i j).1
  have det := s.determinant s.power _ _ (L 0 0)
  have inlEqMvPolynomial := s.birationalInProof_13 _ _ (L 0 0)
  have mvPolynomialLeFinrank := s.mvPolynomialLeFinrank _ _ (L 0 0)
  have powerSeriesEqTeichmuller := fun j => s.rootIff _ _ (L 0 j)
  have form := s.normal s.components s.root s.simple s.reduced _ _ (L 2 0) (powerSeriesEqTeichmuller 1)
    (s.one s.components _ _ (L 1 0) (powerSeriesEqTeichmuller 0)) (s.zero s.components s.power _ _ (L 1 0) (powerSeriesEqTeichmuller 0))
  have kill := s.kill s.components (s.retraction s.components) _ _ (L 3 0) (powerSeriesEqTeichmuller 2) form
  have diag := s.diagonal s.house s.hGGIndepHspanHsize s.components _ _ (L 4 0) (s.wide _ _ (L 0 3) maxInProof_9)
    (s.specialize _ _ (L 0 3)) (powerSeriesEqTeichmuller 3) kill (s.algebra s.hGGIndepHspanHsize s.components _ _ (L 0 3))
  have chartImpl := s.chartImpl s.extract _ _ (J 2 2) (s.transfer _ _ (L 1 0) det inlEqMvPolynomial) (s.step _ _ (L 1 0) det inlEqMvPolynomial mvPolynomialLeFinrank)
  have proj := s.projection _ _ (J 2 2)
    (s.arithmeticEffectiveForm_2 s.root _ _ (L 1 0) (s.componentsInProof s.power _ _ (L 0 0)) det inlEqMvPolynomial mvPolynomialLeFinrank)
  exact s.point s.house s.hGGIndepHspanHsize _ _ (L 6 0)
    (s.merge s.finrankCastPos s.denominator _ _ (L 1 4) (s.flowInProof_2 s.dual _ _ (L 0 0)).1)
    (s.integral s.house _ _ (L 5 0) proj chartImpl diag)

end Arithmetic.CurveReduction.EffectiveFormImpl
