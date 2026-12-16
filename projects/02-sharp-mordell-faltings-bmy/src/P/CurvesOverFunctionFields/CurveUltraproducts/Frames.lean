import P.CurvesOverFunctionFields.CurveUltraproducts.Aeval
import P.CurvesOverFunctionFields.LocalNodalReduction.OrderOneCentersIsolated

noncomputable section

namespace Arithmetic.Parshin.UnivFilterCondition

open Module FunctionFieldCurves IntermediateField Filter
open scoped Classical

set_option linter.unusedVariables false

section One

variable {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ} (b : Fin s → k)

def sumIdentity_5 (c : k) (ψ : PlaceImpl k K → k) : k := ∑ᶠ (y : PlaceImpl k K) (_ : y.oneLeFinrank 1 (X.x - algebraMap k K c)), ψ y

def normLePow (L : ℕ) : Set (PlaceImpl k K) := {P | P.oneLeFinrank 0 X.x ∧ P.val X.x ∉ Set.range b ∧
  ∃ (i j : Fin s) (l : ℕ), l ≤ L ∧ P.val X.x = b i + l * (b j - b i)}

def ValuationSubringMvPolynomial : Prop := ∀ i, (∃ n : ℕ, b i = n) ∨ ∃ y : PlaceImpl k K, y.oneLeFinrank 0 X.x ∧ X.K y ≠ 0 ∧ y.val X.x = b i

def BijectiveOfRealCondition (w : ℕ) {r : ℕ} (f : Fin r → K) : Prop :=
  LinearIndependent k f ∧ Submodule.span k (.range f) = X.R w 0

def schemeSetting (z : Fin 2 → K) (J : ℕ × ℕ × ℕ) (φ : K) : k :=
  sumIdentity_5 X J.1 fun y => y.val φ * y.val (z 0) ^ J.2.1 * y.val (z 1) ^ J.2.2

end One

section IsClosedIsOpenCondition

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀] [Algebra k₀ F₀]
  [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (φ : I → k₀ → k) (Φ : ∀ i, F₀ → F i)

structure subfieldInProof_3 : Prop where
  const : FilterNatCastData (U : Filter I) (B := fun _ => k) φ
  hom : FilterNatCastData (U : Filter I) Φ
  comm : ∀ c, ∀ᶠ i in U, Φ i (algebraMap k₀ F₀ c) = algebraMap k (F i) (φ i c)
  gen : ∃ z : Finset F₀, ∀ᶠ i in U, adjoin k (Φ i '' z) = ⊤

def IsHomogeneousTendstoCondition (Q : ∀ i, PlaceImpl k (F i)) (P : PlaceImpl k₀ F₀) : Prop := ∀ f, f ∈ P.R ↔ ∀ᶠ i in U, Φ i f ∈ (Q i).R

def LeadInlCarrier (Q : ∀ i, PlaceImpl k (F i)) : Prop := ∀ f, ∀ᶠ i in U, Φ i f ∈ (Q i).R

structure SubringIsHomogeneousOneData (sp : ∀ i, PlaceImpl k₀ F₀ → PlaceImpl k (F i)) : Prop where
  ord : ∀ P f, ∀ᶠ i in U, (sp i P).valuationIdentity (Φ i f) = P.valuationIdentity f
  ge : ∀ P n f, ∀ᶠ i in U, (sp i P).oneLeFinrank n (Φ i f) ↔ P.oneLeFinrank n f
  val : ∀ P f, ∀ᶠ i in U, (sp i P).val (Φ i f) = φ i (P.val f)
  inj : ∀ P P', P ≠ P' → ∀ᶠ i in U, sp i P ≠ sp i P'
  all : ∀ Q : ∀ i, PlaceImpl k (F i), LeadInlCarrier U Φ Q ∨ ∃ P, ∀ᶠ i in U, Q i = sp i P
  gEqInl : ∀ f, ∀ᶠ i in U, ∀ Q : PlaceImpl k (F i), Q.valuationIdentity (Φ i f) ≠ 0 → ∃ P, P.valuationIdentity f ≠ 0 ∧ Q = sp i P

end IsClosedIsOpenCondition

def UltrafilterSubfieldCondition_2 (p : ∀ (I : Type) (_ : Ultrafilter I) (k₀ F₀ k : Type) (F : I → Type) [Field k₀] [Field F₀] [Algebra k₀ F₀]
    [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (_ : I → k₀ → k), (∀ i, F₀ → F i) → Prop) : Prop :=
  ∀ (I : Type) (U : Ultrafilter I) (k₀ F₀ k : Type) (F : I → Type) [Field k₀] [Field F₀] [Algebra k₀ F₀] [Field k]
    [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [IrreducibleSubmoduleCondition k₀ F₀] [∀ i, IrreducibleSubmoduleCondition k (F i)] (φ : I → k₀ → k)
    (Φ : ∀ i, F₀ → F i), subfieldInProof_3 U φ Φ → p I U k₀ F₀ k F φ Φ

def FramePlaceCondition_12 (p : ∀ (I : Type) (_ : Ultrafilter I) (k₀ F₀ k : Type) (F : I → Type) [Field k₀] [Field F₀] [Algebra k₀ F₀]
    [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (_ : I → k₀ → k) (_ : ∀ i, F₀ → F i) (_ : Frame k₀ F₀)
    (_ : ∀ i, Frame k (F i)), (∀ i, PlaceImpl k₀ F₀ → PlaceImpl k (F i)) → Prop) : Prop :=
  UltrafilterSubfieldCondition_2 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (X₀ : Frame k₀ F₀) (X : ∀ i, Frame k (F i))
    (sp : ∀ i, PlaceImpl k₀ F₀ → PlaceImpl k (F i)), (∀ᶠ i in U, (X i).x = Φ i X₀.x) → SubringIsHomogeneousOneData U φ Φ sp →
      p I U k₀ F₀ k F φ Φ X₀ X sp

def DerivationFamCondition : Prop := UltrafilterSubfieldCondition_2 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (X₀ : Frame k₀ F₀)
  (D : ∀ i, Derivation k (F i) (F i)) (f : F₀), ∀ᶠ i in U, D i (Φ i f) = Φ i (X₀.D f) * D i (Φ i X₀.x)

def FramesImpl : Prop := UltrafilterSubfieldCondition_2 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ X₀ : Frame k₀ F₀,
  ∃ X : ∀ i, Frame k (F i), ∀ᶠ i in U, (X i).x = Φ i X₀.x

def Indep : Prop := UltrafilterSubfieldCondition_2 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (r : ℕ) (f : Fin r → F₀), LinearIndependent k₀ f →
  ∀ᶠ i in U, LinearIndependent k fun j => Φ i (f j)

def PlaceValuationIdentityCondition_17 : Prop := UltrafilterSubfieldCondition_2 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ Q : ∀ i, PlaceImpl k (F i),
  (LeadInlCarrier U Φ Q ∨ ∃ P : PlaceImpl k₀ F₀, IsHomogeneousTendstoCondition U Φ Q P) ∧ ∀ P : PlaceImpl k₀ F₀, IsHomogeneousTendstoCondition U Φ Q P → ∀ f, ∀ᶠ i in U,
    0 < (Q i).valuationIdentity (Φ i P.aevalIff_4) ∧ (Q i).valuationIdentity (Φ i f) = P.valuationIdentity f * (Q i).valuationIdentity (Φ i P.aevalIff_4) ∧
      (Q i).val (Φ i f) = φ i (P.val f)

def MatrixCondition_6 : Prop := UltrafilterSubfieldCondition_2 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (x : F₀) (n : ℕ) (e : Fin n → F₀),
  Submodule.span k₀⟮x⟯ (.range e) = ⊤ → ∀ᶠ i in U, Submodule.span k⟮Φ i x⟯ (.range fun j => Φ i (e j)) = ⊤

def DegSubSummableDegData : Prop := UltrafilterSubfieldCondition_2 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ x : F₀, (∀ c, x ≠ algebraMap k₀ F₀ c) →
  ∀ᶠ i in U, (∀ c, Φ i x ≠ algebraMap k (F i) c) ∧ finrank k⟮Φ i x⟯ (F i) = finrank k₀⟮x⟯ F₀

def PlaceValuationIdentityCondition_15 : Prop := UltrafilterSubfieldCondition_2 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ P : PlaceImpl k₀ F₀, ∃ Q : ∀ i, PlaceImpl k (F i),
  IsHomogeneousTendstoCondition U Φ Q P ∧ (∀ᶠ i in U, (Q i).valuationIdentity (Φ i P.aevalIff_4) = 1) ∧ ∀ Q', IsHomogeneousTendstoCondition U Φ Q' P → ∀ᶠ i in U, Q' i = Q i

def primeAlgebraicNumbers : Prop := UltrafilterSubfieldCondition_2 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∃ sp, SubringIsHomogeneousOneData U φ Φ sp

def PadicAlgClCondition_2 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (X : Frame k K) (Q : PlaceImpl k K)
  (n : ℕ) (e : Fin n → K) (a : Fin n → Fin n → k⟮X.x⟯), Q.oneLeFinrank 0 X.x → Submodule.span k⟮X.x⟯ (.range e) = ⊤ →
  (∀ j, Q.oneLeFinrank 0 (e j) ∧ X.D (e j) = ∑ l, a j l • e l ∧ ∀ l, Q.oneLeFinrank 0 (a j l : K)) → X.K Q = 0

def BaseBaseIsAlgebraicYData : Prop := FramePlaceCondition_12 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp =>
  (∀ P, ∀ᶠ i in U, (X i).K (sp i P) = X₀.K P) ∧
  (∀ᶠ i in U, ∀ Q, (X i).K Q ≠ 0 → ∃ P, X₀.K P ≠ 0 ∧ Q = sp i P) ∧ ∀ᶠ i in U, genusImpl k (F i) = genusImpl k₀ F₀

def IdealIsPrimeCondition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (X : Frame k K) (w : ℕ),
  2 ≤ genusImpl k K → Module.Finite k (X.R w 0) ∧ (w = 1 → finrank k (X.R w 0) = genusImpl k K) ∧
    (2 ≤ w → finrank k (X.R w 0) = dim (genusImpl k K) w)

def SubgroupCoreConditionCondition : Prop := FramePlaceCondition_12 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ w : ℕ,
  (∀ q ∈ X₀.R w 0, ∀ᶠ i in U, Φ i q ∈ (X i).R w 0) ∧ (2 ≤ genusImpl k₀ F₀ → 0 < w → ∀ (r : ℕ) (f : Fin r → F₀),
    BijectiveOfRealCondition X₀ w f → ∀ᶠ i in U, BijectiveOfRealCondition (X i) w fun j => Φ i (f j))

def SubalgebraCoeffConditionCondition_3 : Prop := FramePlaceCondition_12 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (s : ℕ) (b : Fin s → k₀),
  (∀ᶠ i in U, AnalyticOnNhdSubfieldCondition (X i) (fun j => φ i (b j)) ↔ AnalyticOnNhdSubfieldCondition X₀ b) ∧
    (ValuationSubringMvPolynomial X₀ b → ∀ᶠ i in U, ValuationSubringMvPolynomial (X i) fun j => φ i (b j))

def PlaceSumIdentityCondition : Prop := FramePlaceCondition_12 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp =>
  (∀ (c : k₀) (matrixInProof_953 : PlaceImpl k₀ F₀ → k₀) (ψ : ∀ i, PlaceImpl k (F i) → k), (∀ P, ∀ᶠ i in U, ψ i (sp i P) = φ i (matrixInProof_953 P)) →
    ∀ᶠ i in U, sumIdentity_5 (X i) (φ i c) (ψ i) = φ i (sumIdentity_5 X₀ c matrixInProof_953)) ∧
  (∀ z J f, ∀ᶠ i in U, schemeSetting (X i) (fun j => Φ i (z j)) J (Φ i f) = φ i (schemeSetting X₀ z J f)) ∧
  ∀ (s : ℕ) (b : Fin s → k₀) (L : ℕ), (normLePow X₀ b L).Finite ∧
    ∀ᶠ i in U, normLePow (X i) (fun j => φ i (b j)) L = sp i '' normLePow X₀ b L

def IsCMCondition : Prop := FramePlaceCondition_12 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (s : ℕ) (b u : Fin s → k₀), AnalyticOnNhdSubfieldCondition X₀ b →
  ∀ η ∈ X₀.R 2 0, ∀ᶠ i in U, evalEqZero (X i) (fun j => φ i (b j)) (fun j => φ i (u j)) (Φ i η) = φ i (evalEqZero X₀ b u η)

def UniformBoundsAlgebraicNumbers : Prop := ∀ (I : Type) (U : Ultrafilter I) (B : I → Type) [∀ i, Field (B i)],
  ∃ (A : Type) (_ : Field A) (π : (∀ i, B i) →+* A), Function.Surjective π ∧ (∀ a, π a = 0 ↔ ∀ᶠ i in U, a i = 0) ∧
    ((∀ i, IsAlgClosed (B i)) → IsAlgClosed A) ∧ ((∀ i, CharZero (B i)) → CharZero A)

def Exists : Prop := ∀ (I : Type) (U : Ultrafilter I) (k : Type) (F : I → Type) [Field k] [∀ i, Field (F i)]
  [∀ i, Algebra k (F i)] [∀ i, IrreducibleSubmoduleCondition k (F i)] (z : ∀ i, Fin 2 → F i) (G : I → MvPolynomial (Fin 2) k) (n : ℕ)
  (κ : Type) [Finite κ] (a : κ → I → k),
  (∀ i, adjoin k (Set.range (z i)) = ⊤ ∧ G i ≠ 0 ∧ MvPolynomial.aeval (z i) (G i) = 0 ∧ (G i).totalDegree ≤ n) →
  (∀ m : Fin 2 →₀ ℕ, m 0 ≤ n → m 1 ≤ n → ∃ t, ∀ i, (G i).coeff m = a t i) →
  ∃ (k₀ F₀ : Type) (_ : Field k₀) (_ : Field F₀) (_ : Algebra k₀ F₀) (_ : IrreducibleSubmoduleCondition k₀ F₀) (_ : CharZero k₀)
    (φ : I → k₀ → k) (Φ : ∀ i, F₀ → F i) (z₀ : Fin 2 → F₀) (a₀ : κ → k₀), subfieldInProof_3 U φ Φ ∧
    adjoin k₀ (Set.range z₀) = ⊤ ∧ (∀ᶠ i in U, (∀ j, Φ i (z₀ j) = z i j) ∧ ∀ t, φ i (a₀ t) = a t i) ∧
    Algebra.IsAlgebraic (adjoin ℚ (Set.range a₀)) k₀

def SpaceAnalyticAtCondition : Prop := ∀ (k₀ F₀ : Type) [Field k₀] [Field F₀] [Algebra k₀ F₀] [IrreducibleSubmoduleCondition k₀ F₀],
  (∀ (k : Type) [Field k] [IsAlgClosed k] (i : k₀ →+* k), ∃ (F : Type) (_ : Field F) (_ : Algebra k F)
    (_ : IrreducibleSubmoduleCondition k F) (j : F₀ →+* F), subfieldInProof_3 (pure () : Ultrafilter Unit) (F := fun _ => F) (fun _ => i) fun _ => j) ∧
  ∀ (i : k₀ →+* k₀) (j : F₀ ≃+* F₀), (∀ c, j (algebraMap k₀ F₀ c) = algebraMap k₀ F₀ (i c)) →
    subfieldInProof_3 (pure () : Ultrafilter Unit) (F := fun _ => F₀) (fun _ => i) fun _ => j

def LiftCountCondition_4 : Prop := CardInjectiveSupportMonomialPrimes → DerivationFamCondition
def TowerConditionTowerCondition : Prop := CardInjectiveSupportMonomialPrimes → DerivationFamCondition → FramesImpl
def FamQuantitativeCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → DerivationFamCondition → FramesImpl → Indep
def MatrixConditionFramesCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_17
def MatrixConditionFramesCondition : Prop := MatrixCondition_6
def GroundLiftCondition : Prop := CardInjectiveSupportMonomialPrimes → FramesImpl → Indep → PlaceValuationIdentityCondition_17 → MatrixCondition_6 → DegSubSummableDegData
def MatrixConditionIndepCondition : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_17 → DegSubSummableDegData → PlaceValuationIdentityCondition_15
def ArithmeticConditionCondition_23 : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_17 → PlaceValuationIdentityCondition_15 → primeAlgebraicNumbers
def MatrixConditionIndepCondition_3 : Prop := CardInjectiveSupportMonomialPrimes → NodalReduction.FramePlaceCondition → PadicAlgClCondition_2
def MatrixConditionIndepCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → DerivationFamCondition → MatrixCondition_6 → PadicAlgClCondition_2 → BaseBaseIsAlgebraicYData
def GroundAvoidsCentersCondition : Prop := CardInjectiveSupportMonomialPrimes → IdealIsPrimeCondition
def GroundValConditionCondition : Prop := CardInjectiveSupportMonomialPrimes → Indep → BaseBaseIsAlgebraicYData → IdealIsPrimeCondition → SubgroupCoreConditionCondition
def ModelConditionCondition_11 : Prop := CardInjectiveSupportMonomialPrimes → BaseBaseIsAlgebraicYData → SubalgebraCoeffConditionCondition_3
def ValIsCMConditionCondition : Prop := CardInjectiveSupportMonomialPrimes → PlaceSumIdentityCondition
def IsCMConditionCardConditionCondition : Prop := Val.FrameConditionSubmoduleCondition → Val.PrimeCharPCondition_10 → SubgroupCoreConditionCondition → SubalgebraCoeffConditionCondition_3 → PlaceSumIdentityCondition → IsCMCondition
def PlaceConditionCondition : Prop := UniformBoundsAlgebraicNumbers
def ArithmeticCondition_276 : Prop := CardInjectiveSupportMonomialPrimes → UniformBoundsAlgebraicNumbers → Exists
def FamIndepCondition : Prop := CardInjectiveSupportMonomialPrimes → SpaceAnalyticAtCondition

structure ModelCondition : Prop where
  deriv : DerivationFamCondition
  frames : FramesImpl
  degree : DegSubSummableDegData
  maximalIdealEqLog : primeAlgebraicNumbers
  canon : BaseBaseIsAlgebraicYData
  dim : IdealIsPrimeCondition
  formsImpl : SubgroupCoreConditionCondition
  leadingInProof_3 : SubalgebraCoeffConditionCondition_3
  prodEqCard : PlaceSumIdentityCondition
  mvPolynomialLeCard : IsCMCondition
  cardInProof_4 : Exists
  extend : SpaceAnalyticAtCondition

end Arithmetic.Parshin.UnivFilterCondition
