import P.SiegelModularVarieties.LieNormalizers.Base

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace F
section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (subMembershipSubalgebra : Set A → Prop)
def ClosedImpl (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {τ ∈ X | ∀ f ∈ T, f τ = 0}
def Subvariety (W : Set A) : Prop :=
  ClosedImpl X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, ClosedImpl X 𝓕 Y → ClosedImpl X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def chains (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, Subvariety X 𝓕 (c i) ∧ c i ⊆ W}
def dim (W : Set A) : ℕ := sSup (chains X 𝓕 W)
def defect (W : Set A) : ℤ := (sInf {n | ∃ S, subMembershipSubalgebra S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : ℕ) - (dim X 𝓕 W : ℤ)
def Optimal (V W : Set A) : Prop := Subvariety X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', Subvariety X 𝓕 W' → W ⊂ W' → W' ⊆ V → defect X 𝓕 subMembershipSubalgebra W < defect X 𝓕 subMembershipSubalgebra W'
def Atypical (S V W : Set A) : Prop :=
  ∃ T, subMembershipSubalgebra T ∧ T ⊆ S ∧ Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim X 𝓕 V + dim X 𝓕 T < dim X 𝓕 W + dim X 𝓕 S
def ClosedConditionCondition_2 : Prop := ∀ V, Subvariety X 𝓕 V → {W | Optimal X 𝓕 subMembershipSubalgebra V W}.Finite
def AtypFinite : Prop :=
  ∀ S V, subMembershipSubalgebra S → Subvariety X 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, Atypical X 𝓕 subMembershipSubalgebra S V Q) ∧ ∀ W, Atypical X 𝓕 subMembershipSubalgebra S V W → ∃ Q ∈ 𝒬, W ⊆ Q
def ClosedConditionIsLeastCondition : Prop := (∀ S, subMembershipSubalgebra S → Subvariety X 𝓕 S) ∧
  ∀ W, Subvariety X 𝓕 W → ∃ S, IsLeast {S | subMembershipSubalgebra S ∧ W ⊆ S} S
structure EmptyClosedUnionDimData : Prop where
  empty : ClosedImpl X 𝓕 ∅
  union : ∀ Y Z, ClosedImpl X 𝓕 Y → ClosedImpl X 𝓕 Z → ClosedImpl X 𝓕 (Y ∪ Z)
  wf : ∀ 𝒞 : Set (Set A), 𝒞.Nonempty → (∀ Y ∈ 𝒞, ClosedImpl X 𝓕 Y) → ∃ Y, Minimal (· ∈ 𝒞) Y
  bdd : BddAbove (chains X 𝓕 X)
structure SubInfinitePlaceBasicTagCases (R : A → A → Prop) : Prop where
  mem : ∀ τ τ', R τ τ' → τ ∈ X ∧ τ' ∈ X
  left : ∀ τ ∈ X, ∃ τ', R τ τ'
  right : ∀ τ' ∈ X, ∃ τ, R τ τ'
  fwd : ∀ f ∈ 𝓕, ∃ f' ∈ 𝓕, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)
  bwd : ∀ f' ∈ 𝓕, ∃ f ∈ 𝓕, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)
def evalDistinct (R : A → A → Prop) (W : Set A) : Set A := {τ' | ∃ τ ∈ W, R τ τ'}
def inrBound {G : Type} [Group G] (a : G → A → A) (Γ : Subgroup G) (W : Set A) : Set A :=
  {τ | ∃ γ ∈ Γ, ∃ τ' ∈ W, τ = a γ τ'}
end

section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)
def mvPolynomialIsHomogeneous_3 (K : Set ℂ) : Set (A → ℂ) :=
  {f | ∃ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧ f = fun τ => eval (θ τ) P}
abbrev isHomogeneousIdentity : Set (A → ℂ) := mvPolynomialIsHomogeneous_3 θ Set.univ
structure ModelInProof (𝒯 : Finset (Finset κ)) : Prop where
  ne : ∀ τ ∈ X, θ τ ≠ 0
  aevalIdentity_3 : ∀ τ ∈ X, ∃ T ∈ 𝒯, ∏ i ∈ T, θ τ i ≠ 0
  image : ∀ x : κ → ℂ, x ≠ 0 → (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
    (∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ τ ∈ X, eval (θ τ) P = 0) → eval x P = 0) →
      ∃ τ ∈ X, IdealIndRenameBindData (θ τ) x
def totalDegreeEqAeval (c₀ : κ) (τ : A) (c : κ) : ℂ := θ τ c / θ τ c₀
def existsDifferentiableOnMetric (c₀ : κ) (W : Set A) : Ideal (MvPolynomial κ ℂ) := vanishingIdeal ℂ (totalDegreeEqAeval θ c₀ '' {τ ∈ W | θ τ c₀ ≠ 0})
def aevalIdentity_26 (P : Ideal (MvPolynomial κ ℂ)) : Set A :=
  {τ ∈ X | ∀ Q ∈ P, ∀ k, Q.IsHomogeneous k → eval (θ τ) Q = 0}
def detLog (K : Set ℂ) (p : A) : Set A := {τ ∈ X | ∀ f ∈ mvPolynomialIsHomogeneous_3 θ K, f p = 0 → f τ = 0}
def MvPolynomialIsHomogeneousCondition_9 (K : Set ℂ) (W : Set A) : Prop := ∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k →
  (∀ τ ∈ W, eval (θ τ) P = 0) → P ∈ Submodule.span ℂ
    {Q : MvPolynomial κ ℂ | Q.IsHomogeneous k ∧ (∀ m, Q.coeff m ∈ K) ∧ ∀ τ ∈ W, eval (θ τ) Q = 0}
def ClosedConditionDimCondition_2 (σ : ℂ ≃+* ℂ) (p p' : A) : Prop := p ∈ X ∧ p' ∈ X ∧ IdealIndRenameBindData (fun i => σ (θ p i)) (θ p')
def ClosedConditionDimCondition (sp : A → Set A) (V : Set A) (p : A) : Prop := ∃ W, Subvariety X (isHomogeneousIdentity θ) W ∧ p ∈ W ∧ W ⊆ V ∧
  1 ≤ dim X (isHomogeneousIdentity θ) W ∧ ∀ τ ∈ W, dim X (isHomogeneousIdentity θ) (sp τ) ≤ dim X (isHomogeneousIdentity θ) (sp p) + dim X (isHomogeneousIdentity θ) W
end
def AlgebraicNumbersImpl : Subfield ℂ := (algebraicClosure ℚ ℂ).toSubfield
def IntermediateFieldFiniteDimensional {κ : Type} (E : Subfield ℂ) (d : ℕ) (x : κ → ℂ) : Prop :=
  ∃ L : IntermediateField E ℂ, FiniteDimensional E L ∧ Module.finrank E L ≤ d ∧ ∀ c₀ c, x c / x c₀ ∈ L
def MvPolynomialRenameCondition {κ : Type} {r : ℕ} (P : Ideal (MvPolynomial κ ℂ)) (j : Fin r → κ) : Prop :=
  ∀ R : MvPolynomial (Fin r) ℂ, rename j R ∈ P → R = 0
def mulEqSum {κ : Type} (P : Ideal (MvPolynomial κ ℂ)) : ℕ := sSup {r | ∃ j : Fin r → κ, MvPolynomialRenameCondition P j}
def idealMvPolynomial_5 {κ : Type} (K : Set ℂ) (x : κ → ℂ) : Ideal (MvPolynomial κ ℂ) :=
  Ideal.span {P | (∀ m, P.coeff m ∈ K) ∧ eval x P = 0}
section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (subMembershipSubalgebra : Set A → Prop) (sp : A → Set A) (EncArrTopEncData : Set A → ℕ → Prop)
structure Spec (ζ : ℂ) : Prop where
  top : subMembershipSubalgebra X
  sub : ∀ S, subMembershipSubalgebra S → Subvariety X (isHomogeneousIdentity θ) S ∧ MvPolynomialIsHomogeneousCondition_9 θ AlgebraicNumbersImpl S
  least : ∀ p ∈ X, IsLeast {S | subMembershipSubalgebra S ∧ p ∈ S} (sp p)
  overSpec : ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ p ∈ X, ∃ p', ClosedConditionDimCondition_2 X θ σ p p' ∧ dim X (isHomogeneousIdentity θ) (sp p') = dim X (isHomogeneousIdentity θ) (sp p)
  fin : ∀ N, {S | subMembershipSubalgebra S ∧ EncArrTopEncData S N}.Finite
def ClosedDimCondition_3 (E : Subfield ℂ) : Prop :=
  ∃ c k : ℕ, ∀ d : ℕ, ∀ p ∈ X, IntermediateFieldFiniteDimensional E d (θ p) → ∃ N ≤ c * d ^ k, EncArrTopEncData (sp p) N
def ClosedDimCondition : Prop := ∀ V, ClosedImpl X (isHomogeneousIdentity θ) V → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (r T : ℕ) (S : Finset A), 1 ≤ T →
  (∀ p ∈ S, p ∈ V ∧ dim X (isHomogeneousIdentity θ) (sp p) = r ∧ ∃ N ≤ T, EncArrTopEncData (sp p) N) →
  (∀ p ∈ S, ∀ q ∈ S, IdealIndRenameBindData (θ p) (θ q) → p = q) → C * (T : ℝ) ^ ε < S.card → ∃ p ∈ S, ClosedConditionDimCondition X θ sp V p
end

theorem closedIdentity_5 (𝓕 : Set (Pt g → ℂ)) : SiegelModularVarieties.ClosedImpl 𝓕 = ClosedImpl (pNeEval g) 𝓕 := rfl
theorem closedConditionIdentity_6 (𝓕 : Set (Pt g → ℂ)) : SiegelModularVarieties.ClosedCondition 𝓕 = Subvariety (pNeEval g) 𝓕 := rfl
theorem monotoneIdentity_3 (𝓕 : Set (Pt g → ℂ)) : SiegelModularVarieties.monotoneInProof_2 𝓕 = chains (pNeEval g) 𝓕 := rfl
theorem trdegEqAlgebraicIndependent (𝓕 : Set (Pt g → ℂ)) : SiegelModularVarieties.dim 𝓕 = dim (pNeEval g) 𝓕 := rfl
theorem subgroupSpanBoundEq (𝓕 : Set (Pt g → ℂ)) (Γ : Subgroup (submoduleAddSubmonoid g)) :
    SiegelModularVarieties.ClosedConditionCondition_2 𝓕 Γ = ClosedConditionCondition_2 (pNeEval g) 𝓕 (ArithmeticActionCondition Γ) := rfl
theorem spanBoundSubgroupEq (𝓕 : Set (Pt g → ℂ)) (Γ : Subgroup (submoduleAddSubmonoid g)) :
    SiegelModularVarieties.ClosedConditionCondition_3 𝓕 Γ = AtypFinite (pNeEval g) 𝓕 (ArithmeticActionCondition Γ) := rfl
theorem spanBoundIdentity_9 (M : ℕ) : (univSubgroup M : Set (Pt g → ℂ)) = isHomogeneousIdentity (spanBound M) := rfl
theorem inrBoundIdentity (Γ : Subgroup (submoduleAddSubmonoid g)) : fixedFieldMemIcc Γ = inrBound (fun γ : submoduleAddSubmonoid g => arithmeticActionImpl γ.1) Γ := rfl
theorem spanBoundIdentity_10 (E : Subfield ℂ) (M d : ℕ) (τ : Pt g) : SiegelModularVarieties.IntermediateFieldFiniteDimensional E M d τ = IntermediateFieldFiniteDimensional E d (spanBound M τ) := rfl

def IsDomainFiniteTypeCondition : Prop := ∀ (B R : Type) [CommRing B] [CommRing R] [IsDomain R] [Algebra B R] [Algebra.FiniteType B R],
  Function.Injective (algebraMap B R) → ∀ h : R, h ≠ 0 → ∃ D : B, D ≠ 0 ∧
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (φ : B →+* Ω), φ D ≠ 0 →
      ∃ ψ : R →+* Ω, ψ h ≠ 0 ∧ ∀ b, ψ (algebraMap B R b) = φ b
def submoduleMatrix_9 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)), P.IsPrime →
  (∀ r, r ≤ mulEqSum P ↔ ∃ j : Fin r → κ, MvPolynomialRenameCondition P j) ∧ mulEqSum P ≤ Fintype.card κ ∧
  (∀ P', P'.IsPrime → P < P' → mulEqSum P' < mulEqSum P) ∧
  ∀ h ∉ P, ∀ r, mulEqSum P = r + 1 → ∃ P', P'.IsPrime ∧ P < P' ∧ h ∉ P' ∧ mulEqSum P' = r
def colIdentityMemValuationSubring : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (x : κ → ℂ),
  (IsAlgClosed K → (idealMvPolynomial_5 K x).IsPrime) ∧
  (∀ Q ∈ idealMvPolynomial_5 K x, ∀ k, Q.IsHomogeneous k → Q ∈ Submodule.span ℂ
    {P : MvPolynomial κ ℂ | P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧ eval x P = 0}) ∧
  ∀ (r : ℕ) (j : Fin r → κ), MvPolynomialRenameCondition (idealMvPolynomial_5 K x) j ↔ AlgebraicIndependent K (x ∘ j)
def SubfieldCountableCondition : Prop := ∀ L : Subfield ℂ, Countable L →
  (∀ ι : L →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : L, σ y = ι y) ∧ ∀ r : ℕ, ∃ t : Fin r → ℂ, AlgebraicIndependent L t
def SubfieldCountableCondition_2 : Prop := ∀ E : Subfield ℂ, Countable E →
  (∀ (r : ℕ) (b t : Fin r → ℂ), AlgebraicIndependent E b → AlgebraicIndependent E t →
    ∃ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) ∧ ∀ i, σ (b i) = t i) ∧
  (∀ x : ℂ, {y | ∃ σ : ℂ ≃+* ℂ, (∀ e ∈ E, σ e = e) ∧ y = σ x}.Countable → IsAlgebraic E x) ∧
  ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), x ≠ 0 → (∀ c₀ c, IsAlgebraic E (x c / x c₀)) →
    ∃ (d : ℕ) (σ : Fin d → ℂ ≃+* ℂ), (∀ i, ∀ y ∈ E, σ i y = y) ∧ (∀ i, IntermediateFieldFiniteDimensional E d fun c => σ i (x c)) ∧
      IntermediateFieldFiniteDimensional E d x ∧ ∀ i i', IdealIndRenameBindData (fun c => σ i (x c)) (fun c => σ i' (x c)) → i = i'
def IdealMvPolynomialCondition_11 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) (K : Set ℂ), P.IsPrime → K.Countable →
  ∃ x ∈ zeroLocus ℂ P, ∀ Q : MvPolynomial κ ℂ, (∀ m, Q.coeff m ∈ K) → eval x Q = 0 → Q ∈ P
def MvPolynomialSubfieldCondition : Prop := ∀ s : Finset ℂ, ∃ e : ℕ, ∀ (κ : Type) [Fintype κ] (x : κ → ℂ) (c₀ : κ) (d : ℕ)
  (G : MvPolynomial κ ℂ), x c₀ = 1 → IntermediateFieldFiniteDimensional (Subfield.closure (s : Set ℂ)) d x → (∀ m, G.coeff m ∈ AlgebraicNumbersImpl) →
    eval x G ≠ 0 → ∃ x' ∈ zeroLocus ℂ (idealMvPolynomial_5 AlgebraicNumbersImpl x), eval x' G ≠ 0 ∧ IntermediateFieldFiniteDimensional ⊥ (e * d) x'

def submoduleMatrix : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)), EmptyClosedUnionDimData X 𝓕 →
  (∀ Y Z, ClosedImpl X 𝓕 Y → ClosedImpl X 𝓕 Z → ClosedImpl X 𝓕 (Y ∩ Z)) ∧
  (∀ W, ClosedImpl X 𝓕 W → {Y | Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ W) Y}.Finite ∧
    W = ⋃₀ {Y | Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ W) Y}) ∧
  (∀ 𝒞 : Set (Set A), 𝒞.Finite → (∀ Y ∈ 𝒞, ClosedImpl X 𝓕 Y) → ClosedImpl X 𝓕 (⋃₀ 𝒞) ∧
    ∀ W, Subvariety X 𝓕 W → W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y) ∧
  (∀ W W', W ⊆ W' → dim X 𝓕 W ≤ dim X 𝓕 W') ∧
  ∀ W, Subvariety X 𝓕 W → IsGreatest (chains X 𝓕 W) (dim X 𝓕 W) ∧
    ∀ W', Subvariety X 𝓕 W' → W ⊂ W' → dim X 𝓕 W < dim X 𝓕 W'
def submoduleMatrix_16 : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (subMembershipSubalgebra : Set A → Prop),
  EmptyClosedUnionDimData X 𝓕 → ClosedConditionIsLeastCondition X 𝓕 subMembershipSubalgebra → ClosedConditionCondition_2 X 𝓕 subMembershipSubalgebra → AtypFinite X 𝓕 subMembershipSubalgebra
def FlipClosedCondition : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (R : A → A → Prop), SubInfinitePlaceBasicTagCases X 𝓕 R →
  SubInfinitePlaceBasicTagCases X 𝓕 (flip R) ∧ ∀ W, ClosedImpl X 𝓕 W → ClosedImpl X 𝓕 (evalDistinct R W) ∧ (∀ τ τ', R τ τ' → (τ ∈ W ↔ τ' ∈ evalDistinct R W)) ∧
    evalDistinct (flip R) (evalDistinct R W) = W ∧ (Subvariety X 𝓕 W → Subvariety X 𝓕 (evalDistinct R W)) ∧
    chains X 𝓕 (evalDistinct R W) = chains X 𝓕 W
def SubgroupClosedCondition : Prop := ∀ (A G : Type) [Group G] (a : G → A → A) (Γ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ))
  (subMembershipSubalgebra setInProof_3 : Set A → Prop), EmptyClosedUnionDimData X 𝓕 →
  (∀ τ ∈ X, a 1 τ = τ ∧ ∀ γ ∈ Γ, a γ τ ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) τ = a δ (a γ τ)) →
  (∀ W, ClosedImpl X 𝓕 W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧ ∀ γ ∈ Γ, ClosedImpl X 𝓕 (a γ '' W)) →
  (∀ W, ClosedImpl X 𝓕' W ↔ ClosedImpl X 𝓕 W ∧ inrBound a Γ W = W) →
  (∀ S, subMembershipSubalgebra S → ∀ γ ∈ Γ, subMembershipSubalgebra (a γ '' S)) → (∀ S', setInProof_3 S' ↔ ∃ S, subMembershipSubalgebra S ∧ S' = inrBound a Γ S) → ClosedConditionIsLeastCondition X 𝓕 subMembershipSubalgebra →
  EmptyClosedUnionDimData X 𝓕' ∧ (∀ W, Subvariety X 𝓕 W → Subvariety X 𝓕' (inrBound a Γ W)) ∧ chains X 𝓕' X = chains X 𝓕 X ∧
    ClosedConditionIsLeastCondition X 𝓕' setInProof_3 ∧ (ClosedConditionCondition_2 X 𝓕 subMembershipSubalgebra → ClosedConditionCondition_2 X 𝓕' setInProof_3)

def ModelClosedConditionCondition_2 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, ModelInProof X θ 𝒯 →
  (∀ Y ⊆ X, Y.Nonempty → (∀ f ∈ isHomogeneousIdentity θ, ∀ f' ∈ isHomogeneousIdentity θ, (∀ τ ∈ Y, f τ * f' τ = 0) →
      (∀ τ ∈ Y, f τ = 0) ∨ ∀ τ ∈ Y, f' τ = 0) →
    Subvariety X (isHomogeneousIdentity θ) {τ ∈ X | ∀ f ∈ isHomogeneousIdentity θ, (∀ y ∈ Y, f y = 0) → f τ = 0}) ∧ ∀ c₀,
  (∀ W, Subvariety X (isHomogeneousIdentity θ) W → (∃ τ ∈ W, θ τ c₀ ≠ 0) → (existsDifferentiableOnMetric θ c₀ W).IsPrime ∧ aevalIdentity_26 X θ (existsDifferentiableOnMetric θ c₀ W) = W ∧
    ∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ existsDifferentiableOnMetric θ c₀ W) ∧
  ∀ P : Ideal (MvPolynomial κ ℂ), existsDifferentiableOnMetric θ c₀ X ≤ P →
    (∀ x ∈ zeroLocus ℂ P, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) → ∃ τ ∈ aevalIdentity_26 X θ P, θ τ c₀ ≠ 0 ∧ totalDegreeEqAeval θ c₀ τ = x) ∧
    (P.IsPrime → (∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ P) →
      Subvariety X (isHomogeneousIdentity θ) (aevalIdentity_26 X θ P) ∧ existsDifferentiableOnMetric θ c₀ (aevalIdentity_26 X θ P) = P)
def ModelClosedConditionCondition : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, ModelInProof X θ 𝒯 → EmptyClosedUnionDimData X (isHomogeneousIdentity θ) ∧
  ∀ W c₀, Subvariety X (isHomogeneousIdentity θ) W → (∃ τ ∈ W, θ τ c₀ ≠ 0) → dim X (isHomogeneousIdentity θ) W = mulEqSum (existsDifferentiableOnMetric θ c₀ W)
def subgroupInProof_7 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ),
  (∀ W, ClosedImpl X (isHomogeneousIdentity θ) W → (∃ s : Finset ℂ, ClosedImpl X (mvPolynomialIsHomogeneous_3 θ (Subfield.closure (s : Set ℂ))) W) ∧
    (∀ K, MvPolynomialIsHomogeneousCondition_9 θ K W → ClosedImpl X (mvPolynomialIsHomogeneous_3 θ K) W) ∧
    ∀ E : Finset A, (∀ τ ∈ E, τ ∈ X ∧ τ ∉ W) → ∃ f ∈ isHomogeneousIdentity θ, (∀ τ ∈ W, f τ = 0) ∧ ∀ τ ∈ E, f τ ≠ 0) ∧
  ∀ (K : Subfield ℂ) (W Y : Set A), Y ⊆ W → (∀ τ ∈ Y, θ τ ≠ 0 ∧ ∀ c₀ c, totalDegreeEqAeval θ c₀ τ c ∈ K) →
    (∀ f ∈ isHomogeneousIdentity θ, (∀ τ ∈ Y, f τ = 0) → ∀ τ ∈ W, f τ = 0) → MvPolynomialIsHomogeneousCondition_9 θ K W
def BinaryPolynomialImpl : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, ModelInProof X θ 𝒯 →
  (∀ (W : Set A) (K : Set ℂ), Subvariety X (isHomogeneousIdentity θ) W → K.Countable → ∃ p ∈ W, W ⊆ detLog X θ K p) ∧
  (MvPolynomialIsHomogeneousCondition_9 θ AlgebraicNumbersImpl X → ∀ K : Subfield ℂ, IsAlgClosed K → ∀ p ∈ X, Subvariety X (isHomogeneousIdentity θ) (detLog X θ K p) ∧
    ∀ c₀, θ p c₀ ≠ 0 → existsDifferentiableOnMetric θ c₀ (detLog X θ K p) = idealMvPolynomial_5 K (totalDegreeEqAeval θ c₀ p) ∧
      ∀ r, r ≤ dim X (isHomogeneousIdentity θ) (detLog X θ K p) ↔ ∃ j : Fin r → κ, AlgebraicIndependent K (totalDegreeEqAeval θ c₀ p ∘ j))
def subIff : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ,
  ModelInProof X θ 𝒯 → Spec X θ subMembershipSubalgebra sp EncArrTopEncData ζ → ClosedConditionIsLeastCondition X (isHomogeneousIdentity θ) subMembershipSubalgebra ∧
  (∀ K : Subfield ℂ, IsAlgClosed K → ∀ p ∈ X, detLog X θ K p ⊆ sp p ∧ ∀ W, p ∈ W → W ⊆ detLog X θ K p →
    defect X (isHomogeneousIdentity θ) subMembershipSubalgebra W = dim X (isHomogeneousIdentity θ) (sp p) - dim X (isHomogeneousIdentity θ) W) ∧
  ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → SubInfinitePlaceBasicTagCases X (isHomogeneousIdentity θ) (ClosedConditionDimCondition_2 X θ σ) ∧ ∀ p p', ClosedConditionDimCondition_2 X θ σ p p' →
    dim X (isHomogeneousIdentity θ) (sp p') = dim X (isHomogeneousIdentity θ) (sp p) ∧ ∀ K : Set ℂ, (∀ y ∈ K, σ y = y) →
      detLog X θ K p' = detLog X θ K p ∧ ∀ V, ClosedImpl X (mvPolynomialIsHomogeneous_3 θ K) V →
        (p ∈ V ↔ p' ∈ V) ∧ (ClosedConditionDimCondition X θ sp V p' → ClosedConditionDimCondition X θ sp V p)
def ModelSpecCondition : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ,
  ModelInProof X θ 𝒯 → Spec X θ subMembershipSubalgebra sp EncArrTopEncData ζ → ClosedDimCondition_3 X θ sp EncArrTopEncData ⊥ →
    ∀ s : Finset ℂ, ClosedDimCondition_3 X θ sp EncArrTopEncData (Subfield.closure (s : Set ℂ))
def ModelSpecCondition_2 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ,
  ModelInProof X θ 𝒯 → Spec X θ subMembershipSubalgebra sp EncArrTopEncData ζ → ClosedDimCondition X θ sp EncArrTopEncData → ∀ E : Subfield ℂ, Countable E → ζ ∈ E →
  ClosedDimCondition_3 X θ sp EncArrTopEncData E → ∀ V, ClosedImpl X (mvPolynomialIsHomogeneous_3 θ E) V →
    {S | ∃ p ∈ V, (∀ c₀ c, IsAlgebraic E (totalDegreeEqAeval θ c₀ p c)) ∧ ¬ ClosedConditionDimCondition X θ sp V p ∧ S = sp p}.Finite
def AlgebraicNumbersSubgroupCondition : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ,
  ModelInProof X θ 𝒯 → Spec X θ subMembershipSubalgebra sp EncArrTopEncData ζ → ∀ K : Subfield ℂ, Countable K → IsAlgClosed K →
  ∀ V, ClosedImpl X (mvPolynomialIsHomogeneous_3 θ K) V → ∀ p ∈ X, Optimal X (isHomogeneousIdentity θ) subMembershipSubalgebra V (detLog X θ K p) →
  ∀ (c₀ : κ) (j : Fin (dim X (isHomogeneousIdentity θ) (detLog X θ K p)) → κ), θ p c₀ ≠ 0 → AlgebraicIndependent K (totalDegreeEqAeval θ c₀ p ∘ j) →
    ¬ ClosedConditionDimCondition X θ sp {τ ∈ V | ∀ i, θ τ (j i) = totalDegreeEqAeval θ c₀ p (j i) * θ τ c₀} p
def ModelSpecCondition_4 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ,
  ModelInProof X θ 𝒯 → Spec X θ subMembershipSubalgebra sp EncArrTopEncData ζ → ClosedDimCondition_3 X θ sp EncArrTopEncData ⊥ → ClosedDimCondition X θ sp EncArrTopEncData → ClosedConditionCondition_2 X (isHomogeneousIdentity θ) subMembershipSubalgebra
end F

end SiegelModularVarieties
