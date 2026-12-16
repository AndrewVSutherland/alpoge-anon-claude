import P.AbcRelativeForms.GrowthFunctionSizes.MaxFieldWideLeafData
import P.EffectiveVojtaInequality.FunctionFieldDerivations.EffectiveFormLiftCondition
import P.AbcPolynomialMethod.TowerConstants.CardCondition2

noncomputable section
namespace Arithmetic.RelativeForm
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.WittVectorMethod.RationalPointInProof modularFormCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open AbcStatement (ht)
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Arithmetic.V.DegreeOneTransfer (specialize SubmoduleDenCondition MvPolynomialDenCondition MvPolynomialIsHomogeneousCondition_5)
open Arithmetic.V.EffectiveForm (Bounded NumberFieldQuotOfSizeCondition ChainLiftValidData)
open Fintype (card)

variable (a : ℕ) (G : ℕ → ℕ)

def NumberFieldCardCondition_13 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s y k : ℕ) (J : ℝ),
  card ι + card κ + n + s ≤ y → y ≤ k → 0 < n → (k + 2) ^ G y * logFinrank (G y) F ≤ J →
    ArithmeticAllDegreesFormCondition_6 F ι κ n s k ((k + 2) ^ G y) J

def CardNumberFieldCondition_2 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ (k + 2) ^ G (card ι + card κ + n + s) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), logFinrank (G (card ι + card κ + n + s)) F ≤ ρ * J →
    (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, varLocalHeight ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (normFinrank (z (u j)) / J)) → M ≠ 0 → normFinrank M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittVectorSubfieldCarrier p), IsUnit (σ M) ∧ k < p ∧
      SubmoduleSubfieldSubfieldCondition p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

def DenMvPolynomialCondition : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k b a' κ E g Q : ℕ) (r : ℝ),
  card σ ≤ a → 0 < n → n + k + b + a' + κ + E + card γ + card α + card β + card σ ≤ g → Bounded g den →
  (∀ l, Bounded g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldDenMvPolynomialMonData den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ b * normFinrank (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittVectorSubfieldCarrier p), k < p → IsUnit (s M) →
      aevalIdentityInl p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      SubmoduleDenCondition p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' b a' κ E k) →
    MvPolynomialIsHomogeneousCondition_5 κ (r * J) fun i => z (.inl (e i))

def DenMvPolynomialCondition_2 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k κ g Q : ℕ) (r : ℝ),
  card σ ≤ a → 0 < n → 0 < k → n + k + κ + card γ + card α + card β + card σ ≤ g → Bounded g den →
  (∀ l, Bounded g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldDenMvPolynomialMonData den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ normFinrank (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittVectorSubfieldCarrier p), k < p → IsUnit (s M) →
      MvPolynomialDenCondition p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    MvPolynomialIsHomogeneousCondition_5 κ (r * J) fun i => z (.inl (e i))

def IdealMvPolynomialCondition_23 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e g Q : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → n + card σ ≤ a →
    𝒜.CharZeroMvPolynomialCondition_2 I → (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, AevalCondition_2 I c → SubfieldMvPolynomialCondition 𝒜 p n k e c) →
    k + e + card γ + card ν + card ζ + card φ ≤ g → EffectiveForm.ModelProximityRelations.BoundedDegreeCondition_2 g 𝒜 → 1 ≤ g * δ → C ≤ g → 1 ≤ (Q + 1) * r →
      ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧ ExplicitInequalitiesImpl.NumberFieldInfinitePlaceCondition_3 𝒜 I e (G g) δ C r ρ

def ModelIsAdmissibleCondition_2 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : ModelInProof γ s Φ Unit) I (𝒞 : WittVectorData Φ η ψ ζ) (n g Q : ℕ), IsAdmissibleImpl g 𝓜 I → 𝒞.CardNatAbsCondition g → 0 < s → 0 < n → n + s ≤ a →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, AevalCondition_2 I c → InjectiveAlgeCondition 𝓜 𝒞 p n c g) →
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (v : Φ → F) (u : η → Fˣ) (f₀ : InfinitePlace F → ψ) (f₁ : FinitePlace F → ψ),
    (Q + 2) ^ G g * logFinrank (G g) F ≤ J → (∀ j, (Q + 2) ^ G g * ht (c j) ≤ J) → AevalCondition_2 I c →
    WittTaylorExpansion.IsPointInProof 𝓜 c t ϑ v → (∀ f, ht (v f) ≤ g * J) → (∀ j, ht (u j : F) ≤ g * J) →
    (∀ (w : InfinitePlace F) i, w (𝒞.evalIdentity_2 v u (f₀ w) i) ≤ 1) →
    (∀ (w : FinitePlace F) i, w (𝒞.evalIdentity_2 v u (f₁ w) i) ≤ 1) →
    finrank ℚ F * J ≤ g * infinitePlaceMult_2 (𝒞.mvPolynomialInProof_4 v u) f₀ f₁ → MvPolynomialAevalCondition_2 (G g) (J / (Q + 1)) t

def ArithmeticRelativeFormCondition_16 : Prop := ∀ n b : ℕ, 0 < n → n ≤ b →
  KeepKeepData.NumberFieldCardCondition_4 (fun F _ _ ι κ _ _ => ArithmeticAllDegreesFormCondition_6 F ι κ) (KeepKeepData.maxConstantFamily n) n b (KeepKeepData.towerConstantsMax_2 n b)

def ExplicitInequalitiesCondition_3 : Prop := ArithmeticRelativeFormCondition_16 → IntermediateFieldSubmoduleMatrixData NumberFieldCardCondition_13
def ExplicitInequalitiesEffectiveForm_5 : Prop := IntermediateFieldSubmoduleMatrixData ExplicitInequalitiesImpl.CardNumberFieldCondition_3 ∧ IntermediateFieldSubmoduleMatrixData ExplicitInequalitiesImpl.PrimeDenCondition ∧ IntermediateFieldSubmoduleMatrixData ExplicitInequalitiesImpl.CardNumberFieldCondition
def ExplicitInequalitiesEffectiveForm_2 : Prop := NumberFieldLogFinrankCondition → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → NumberFieldCardCondition_13 G → CardNumberFieldCondition_2 G'
def ExplicitInequalitiesEffectiveForm_3 : Prop := NumberFieldLogFinrankCondition → NumberFieldCondition_5 → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → (∀ b Q, G (b + Q) ≤ (Q + 2) ^ G b) →
  CardNumberFieldCondition_2 G → ExplicitInequalitiesImpl.PrimeDenCondition G → ExplicitInequalitiesImpl.CardNumberFieldCondition_3 G → EffectiveForm.ModelProximityRelations.MvPolynomialBoundedDegreeCondition_2 G → DenMvPolynomialCondition a G'
def EffectiveFormExplicitInequalities : Prop := NumberFieldLogFinrankCondition → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → EffectiveForm.ModelProximityRelations.PrimeCharPCondition_23 G →
  EffectiveForm.ModelProximityRelations.MvPolynomialBoundedDegreeCondition_2 G → DenMvPolynomialCondition a G → DenMvPolynomialCondition_2 a G'
def ExplicitInequalitiesEffectiveForm : Prop := NumberFieldLogFinrankCondition → NumberFieldAbcStatementCondition → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → DenMvPolynomialCondition_2 a G →
  ExplicitInequalitiesImpl.CardNumberFieldCondition G → EffectiveForm.ModelProximityRelations.NatDegreeCardCondition G → DenCofCondition_2 G → EffectiveForm.ModelProximityRelations.MvPolynomialBoundedDegreeCondition_2 G → NumberFieldQuotOfSizeCondition G →
  IdealMvPolynomialCondition_23 a G' (· = 1)
def ExplicitInequalitiesEffectiveForm_4 : Prop := NumberFieldLogFinrankCondition → ExplicitInequalitiesImpl.IdealMvPolynomialCondition_9 → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → EffectiveForm.ModelProximityRelations.MvPolynomialBoundedDegreeCondition_5 G →
  EffectiveForm.ModelProximityRelations.MvPolynomialNatDegreeCondition G → IdealMvPolynomialCondition_31 a G → IdealMvPolynomialCondition_23 a G (· = 1) → IdealMvPolynomialCondition_23 a G' fun _ => True
def WittVectorCondition_2 : Prop := NumberFieldLogFinrankCondition → FinitePlaceCoreTheory.NumberFieldInfinitePlaceCondition_4 → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → ModelIsAdmissibleCondition_3 a G →
  ModelPrimeCondition G → (IdealMvPolynomialCondition_23 a G fun _ => True) → ModelIsAdmissibleCondition_2 a G'

structure MaxFieldWideLeafData : Prop where
  maxInProof_9 : ExplicitInequalitiesCondition_3
  field : ExplicitInequalitiesEffectiveForm_5
  wide : ExplicitInequalitiesEffectiveForm_2
  filterInProof_2 : ExplicitInequalitiesEffectiveForm_3
  trueGt : EffectiveFormExplicitInequalities
  mvPolynomialDistinct : ExplicitInequalitiesEffectiveForm
  cover : ExplicitInequalitiesEffectiveForm_4
  formula : WittVectorCondition_2

variable {a} in
theorem bGtLtSuccSelf (s : MaxFieldWideLeafData) (maxInProof_9 : ArithmeticRelativeFormCondition_16) (logInProof : NumberFieldLogFinrankCondition) (cancel : NumberFieldCondition_5)
    (denominator : NumberFieldAbcStatementCondition) (lifts : ExplicitInequalitiesImpl.IdealMvPolynomialCondition_9) (sizes : FinitePlaceCoreTheory.NumberFieldInfinitePlaceCondition_4) (bGt : MonotoneConditionCondition)
    (rankLePow : ArithmeticCondition_16) (height : IntermediateFieldSubmoduleMatrixData NumberFieldQuotOfSizeCondition) (formallySmoothIsLocalRing : IntermediateFieldSubmoduleMatrixData EffectiveForm.ModelProximityRelations.MvPolynomialBoundedDegreeCondition_2)
    (numBoundInProof : IntermediateFieldSubmoduleMatrixData EffectiveForm.ModelProximityRelations.PrimeCharPCondition_23) (matrixCard : IntermediateFieldSubmoduleMatrixData EffectiveForm.ModelProximityRelations.NatDegreeCardCondition) (input : IntermediateFieldSubmoduleMatrixData DenCofCondition_2)
    (weights : IntermediateFieldSubmoduleMatrixData EffectiveForm.ModelProximityRelations.MvPolynomialBoundedDegreeCondition_5) (base : IntermediateFieldSubmoduleMatrixData EffectiveForm.ModelProximityRelations.MvPolynomialNatDegreeCondition) (cover : IntermediateFieldSubmoduleMatrixData ModelPrimeCondition)
    (descendsImpl : IdealMvPolynomialCondition_31 a (existsLogCard a 5)) (family : ModelIsAdmissibleCondition_3 a (existsLogCard a 6)) :
    ChainLiftValidData (existsLogCard a 7) (ModelIsAdmissibleCondition_2 a) := by
  have up : ∀ i, MatrixTranslateIsSymmPhaseCases a (existsLogCard a i) (existsLogCard a (i + 1)) := fun _ => bGtPowLePowRight bGt (Nat.lt_succ_self _)
  have leaf : ∀ {P}, IntermediateFieldSubmoduleMatrixData P → ∀ j, P (existsLogCard a (j + 1)) := fun h j => h a _ _ (bGtPowLePowRight bGt j.succ_pos)
  have matrixEqFinitePlace : ∀ b Q, existsLogCard a 2 (b + Q) ≤ (Q + 2) ^ existsLogCard a 2 b := fun b Q => by
    have := rankLePow a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have st := s.filterInProof_2 logInProof cancel a _ _ (up 2) matrixEqFinitePlace
    (s.wide logInProof a _ _ (up 1) (leaf (s.maxInProof_9 maxInProof_9) 0)) (leaf s.field.2.1 1) (leaf s.field.1 1) (leaf formallySmoothIsLocalRing 1)
  have aevalMemSubmodule := s.mvPolynomialDistinct logInProof denominator a _ _ (up 4) (s.trueGt logInProof a _ _ (up 3) (leaf numBoundInProof 2) (leaf formallySmoothIsLocalRing 2) st)
    (leaf s.field.2.2 3) (leaf matrixCard 3) (leaf input 3) (leaf formallySmoothIsLocalRing 3) (leaf height 3)
  exact fun _ h => s.formula logInProof sizes a _ _ (stepEqTop_2 bGt h) family (leaf cover 5)
    (s.cover logInProof lifts a _ _ (up 5) (leaf weights 4) (leaf base 4) descendsImpl aevalMemSubmodule)

end Arithmetic.RelativeForm
