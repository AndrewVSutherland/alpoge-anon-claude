import P.EffectiveVojtaInequality.WittTaylorExpansion.LiftCondition
import P.EffectiveVojtaInequality.FunctionFieldDerivations.SubmoduleMatrixCoreCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module Arithmetic.V Arithmetic.WittVectorMethod.RationalPointInProof modularFormCard
open AbcStatement (ht)
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Arithmetic.V.DegreeOneTransfer (specialize SubmoduleDenCondition MvPolynomialDenCondition MvPolynomialIsHomogeneousCondition_5)
open Arithmetic.V.FinitePlaceCoreTheory (FrameTopSideSideData PrimeWittVectorCondition_4)
open Arithmetic.V.EffectiveForm (Bounded CardBoundedDegreeCondition NumberFieldQuotOfSizeCondition)
open Fintype (card)

def NumberFieldInfinitePlaceCondition_3 {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (e B : ℕ) (δ C r ρ : ℝ) :
    Prop := ∀ (F : Type) [Field F] [NumberField F]
    (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    logFinrank B F ≤ ρ * J → AevalCondition_2 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
    ht ϑ ≤ C * J → derivationInProof_2 c t 𝒜.D ≠ 0 → evalDerivation c t ϑ 𝒜.W = 0 → (∀ f, evalDerivation c t ϑ (𝒜.β f) ≠ 0) →
    (∀ (w : FinitePlace F) i, w (evalDerivation c t ϑ (𝒜.z (b w) i) / derivationInProof_2 c t 𝒜.D) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (evalDerivation c t ϑ (𝒜.z (a v) i) / derivationInProof_2 c t 𝒜.D) ≤ 1) →
    δ * finrank ℚ F * J ≤ infinitePlaceMult_2 (fun f => evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) a b →
    MvPolynomialAevalCondition_2 e (r * J) fun l => t (.inl l)

variable (G : ℕ → ℕ)

def IdealMvPolynomialCondition_22 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e g : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.CharZeroMvPolynomialCondition_2 I →
    𝒜.AlgebraMapRedCondition I n k e → n + k + e + card γ + card σ + card ν + card ζ + card φ ≤ g → EffectiveForm.ModelProximityRelations.BoundedDegreeCondition_2 g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ NumberFieldInfinitePlaceCondition_3 𝒜 I e (G g) δ C r ρ

def CardNumberFieldCondition_12 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ G (card ι + card κ + n + s + k) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), logFinrank (G (card ι + card κ + n + s + k)) F ≤ ρ * J →
    (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, varLocalHeight ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (normFinrank (z (u j)) / J)) → M ≠ 0 → normFinrank M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittVectorSubfieldCarrier p), IsUnit (σ M) ∧ k < p ∧
      SubmoduleSubfieldSubfieldCondition p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

def DenMvPolynomialCondition_5 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E g : ℕ) (r : ℝ), 0 < n →
  n + k + a + a' + κ + E + card γ + card α + card β + card σ ≤ g → Bounded g den → (∀ l, Bounded g (num l)) →
  1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldDenMvPolynomialMonData den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * normFinrank (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittVectorSubfieldCarrier p), k < p → IsUnit (s M) →
      aevalIdentityInl p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      SubmoduleDenCondition p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    MvPolynomialIsHomogeneousCondition_5 κ (r * J) fun i => z (.inl (e i))

def DenMvPolynomialCondition_6 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + κ + card γ + card α + card β + card σ ≤ g → Bounded g den → (∀ l, Bounded g (num l)) →
  1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldDenMvPolynomialMonData den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ normFinrank (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittVectorSubfieldCarrier p), k < p → IsUnit (s M) →
      MvPolynomialDenCondition p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    MvPolynomialIsHomogeneousCondition_5 κ (r * J) fun i => z (.inl (e i))

def CardNumberFieldCondition_3 : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ, C ≤ G (card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L → (∀ i, varLocalHeight (y i) ≤ Y) →
    L + Y + C * cfInProof_2 F ≤ Real.log w → (∀ c : μ → 𝓞 F, (∀ i, varLocalHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      varLocalHeight (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L + C * cfInProof_2 F ∧
      varLocalHeight (t b) ≤ 2 * Real.log w ∧ varLocalHeight (v b i) ≤ 2 * Real.log w

def PrimeDenCondition : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∃ c₀ ≤ G (N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ, ∀ k' ≥ G (N + n + k + a + a' + κ + E + Γ),
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (WittVectorSubfieldCarrier p)) (num : β → MvPolynomial α (WittVectorSubfieldCarrier p)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ)
    (τ : ArithmeticCarrier_2 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) → SubmoduleDenCondition p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + Γ) * s ≤ γ 2 → ∀ x : ArithmeticCarrier_2 α β μ → WittVectorSubfieldCarrier p,
      SubmoduleSubfieldSubfieldCondition p n 3 k' x (mvPolynomialInProof_28 den num e E mon) (inrInl_5 u) (arithmeticAllDegreesForm_11 a Γ) τ γ →
      (eval (fun l => x (.inl (.inl l))) den * (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def CardNumberFieldCondition : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A g₀ : ℕ) (C : ℝ), card ζ + card φ + A ≤ g₀ → C ≤ g₀ →
  ∃ N ≤ G g₀,
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), cfInProof_2 F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ varLocalHeight (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ varLocalHeight (w f s i) ≤ ν) ∧
      (∀ f, varLocalHeight (y f) ≤ ν' ∧ varLocalHeight (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ varLocalHeight U ≤ N * J ∧ M ≠ 0 ∧
      varLocalHeight M ≤ N * cfInProof_2 F ∧ varLocalHeight μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + infinitePlaceMult_2 β a b / finrank ℚ F ≤ normFinrank U + N * cfInProof_2 F

def ModelIdealCondition_13 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (n k g : ℕ) (C : ℝ), AevalConditionIsUnitCondition 𝓜 I → AevalConditionIsUnitCondition_2 𝓜 I → CardBoundedDegreeCondition g 𝓜 → 0 < n → n + k ≤ g → C ≤ g →
    ∃ e ≤ G g, ∀ (𝒞 : Set (FrameTopSideSideData Φ B s)) (l D p₀ g' : ℕ) (C' r : ℝ), g + l + D + p₀ ≤ g' → C' ≤ g' → 1 ≤ g' * r →
    (∀ κ ∈ 𝒞, EffectiveForm.ModelProximityRelations.NatAbsCondition g' κ) → PrimeWittVectorCondition_4 𝓜 I 𝒞 l D n k p₀ → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
    ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
      (a : InfinitePlace F → FrameTopSideSideData Φ B s) (b : FinitePlace F → FrameTopSideSideData Φ B s),
      logFinrank (G g') F ≤ ρ * J → AevalCondition_2 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
      (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → derivationInProof_2 c t 𝓜.dl ≠ 0 → evalDerivation c t ϑ 𝓜.W = 0 →
      (∀ f, derivationInProof_2 c t 𝓜.dl * v f = evalDerivation c t ϑ (𝓜.el f)) →
      (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).towerImpl 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).towerImpl 𝓜 v u i) ≤ 1) →
      finrank ℚ F * J ≤ infinitePlaceMult_2 (fun κ : FrameTopSideSideData Φ B s => κ.mvPolynomialInProof_4 𝓜 l D v u) a b → MvPolynomialAevalCondition_2 e (r * J) t

def ModelIdealCondition_2 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (g : ℕ) (δ C : ℝ), 0 < s → AevalConditionIsUnitCondition 𝓜 I → AevalConditionIsUnitCondition_2 𝓜 I → CardBoundedDegreeCondition g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
    ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), logFinrank (G g') F ≤ ρ * J →
      AevalCondition_2 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
      derivationInProof_2 c t 𝓜.dl ≠ 0 → evalDerivation c t ϑ 𝓜.W = 0 → (∀ f, derivationInProof_2 c t 𝓜.dl * v f = evalDerivation c t ϑ (𝓜.el f)) →
      ∀ a b, δ * finrank ℚ F * J ≤ infinitePlaceMult (fun β => (v (𝓜.primrecGtUnpair_2 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
        MvPolynomialAevalCondition_2 e (r * J) t

def IdealMvPolynomialCondition_9 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (e B : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.CharZeroMvPolynomialCondition_2 I → UniformlyEncardCondition.MvPolynomialAevalCondition_6 E τ → UniformlyEncardCondition.ElimInrCondition 𝒜 M τ ℬ →
    NumberFieldInfinitePlaceCondition_3 ℬ I e B δ C r ρ → NumberFieldInfinitePlaceCondition_3 𝒜 I e B δ C r ρ

def EffectiveFormLiftCondition_8 : Prop := NumberFieldLogFinrankCondition → ∀ G G', EffectiveForm.Lift G G' → HouseConditionCondition G → CardNumberFieldCondition_12 G'
def EffectiveFormLiftCondition_5 : Prop := NumberFieldTraceCondition_2 → NumberFieldInfinitePlaceCondition → ∀ G G', EffectiveForm.Lift G G' → CardNumberFieldCondition_3 G'
def EffectiveFormLiftCondition_6 : Prop := BallEtaleSizedIteratesData → ∀ G G', EffectiveForm.Lift G G' → PrimeDenCondition G'
def EffectiveFormLiftCondition_7 : Prop := NumberFieldLogFinrankCondition → NumberFieldCondition_5 → ∀ G G', EffectiveForm.Lift G G' → CardNumberFieldCondition_12 G → PrimeDenCondition G →
  CardNumberFieldCondition_3 G → EffectiveForm.ModelProximityRelations.MvPolynomialBoundedDegreeCondition_2 G → DenMvPolynomialCondition_5 G'
def EffectiveFormLiftCondition_3 : Prop := NumberFieldLogFinrankCondition → ∀ G G', EffectiveForm.Lift G G' → EffectiveForm.ModelProximityRelations.PrimeCharPCondition_23 G →
  EffectiveForm.ModelProximityRelations.MvPolynomialBoundedDegreeCondition_2 G → DenMvPolynomialCondition_5 G → DenMvPolynomialCondition_6 G'
def EffectiveFormLiftCondition_2 : Prop := NumberFieldInfinitePlaceCondition_5 → NumberFieldCardCondition_10 → NumberFieldUnivCondition → ∀ G G', EffectiveForm.Lift G G' → CardNumberFieldCondition G'
def EffectiveFormLiftCondition : Prop := NumberFieldLogFinrankCondition → NumberFieldAbcStatementCondition → ∀ G G', EffectiveForm.Lift G G' → DenMvPolynomialCondition_6 G → CardNumberFieldCondition G →
  EffectiveForm.ModelProximityRelations.NatDegreeCardCondition G → EffectiveForm.ModelProximityRelations.DenCofCondition_3 G → NumberFieldQuotOfSizeCondition G → IdealMvPolynomialCondition_22 G' (· = 1)
def LiftCondition_8 : Prop := NumberFieldLogFinrankCondition → IdealMvPolynomialCondition_9 → ∀ G G', EffectiveForm.Lift G G' → EffectiveForm.ModelProximityRelations.MvPolynomialBoundedDegreeCondition_5 G →
  EffectiveForm.ModelProximityRelations.MvPolynomialNatDegreeCondition G → EffectiveForm.ModelProximityRelations.IdealMvPolynomialCondition_40 G → IdealMvPolynomialCondition_22 G (· = 1) →
  IdealMvPolynomialCondition_22 G' fun _ => True
def LiftCondition_31 : Prop := NumberFieldLogFinrankCondition → ∀ G G', EffectiveForm.Lift G G' → EffectiveForm.ModelProximityRelations.ModelIdealCondition_12 G →
  EffectiveForm.ModelProximityRelations.ModelCardCondition_2 G → EffectiveForm.ModelProximityRelations.CardNcardCondition G → (IdealMvPolynomialCondition_22 G fun _ => True) → ModelIdealCondition_13 G'
def EffectiveFormLiftCondition_9 : Prop := NumberFieldLogFinrankCondition → ModelNumberFieldCondition → ∀ G G', EffectiveForm.Lift G G' → EffectiveForm.ModelProximityRelations.ModelIdealCondition_14 G →
  ModelIdealCondition_13 G → ModelIdealCondition_2 G'

end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
