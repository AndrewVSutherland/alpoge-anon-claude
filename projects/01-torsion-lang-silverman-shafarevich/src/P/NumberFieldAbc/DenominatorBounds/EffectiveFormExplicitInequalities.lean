import P.AbcRelativeForms.EtaleCharts.Height

noncomputable section
namespace Arithmetic.FixedDegree
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.WittVectorMethod.RationalPointInProof modularFormCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17)
open Arithmetic.V.DegreeOneTransfer (specialize XIdentityGetCondition LeadInlCarrier InrInlCarrier)
open Arithmetic.V.EffectiveForm (Bounded NumberFieldQuotOfSizeCondition)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
open AbcStatement (ht)
open Fintype (card)

def submoduleInProof_57 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) {κ S : Type} [CommRing S] [Algebra K S]
    (r : Pt p κ S) : Submodule K S :=
  (submoduleDep_3 p (fun _ : κ => n) K 1 1 ⊓ submoduleDep p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap

def SubmoduleLenCondition {K S φ : Type} [Field K] [CommRing S] [Algebra K S] (𝒪 𝓡 : Submodule K S) (𝓕 : ℕ → φ → Submodule K S)
    (len : ℕ) : Prop := ∃ 𝒞 : ℕ → Submodule K S, 𝒞 0 = ⊥ ∧
  (∀ a < len, 𝒞 (a + 1) ≤ 𝒪 ∧ ∀ f, 𝒞 (a + 1) ≤ 𝓕 a f ⊔ (𝒞 a ⊔ 𝓡) * 𝒪) ∧ (1 : S) ∈ (𝒞 len ⊔ 𝓡) * 𝒪

structure MvPolynomialLenData (γ ι ζ φ μ κ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  z : μ → φ → ζ → MvPolynomial (γ ⊕ ι) ℤ
  β : μ → φ → MvPolynomial (γ ⊕ ι) ℤ
  ρ : κ → MvPolynomial (γ ⊕ ι) ℤ

namespace MvPolynomialLenData
variable {γ ι ζ φ μ κ : Type} (𝒜 : MvPolynomialLenData γ ι ζ φ μ κ)
def CardNatAbsCondition (g : ℕ) : Prop :=
  Bounded g 𝒜.D ∧ (∀ j f i, Bounded g (𝒜.z j f i)) ∧ (∀ j f, Bounded g (𝒜.β j f)) ∧ ∀ i, Bounded g (𝒜.ρ i)
def valuationIdentity_6 (j : μ) : UniformlyEncardCondition γ ι ζ φ :=
  ⟨𝒜.D, Polynomial.X, fun f i => Polynomial.C (𝒜.z j f i), fun f => Polynomial.C (𝒜.β j f), Polynomial.monic_X⟩
def SubfieldWittVectorCondition_2 (p : ℕ) [Fact p.Prime] (n k len : ℕ) (evalEqZero_3 : ℕ → μ) (c : γ → WittVectorSubfieldCarrier p) : Prop :=
  ∀ (S : Type) [Field S] [Algebra (PrimeFieldClosure p) S] (x : Pt p ι S) (E : WittVector p S),
    let val := derivationInProof_2 (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) x
    val 𝒜.D * E = 1 → SubmoduleLenCondition (submoduleInProof_17 p (PrimeFieldClosure p) n (fun o : Option ι => o.elim E x) k)
      (submoduleInProof_57 p (PrimeFieldClosure p) n k fun i => val (𝒜.ρ i))
      (fun a f => Submodule.span (PrimeFieldClosure p) {(E * val (𝒜.β (evalEqZero_3 a) f)).coeff 0 ^ p ^ (n - 1)} *
        submoduleInProof_17 p (PrimeFieldClosure p) n (fun i => E * val (𝒜.z (evalEqZero_3 a) f i)) k) len
end MvPolynomialLenData

section System
variable (p : ℕ) [Fact p.Prime] (n : ℕ) {α β κ : Type} (den : MvPolynomial α (WittVectorSubfieldCarrier p)) (num : β → MvPolynomial α (WittVectorSubfieldCarrier p))
  (ρ : κ → MvPolynomial α (WittVectorSubfieldCarrier p))
def DepLamCondition (u : ℕ → α) (τ : α ⊕ β → ℝ) (γ : ℕ → ℝ) (k len : ℕ) : Prop :=
  ∀ (S : Type) [Field S] [Algebra (PrimeFieldClosure p) S] (x : Pt p (α ⊕ β) S) (E : WittVector p S),
    mvPolynomialWittVector p (PrimeFieldClosure p) (x ∘ .inl) den * E = 1 → (∀ l, x (.inr l) = E * mvPolynomialWittVector p (PrimeFieldClosure p) (x ∘ .inl) (num l)) →
    let 𝒪 := submoduleInProof_17 p (PrimeFieldClosure p) n (fun o : Option α => o.elim E (x ∘ .inl)) k
    let 𝓡 := submoduleInProof_57 p (PrimeFieldClosure p) n k fun i => mvPolynomialWittVector p (PrimeFieldClosure p) (x ∘ .inl) (ρ i)
    ∃ 𝒞 : ℕ → Submodule (PrimeFieldClosure p) S, 𝒞 0 = ⊥ ∧ (∀ a < len, 𝒞 (a + 1) ≤ 𝒪 ∧ ∀ q ∈ 𝒞 (a + 1),
      ∃ P R : MatrixCoeffCarrier (PrimeFieldClosure p) n (α ⊕ β), P ∈ submoduleDep p _ _ τ (γ a) ∧ P ∈ submoduleDep p _ _ 1 k ∧ R ∈ submoduleDep p _ _ 1 k ∧
        q ∈ Submodule.span (PrimeFieldClosure p) {ev (PrimeFieldClosure p) _ x P} * 𝒪 ⊔ (𝒞 a ⊔ 𝓡) * 𝒪 ∧
        ev (PrimeFieldClosure p) _ x (P - aevalIdentityInl_2 p (PrimeFieldClosure p) n (u a) * R) ∈ (𝒞 a ⊔ 𝓡) * 𝒪) ∧ (1 : S) ∈ (𝒞 len ⊔ 𝓡) * 𝒪
end System

def mvPolynomialInProof_88 {α β κ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R)
    (ρ : κ → MvPolynomial α R) : Option (β ⊕ κ) → MvPolynomial ((α ⊕ β) ⊕ Bool) R
  | some (.inl l) => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | some (.inr i) => rename (.inl ∘ .inl) (ρ i)
  | none => X (.inr true) - (1 + X (.inr false) * rename (.inl ∘ .inl) den)

def PrimeCharPCondition_27 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K α β S : Type) [Field K] [CharP K p] [Field S] [Algebra K S] (n : ℕ)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (x : Pt p (α ⊕ β) S)
  (A : MatrixCoeffCarrier K n (α ⊕ β)), 0 < n → Function.Injective (ev K (fun _ : α => n) (x ∘ .inl)) →
  (mvPolynomialWittVector p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, mvPolynomialWittVector p K (x ∘ .inl) den * x (.inr l) = mvPolynomialWittVector p K (x ∘ .inl) (num l)) → ev K _ x A = 0 →
    EvalCondition p K n den num A

def LenPrimeCondition : Prop := ∀ (N n k H len t c : ℕ), 0 < n → c = ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10 →
  ∀ k' ≥ c ^ 3, ∀ (p : ℕ) [Fact p.Prime] (α β κ : Type) [Fintype α] [Fintype β] [Fintype κ]
    (den : MvPolynomial α (WittVectorSubfieldCarrier p)) (num : β → MvPolynomial α (WittVectorSubfieldCarrier p)) (ρ : κ → MvPolynomial α (WittVectorSubfieldCarrier p)) (u : ℕ → α)
    (τ : (α ⊕ β) ⊕ Bool → ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → (∀ l, (num l).totalDegree ≤ N) →
    (∀ i, (ρ i).totalDegree ≤ N) → (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → DepLamCondition p n den num ρ u (τ ∘ .inl) γ k len →
    ∀ x : (α ⊕ β) ⊕ Bool → WittVectorSubfieldCarrier p, (∀ i, eval x (mvPolynomialInProof_88 den num ρ i) = 0) →
      SubmoduleSubfieldSubfieldCondition p n (3 * len) k' x (mvPolynomialInProof_88 den num ρ)
        (fun j => if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)
        (fun j => if j % 3 = 1 then H * (H + 2) ^ (j / 3) else c + 1) τ
        (fun j => if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ (j / 3) + (t * (n * N + N + 1) : ℕ) else c) →
      (eval (fun l => x (.inl (.inl l))) den).coeff 0 = 0

variable (G : ℕ → ℕ)
def DenMvPolynomialCondition_4 : Prop := ∀ (γ α β κ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype κ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) (u : ℕ → α)
  (n len y g : ℕ), 0 < n → n + len + card α + card β + card κ ≤ y → y ≤ g → Bounded g den → (∀ l, Bounded g (num l)) →
  (∀ i, Bounded g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (γ' : ℕ → ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldDenMvPolynomialMonData den num g (G y) (1 / (g + 2) ^ G y) J c z τ M → (∀ i, derivationInProof_2 c (z ∘ .inl) (ρ i) = 0) →
    (∀ a < len, 0 ≤ γ' a ∧ (γ' a + 1 / g) * J ≤ normFinrank (z (.inl (u a)))) →
    ¬ ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittVectorSubfieldCarrier p), g < p → IsUnit (s M) →
      DepLamCondition p n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) (fun i => specialize (s ∘ c) (ρ i)) u τ γ'
        g len

def algebraMapIdentity_9 {γ ι φ μ : Type} (j : μ) : Option γ ⊕ LeadInlCarrier ι φ → Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) :=
  Sum.map id (Sum.map id fun w => (j, w))

def LenDenCondition : Prop := ∀ (γ ι ζ φ μ κ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
  [Nonempty μ] (𝒜 : MvPolynomialLenData γ ι ζ φ μ κ) (n k len g : ℕ) (evalEqZero_3 : ℕ → μ) (den cof : μ → _) (num : μ → _)
  (ρ' : κ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ), 0 < n →
  (∀ j, XIdentityGetCondition (𝒜.valuationIdentity_6 j) (n * k) 0 (den j) (cof j) (num j)) → n + k + card φ + card μ ≤ g → 𝒜.CardNatAbsCondition g →
  (∀ j, Bounded g (den j) ∧ Bounded g (cof j) ∧ ∀ l, Bounded g (num j l)) →
  (∀ (R : Type) [CommRing R] c' x (c : γ → R) (t : ι → R), (∀ a, c' (some a) = c' none * c a) →
    (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
    ∀ i, derivationInProof_2 c' x (ρ' i) = (c' none * x (.inl none)) ^ g * derivationInProof_2 c t (𝒜.ρ i)) →
  ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVectorSubfieldCarrier p) (c : γ → WittVectorSubfieldCarrier p), (∀ a, c' (some a) = c' none * c a) →
    𝒜.SubfieldWittVectorCondition_2 p n k len evalEqZero_3 c → ∀ (τ : _ ⊕ μ × InrInlCarrier ζ φ → ℝ) (s s' : μ → ℝ), (∀ j, 0 ≤ s j ∧ ∀ f,
      τ (.inl (.inr (j, .inl (f, 1)))) ≤ s j ∧ τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' j ∧
        ∀ i, τ (.inr (j, some (f, true, i))) ≤ s j) → ∀ k' ≥ G g,
    DepLamCondition p n (specialize c' (∏ j, rename (algebraMapIdentity_9 j) (den j)))
      (fun l => specialize c' (rename (algebraMapIdentity_9 l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1, rename (algebraMapIdentity_9 j) (den j)))
      (fun i => specialize c' (ρ' i)) (fun a => .inr (evalEqZero_3 a, .inr 0)) τ
      (fun a => τ (.inl (.inr (evalEqZero_3 a, .inr 1))) + s' (evalEqZero_3 a) + (n * k : ℕ) * s (evalEqZero_3 a)) k' len

def LenCardCondition : Prop := ∀ (γ ι ζ φ μ κ : Type) [Fintype γ] [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [Fintype κ]
  [Nonempty μ] (𝒜 : MvPolynomialLenData γ ι ζ φ μ κ) (n len y g : ℕ) (evalEqZero_3 : ℕ → μ), 0 < n →
  n + len + card ι + card κ + card μ * (card φ + 1) * (card ζ + 1) ≤ y → y ≤ g → card γ ≤ g → 𝒜.CardNatAbsCondition g →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, 𝒜.SubfieldWittVectorCondition_2 p n g len evalEqZero_3 c) →
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F) (a : μ → InfinitePlace F → φ)
    (b : μ → FinitePlace F → φ), (g + 2) ^ G y * (RelativeForm.heightImpl c + logFinrank (G y) F) ≤ J → (∀ l, ht (t l) ≤ g * J) →
    derivationInProof_2 c t 𝒜.D ≠ 0 → (∀ j f, derivationInProof_2 c t (𝒜.β j f) ≠ 0) → (∀ i, derivationInProof_2 c t (𝒜.ρ i) = 0) →
    (∀ j (w : InfinitePlace F) i, w (derivationInProof_2 c t (𝒜.z j (a j w) i) / derivationInProof_2 c t 𝒜.D) ≤ 1) →
    (∀ j (w : FinitePlace F) i, w (derivationInProof_2 c t (𝒜.z j (b j w) i) / derivationInProof_2 c t 𝒜.D) ≤ 1) →
    ¬ ∀ i < len, finrank ℚ F * J ≤
      infinitePlaceMult_2 (fun f => derivationInProof_2 c t (𝒜.β (evalEqZero_3 i) f) / derivationInProof_2 c t 𝒜.D) (a (evalEqZero_3 i)) (b (evalEqZero_3 i))

def RelativeFormEffectiveFormCondition_2 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_27
def RelativeFormEffectiveFormCondition : Prop := BallEtaleSizedIteratesData → UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_27 → LenPrimeCondition
def RelativeFormEffectiveFormCondition_3 : Prop := NumberFieldLogFinrankCondition → MonotoneConditionCondition → RelativeForm.NumberFieldCardCondition_13 (existsLogCard 0 1) →
  RelativeForm.CardNumberFieldCondition_2 fun y => (y + 2) ^ (6 * 10 ^ 18)
def EffectiveFormRelativeFormCondition : Prop := NumberFieldLogFinrankCondition → MonotoneConditionCondition → NumberFieldCondition_5 → EffectiveForm.ModelProximityRelations.MvPolynomialBoundedDegreeCondition_2 (existsLogCard 0 1) →
  (RelativeForm.CardNumberFieldCondition_2 fun y => (y + 2) ^ (6 * 10 ^ 18)) → LenPrimeCondition → DenMvPolynomialCondition_4 fun y => (y + 2) ^ (2 * 10 ^ 19)
def TaylorExpansionEffectiveForm : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → WittTaylorExpansion.PrimeCharPCondition_8 → LenDenCondition fun g => (g + 2) ^ 20
def EffectiveFormExplicitInequalities_2 : Prop := NumberFieldLogFinrankCondition → MonotoneConditionCondition → NumberFieldAbcStatementCondition → EffectiveForm.MvPolynomialBoundedDegreeCondition →
  ExplicitInequalitiesImpl.CardNumberFieldCondition (existsLogCard 0 1) → EffectiveForm.ModelProximityRelations.NatDegreeCardCondition (existsLogCard 0 1) → NumberFieldQuotOfSizeCondition (existsLogCard 0 1) →
  (LenDenCondition fun g => (g + 2) ^ 20) → (DenMvPolynomialCondition_4 fun y => (y + 2) ^ (2 * 10 ^ 19)) →
  LenCardCondition fun y => (y + 2) ^ 10 ^ 20

end Arithmetic.FixedDegree
