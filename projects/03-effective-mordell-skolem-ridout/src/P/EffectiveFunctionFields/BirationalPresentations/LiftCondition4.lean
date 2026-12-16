module
public import P.EffectiveFunctionFields.BirationalPresentations.HeightTransfer
public import P.FixedDegreeWittMethod.CharacteristicPElimination.AvoidsCenters

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction.EffectiveFormImpl
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.EffectiveForm
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier pull BallEtaleSizedIteratesData)

section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type}

def wittVector_20 (f : MvPolynomial ι ℤ) : WittVector p (MatrixCoeffCarrier K 2 ι) := aeval (aevalIdentity p (fun _ : ι => 2) K) f

def mvPolynomialSubfield (f : MvPolynomial ι ℤ) : MatrixCoeffCarrier K 2 ι := (wittVector_20 p K f).coeff 0 ^ p

def submoduleInProof_247 (ρ : κ → MvPolynomial ι ℤ) (b : ℕ) : Submodule K (MatrixCoeffCarrier K 2 ι) :=
  Submodule.span K {a | ∃ i, ∃ j < 2, a = (wittVector_20 p K (ρ i)).coeff j} * submoduleDep p _ K 1 b

def submoduleSubfield_9 (ρ : κ → MvPolynomial ι ℤ) (b : ℕ) : Submodule K (MatrixCoeffCarrier K 2 ι) :=
  submoduleInProof_15 p K 2 b (fun i => wittVector_20 p K (ρ i)) * submoduleDep p _ K 1 b

structure KaehlerDifferentialCoeffIdentity (ρ : κ → MvPolynomial ι ℤ) (Δ : MvPolynomial ι ℤ) (t : ℕ)
    (𝒯 : MatrixCoeffCarrier K 2 ι →ₗ[K] MatrixCoeffCarrier K 2 ι) : Prop where
  degree : ∀ (τ : ι → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ A ∈ submoduleDep p _ K τ γ,
    𝒯 A ∈ submoduleDep p _ K τ (γ + t * t₀)
  hMulIdentity_7 : ∀ h A, 𝒯 (mvPolynomialSubfield p K h * A) = mvPolynomialSubfield p K h * 𝒯 A
  value : ∀ x : Pt p ι K, AevalConditionAevalCondition (Set.range ρ) Δ x → ∀ A,
    ev K _ x (𝒯 A) = (aeval x Δ).coeff 0 ^ (2 * p) * ev K _ x A
  null : ∀ b, ∀ A ∈ submoduleInProof_247 p K ρ b, 𝒯 A ∈ submoduleSubfield_9 p K ρ (b + t)
end Defs

def MvPolynomialSupportCondition_3 {ι κ : Type} [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (Δ : MvPolynomial ι ℤ) (c : ℕ) : Prop :=
  ∀ N : ℕ, ∃ η : ι → MvPolynomial (ι ⊕ Option κ) ℤ,
    (∀ l, ∀ m ∈ (η l).support, 1 ≤ ∑ i, m (.inr (some i)) ∧ m (.inr none) ≤ 2 * ∑ i, m (.inr (some i)) ∧
      ∑ l', m (.inl l') ≤ c * ∑ i, m (.inr (some i))) ∧
    ∀ i, aeval (fun l => X (.inl l) + η l) (ρ i) - (rename .inl (ρ i) - X (.inr (some i))) ∈
      Ideal.span (Set.range fun i : κ => (X (.inr (some i)) : MvPolynomial (ι ⊕ Option κ) ℤ)) ^ N ⊔
        Ideal.span {X (.inr none) * rename .inl Δ - 1}

def PrimeCharPCondition_42 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] [CharP K p] (f : MvPolynomial ι ℤ),
  (∀ (c : ℕ) (τ : ι → ℝ) (t : ℝ), f.totalDegree ≤ c → 0 ≤ t → (∀ l, τ l ≤ t) →
    (wittVector_20 p K f).coeff 0 ∈ submoduleDep p _ K τ (c * t / p) ∧ (wittVector_20 p K f).coeff 1 ∈ submoduleDep p _ K τ (c * t)) ∧
  mvPolynomialSubfield p K f = grpOver p _ K (map (Int.castRingHom K) f) ∧
  ∀ (S : Type) [CommRing S] [Algebra K S] (x : Pt p ι S), ∀ j < 2,
    ev K _ x ((wittVector_20 p K f).coeff j) = (aeval x f).coeff j

def IsAlgClosedPolynomialCondition : Prop := ∀ (K β : Type) [Field K] [IsAlgClosed K] [Fintype β] (ν : β → Polynomial K)
  (h : MvPolynomial β K), (∀ b, ν b ≠ 0) →
  (∀ x : β → K, (∀ b, (ν b).eval (x b) = 0 ∧ (Polynomial.derivative (ν b)).eval (x b) ≠ 0) → eval x h = 0) →
    (∏ b, Polynomial.aeval (X b) (Polynomial.derivative (ν b))) ^ 2 * h ∈
      Ideal.span (Set.range fun b => (Polynomial.aeval (X b) (ν b) : MvPolynomial β K))

def PolynomialMvPolynomialCondition_17 : Prop := ∀ (K β : Type) [Field K] [Fintype β] (ν : β → Polynomial K) (r : MvPolynomial β K),
  r ∈ Ideal.span (Set.range fun b => (Polynomial.aeval (X b) (ν b) : MvPolynomial β K)) →
    (∀ b, r.degreeOf b < (ν b).natDegree) → r = 0

def MvPolynomialTotalDegreeCondition_62 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ)
  (Δ : MvPolynomial ι ℤ) (c : ℕ), MvPolynomialSupportCondition_3 ρ Δ c → (∀ i, (ρ i).totalDegree ≤ c) → Δ.totalDegree ≤ c →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], p ≠ 2 → (wittVector_20 p K Δ).coeff 0 ≠ 0 →
    ∃ 𝒯, KaehlerDifferentialCoeffIdentity p K ρ Δ (9 * c + 2) 𝒯

variable (G : ℕ → ℕ)

def SizedRelCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : NormedAddCommGroupInnerProduct ι) (g : ℕ), 𝒟.SizedImpl g →
  MvPolynomialSupportCondition_3 𝒟.rel 𝒟.arithmeticEqMvPolynomial (G g) ∧ (∀ l, Bounded (G g) (𝒟.rel l)) ∧ Bounded (G g) 𝒟.arithmeticEqMvPolynomial ∧ Bounded (G g) 𝒟.lead

def SizedPrimeCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : NormedAddCommGroupInnerProduct ι) (g : ℕ), 𝒟.SizedImpl g →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], ∀ A ∈ submoduleDep p (fun _ : ι => 2) K 1 g,
    ∃ A' ∈ submoduleDep p (fun _ : ι => 2) K 1 (G g), (∀ l ∉ 𝒟.T, A'.degreeOf ⟨(l, 1), Nat.one_lt_two⟩ = 0) ∧
      mvPolynomialSubfield p K 𝒟.arithmeticEqMvPolynomial ^ g * A - A' ∈ submoduleInProof_247 p K 𝒟.rel (G g)

def PrimeCharPCondition_18 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : NormedAddCommGroupInnerProduct ι) (g : ℕ), 𝒟.SizedImpl g →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], ∀ A ∈ submoduleDep p (fun _ : ι => 2) K 1 g,
    ∃ r : MatrixCoeffCarrier K 2 ι, (∀ l : {l // l ∉ 𝒟.T}, r.degreeOf ⟨(l.1, 0), Nat.two_pos⟩ < (𝒟.ν l).natDegree) ∧
      mvPolynomialSubfield p K 𝒟.lead ^ g * A - r ∈
        Submodule.span K (Set.range fun l => (wittVector_20 p K (𝒟.rel l)).coeff 0) * submoduleDep p _ K 1 (G g)

def MvPolynomialHouseExpHouseData : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : NormedAddCommGroupInnerProduct ι) (g : ℕ), 𝒟.SizedImpl g →
  ∃ e ≤ G g, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p],
    ∀ A ∈ submoduleDep p (fun _ : ι => 2) K 1 g, (∀ x : Pt p ι K, AevalConditionAevalCondition (Set.range 𝒟.rel) 𝒟.E x → ev K _ x A = 0) →
      mvPolynomialSubfield p K 𝒟.E ^ e * A ∈ submoduleInProof_247 p K 𝒟.rel (G g)

def ValuationNatAbsCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : NormedAddCommGroupInnerProduct ι) (g : ℕ), 𝒟.SizedImpl g →
  ∃ t ≤ G g, ∀ a : ℕ, ∃ e k : ℕ, e + k ≤ G (g + a) ∧
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p], p ≠ 2 →
    ∀ (u : ι) (τ : ι → ℝ) (t₀ γ : ℝ) (P R : MatrixCoeffCarrier K 2 ι) (x₀ : Pt p ι K), (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
      P ∈ submoduleDep p _ K τ γ → P ∈ submoduleDep p _ K 1 g → R ∈ submoduleDep p _ K 1 g →
      (∀ x : Pt p ι K, AevalConditionAevalCondition (Set.range 𝒟.rel) 𝒟.E x → ev K _ x P = (x u).coeff 0 ^ p * ev K _ x R) →
      AevalConditionAevalCondition (Set.range 𝒟.rel) 𝒟.E x₀ → ev K _ x₀ P ≠ 0 →
      ∃ Y B : MatrixCoeffCarrier K 2 ι, Y ∈ submoduleDep p _ K τ (a * γ + t * t₀) ∧ Y ∈ submoduleDep p _ K 1 k ∧ B ∈ submoduleDep p _ K 1 k ∧
        mvPolynomialSubfield p K 𝒟.E ^ e * (Y - mvPolynomialSubfield p K (X u) ^ a * B) ∈ submoduleSubfield_9 p K 𝒟.rel k ∧ ev K _ x₀ Y ≠ 0

def mvPolynomialInProof_153 {ι κ : Type} (ρ : κ → MvPolynomial ι ℤ) (E : MvPolynomial ι ℤ) (u : ι) (a e : ℕ) :
    κ ⊕ Fin 2 → MvPolynomial (ι ⊕ Fin 3) ℤ := Sum.elim (fun i => rename .inl (ρ i))
  ![X (.inr 1) - X (.inr 0) * rename .inl E, X (.inr 2) - X (.inl u) ^ a * X (.inr 1) ^ e]

def MvPolynomialTotalDegreeCondition_53 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (E : MvPolynomial ι ℤ)
  (u : ι) (d a e k g : ℕ), d + a + e + k ≤ g → E.totalDegree ≤ g → ∀ k' ≥ G g,
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (τ : ι ⊕ Fin 3 → ℝ) (γ' : ℝ) (γ : ℕ → ℝ)
    (Y B : Fin d → MatrixCoeffCarrier K 2 ι), (∀ i, Y i ∈ submoduleDep p _ K (τ ∘ .inl) γ' ∧ Y i ∈ submoduleDep p _ K 1 k ∧ B i ∈ submoduleDep p _ K 1 k ∧
      mvPolynomialSubfield p K E ^ e * (Y i - mvPolynomialSubfield p K (X u) ^ a * B i) ∈ submoduleSubfield_9 p K ρ k) →
    d * (γ' + e * τ (.inr 1)) ≤ γ 0 →
    ∏ i, grpOver p _ K (X (.inr 1, i)) ^ e * pull p K 2 (fun l => (.inl l, i)) (Y i) ∈
      null (ι := (ι ⊕ Fin 3) × Fin d) (κ := (κ ⊕ Fin 2) × Fin d) (φ := Unit) p K 2 k'
        (fun q => aeval (fun l => aevalIdentity p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (l, q.2)) (mvPolynomialInProof_153 ρ E u a e q.1))
        (fun q => τ q.1) γ (fun _ _ => (∏ i, grpOver p _ K (X (.inr 2, i))) ^ 1) 1

def LiftLiftConditionCondition_9 : Prop := ∀ G G', Lift G G' → SizedRelCondition G'
def LiftLiftConditionCondition_6 : Prop := PrimeCharPCondition_42 → MvPolynomialTotalDegreeCondition_62
def LiftLiftConditionCondition_7 : Prop := PrimeCharPCondition_42 → ∀ G G', Lift G G' → SizedRelCondition G → SizedPrimeCondition G'
def LiftCondition_20 : Prop := PrimeCharPCondition_42 → PolynomialMvPolynomialCondition_16 → ∀ G G', Lift G G' → SizedRelCondition G → PrimeCharPCondition_18 G'
def LiftCondition_96 : Prop := PrimeCharPCondition_42 → PrimeIsAlgClosedCondition_8 → IsAlgClosedPolynomialCondition → PolynomialMvPolynomialCondition_17 → ∀ G G', Lift G G' →
  SizedRelCondition G → SizedPrimeCondition G → PrimeCharPCondition_18 G → MvPolynomialHouseExpHouseData G'
def ArithmeticAllDegreesFormCondition_13 : Prop := PrimeCharPCondition_42 → MvPolynomialTotalDegreeCondition_62 → ∀ G G', Lift G G' → SizedRelCondition G → MvPolynomialHouseExpHouseData G → ValuationNatAbsCondition G'
def LiftCondition_127 : Prop := BallEtaleSizedIteratesData → PrimeCharPCondition_42 → ∀ G G', Lift G G' → MvPolynomialTotalDegreeCondition_53 G'

end Arithmetic.CurveReduction.EffectiveFormImpl
