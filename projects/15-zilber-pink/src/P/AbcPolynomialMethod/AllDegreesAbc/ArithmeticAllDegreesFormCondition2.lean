import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition3

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier ArithmeticCarrier_3 aevalIff_5 inrInProof mvPolynomialSupport zilberPinkHeightsIdentity traceEqMul mvPolynomialSupport_2 subgroupInProof_14 inlSubgroup inrAevalIff_2 inlInr_3 supportMonomial_2 aevalIdentityInl_3 submoduleInProof_111 PrimeSubmoduleCondition PrimeRestrictSupportCondition PrimeWittVectorCondition_5 PrimeWittVectorCondition_7 arithmeticInProof_15
  arithmeticInProof_29 wittVector_5 inrInl_8 pNeTotalDegree inrInl_9)

section
variable (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ)
def evalWittVector_2 (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) : Pt p κ (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n) :=
  fun i => eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ i)
def subfieldInProof_41 (u : ℕ → ι) (g : ℕ → ℕ) : ℕ → Unit → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n :=
  fun j _ => grpOver p _ _ (X (u j)) ^ g j
end

def TotalDegreeSupportCondition_2 {ι κ : Type} (n k : ℕ) (τ : ι → ℝ) {R : Type} [CommSemiring R] (ρ : κ → MvPolynomial ι R) (E : κ → ℕ) : Prop :=
  ∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (zilberPinkHeightsIdentity n k τ) a ≤ E i) ∧ E i ≤ (n + 1) * k ^ 3

def PrimeMvPolynomialCondition_54 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    TotalDegreeSupportCondition_2 n k τ ρ E →
  ∀ i < s, ∀ P ∈ ConstantTuple.submoduleSubfield_8 p n k (evalWittVector_2 p n ρ) τ γ (subfieldInProof_41 p n u g) i,
    aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ P ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (inlInr_3 n k τ) (arithmeticInProof_15 n k γ i) ∧
    supportMonomial_2 p (ResidueGeometry.PrimeFieldClosure p) n k hn τ (arithmeticInProof_15 n k γ i) (aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ P) ∈
      null p (ResidueGeometry.PrimeFieldClosure p) n (traceEqMul k) (evalWittVector_2 p n (relativeLogHeightImpl n k τ E ρ u)) (mvPolynomialInProof_70 n k τ u) (inrAevalIff_2 k γ)
        (subfieldInProof_41 p n (arithmeticAllDegreesForm_6 s) g) (i + 1)

def PrimeMvPolynomialCondition_24 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (zilberPinkHeightsIdentity n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (WittVector.map (aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ).toRingHom (evalWittVector_2 p n ρ i)).coeff j =
    (wittVector_5 (ι := ι) (φ := Unit) (s := s) p (ResidueGeometry.PrimeFieldClosure p) n (E i) *
      eval₂ (WittVector.map C) (inrInl_8 p (ResidueGeometry.PrimeFieldClosure p) n) (mvPolynomialInProof_76 (s := s) (zilberPinkHeightsIdentity n k τ) (E i) (ρ i))).coeff j ∧
  pNeTotalDegree (ResidueGeometry.PrimeFieldClosure p) n hn ((evalWittVector_2 p n (relativeLogHeightImpl (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
    (eval₂ (WittVector.map C) (inrInl_8 p (ResidueGeometry.PrimeFieldClosure p) n) (mvPolynomialInProof_76 (s := s) (zilberPinkHeightsIdentity n k τ) (E i) (ρ i))).coeff j

def PrimeMvPolynomialCondition_25 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (zilberPinkHeightsIdentity n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (evalWittVector_2 p n (relativeLogHeightImpl (s := s) n k τ E ρ u) (Sum.inl i)).coeff j ∈ submoduleInProof_111 p (ResidueGeometry.PrimeFieldClosure p) n k τ (E i * p ^ j)

def PrimeMvPolynomialCondition_53 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → TotalDegreeSupportCondition_2 n k τ ρ E →
  ∀ c ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (evalWittVector_2 p n ρ), ∀ A ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 k,
    aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ (c * A) ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (inlInr_3 n k τ) (arithmeticInProof_29 n k) ∧
    supportMonomial_2 p (ResidueGeometry.PrimeFieldClosure p) n k hn τ (arithmeticInProof_29 n k) (aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ (c * A)) ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n (traceEqMul k) (evalWittVector_2 p n (relativeLogHeightImpl n k τ E ρ u)) * submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 (2 * (arithmeticInProof_29 n k : ℝ))

def ArithmeticAllDegreesFormCondition_57 : Prop := PrimeSubmoduleCondition → PrimeRestrictSupportCondition → PrimeWittVectorCondition_5 → PrimeWittVectorCondition_7 → PrimeMvPolynomialCondition_24 → PrimeMvPolynomialCondition_25 → PrimeMvPolynomialCondition_53

def PrimeMvPolynomialCondition_21 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, g j ≤ k → ∀ A ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 k,
    aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ (subfieldInProof_41 p n u g j () * A) ∈
      submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (inlInr_3 n k τ) (arithmeticInProof_29 n k) ∧
    supportMonomial_2 p (ResidueGeometry.PrimeFieldClosure p) n k hn τ (arithmeticInProof_29 n k) (aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ (subfieldInProof_41 p n u g j () * A)) ∈
      (Submodule.span _ {subfieldInProof_41 p n (arithmeticAllDegreesForm_6 (ι := ι) s) g j ()} ⊔
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n (traceEqMul k) (evalWittVector_2 p n (relativeLogHeightImpl n k τ E ρ u))) * submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 (2 * (arithmeticInProof_29 n k : ℝ))

def PrimeMvPolynomialCondition_23 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), 1 ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (E : κ → ℕ) (j : Fin s),
  ((evalWittVector_2 p n (relativeLogHeightImpl n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n (traceEqMul k) (evalWittVector_2 p n (relativeLogHeightImpl n k τ E ρ u)) ∧
  ∀ a G : ℕ, ∃ α β γ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier ι Unit s => n),
    α ∈ submoduleDep p _ _ 1 (2 * (a + G)) ∧ β ∈ submoduleDep p _ _ 1 (2 * (a + G)) ∧ γ ∈ submoduleDep p _ _ 1 (2 * (a + G)) ∧
    1 = inrInl_9 p _ n hn ^ a * α + grpOver p _ _ (X (inrInProof j () 0)) ^ G * β +
      ((evalWittVector_2 p n (relativeLogHeightImpl n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) * γ

def ArithmeticAllDegreesFormCondition_59 : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
  (∀ l, (zilberPinkHeightsIdentity n k τ l : ℝ) ≤ mvPolynomialSupport n k * τ l + 1 ∧ zilberPinkHeightsIdentity n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, (mvPolynomialSupport n k : ℝ) * γ i + n * k ≤ arithmeticInProof_15 n k γ i ∧ n * k + arithmeticInProof_15 n k γ i ≤ arithmeticInProof_29 n k ∧ subgroupInProof_14 n k * arithmeticInProof_15 n k γ i ≤ inrAevalIff_2 k γ i) ∧
  4 * arithmeticInProof_29 n k + 2 * k ≤ traceEqMul k

def ArithmeticAllDegreesFormCondition_52 : Prop := PrimeSubmoduleCondition → PrimeRestrictSupportCondition → PrimeMvPolynomialCondition_53 → PrimeMvPolynomialCondition_21 → PrimeMvPolynomialCondition_23 → ArithmeticAllDegreesFormCondition_59 → PrimeMvPolynomialCondition_54

def ArithmeticAllDegreesFormCondition_13 : Prop := PrimeMvPolynomialCondition_54 → PrimeSubfieldCondition_27 → CardMvPolynomialCondition_4

end Arithmetic.AllDegreesForm.WeightedHomogenization
