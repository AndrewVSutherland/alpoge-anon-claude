import P.NumberFieldAbc.FixedDegreeInequality.ArithmeticFixedDegreeCondition2
import P.NumberFieldAbc.FixedDegreeInequality.Index2

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector maximalIdealIdentity)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def wittVectorEval {S σ ν : Type} [CommRing S] (x : Pt p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) :
    Pt p (σ ⊕ ν) (idealMvPowerSeries S fun _ : σ ⊕ ν => m + 1) :=
  fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (aevalIdentity p (fun _ : σ ⊕ ν => m + 1) S) (g l)

def idealInProof_12 (Γ T : ℕ) (κ S : Type) [CommRing S] : Ideal (idealMvPowerSeries S fun _ : κ => m + 1) where
  carrier := {P | ∀ a ∈ P.support, T < index p m Γ a}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    exact (hP a' ha').trans_le (by unfold index; rw [map_add]; exact Nat.le_add_left _ _)
end Defs

def PrimeCharPCondition_154 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (M : MatrixCoeffCarrier K (m + 1) ν), 2 * m + 2 ≤ Γ →
  CoeffDegreeCondition p m K w ((c + k + 2) ^ 4) T (mvPolynomialWittVector_8 p ρ x) g →
    ev K _ (fun i => mvPolynomialWittVector p K (wittVectorEval p m x g) (ρ i)) M -
        ev K _ (fun i => WittVector.map C (mvPolynomialWittVector p K x (ρ i)) +
          aevalIdentity p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M ∈ idealInProof_12 p m Γ T (σ ⊕ ν) S

def PrimeCharPCondition_67 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K]
  [CharP K p] [CommRing S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (r : ν → WittVector p S) (M : MatrixCoeffCarrier K (m + 1) ν) (I : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1),
  M ∈ submoduleDep_3 p (fun _ : ν => m + 1) K 1 t ⊓ submoduleDep p (fun _ : ν => m + 1) K 1 k →
  ∑ i, mapDomainEqDegree p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (ev K _ (fun i => WittVector.map C (r i) + aevalIdentity p (fun _ : σ ⊕ ν => m + 1) S (.inr i))
      M).coeff I ∈ submoduleInProof_57 p K (m + 1) k r

def PrimeCharPCondition_187 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (B : MatrixCoeffCarrier K (m + 1) (σ ⊕ ν)) (I : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → (∀ l, OfEquivEquivCondition p K (m + 1) w c (x l)) →
  CoeffDegreeCondition p m K w ((c + k + 2) ^ 4) T (mvPolynomialWittVector_8 p ρ x) g → B ∈ submoduleDep p _ K 1 k →
  index p m Γ I ≤ T →
    (ev K _ (wittVectorEval p m x g) B).coeff I ∈ submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def PrimeCharPCondition_173 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T E : ℕ)
  (K S σ ν η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → E ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, OfEquivEquivCondition p K (m + 1) w c (x l)) → FilterAevalIdentityCondition p m K w c (mvPolynomialWittVector p K x (matrixDependent ρ)) →
  CoeffDegreeCondition p m K w ((c + k + 2) ^ 4) T (mvPolynomialWittVector_8 p ρ x) g →
    ∃ V : idealMvPowerSeries S fun _ : σ ⊕ ν => m + 1,
      (∀ I, index p m Γ I ≤ T →
        V.coeff I ∈ submoduleInProof_17 p K (m + 1) w ((c + k + 1) * (c + k + 2) ^ 5 : ℕ)) ∧
      V * (mvPolynomialWittVector p K (wittVectorEval p m x g) (matrixDependent ρ)).coeff 0 ^ (E * p ^ m) - 1 ∈
        idealInProof_12 p m Γ T (σ ⊕ ν) S

def ArithmeticFixedDegreeCondition_13 : Prop := PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_154
def ArithmeticFixedDegreeCondition_17 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_187
def ArithmeticFixedDegreeCondition_14 : Prop :=
  UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_173

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V
open Fintype (card)

def PrimeSupportCondition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N j T y : ℕ)
  (I : ProjectiveVarietiesCondition fun _ : Fin N × Fin N => m + 1), (∀ v ∈ I.support, v.1.1.1 ≤ v.1.1.2) →
  2 * Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I < p ^ m →
  (∀ i, ∑ k, mapDomainEqDegree p I (i, k) ≤ T * p ^ m) → (∀ k, ∑ i, mapDomainEqDegree p I (i, k) ≤ T * p ^ m) →
  (N - j) * T * p ^ m ≤ ∑ i : Fin N with j ≤ i.val, ∑ k, mapDomainEqDegree p I (i, k) + y * p ^ m →
    ∀ i : Fin N, j ≤ i.val → (T - 2 * y - 1) * p ^ m ≤ I ⟨((i, i), 0), Nat.succ_pos m⟩

def PrimeCharPCondition_55 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m σ : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (w : η → WittVector p S) (o o' : η) (a : WittVector p S),
  (w o).coeff 0 ≠ 0 → a * w o ^ σ = w o' → ∀ j ≤ m,
    (w o).coeff 0 ^ (σ * (j + 1) * p ^ j) * a.coeff j ∈
      UniformlyEncardCondition.submoduleInProof_17 p K (m + 1) w (((1 + σ * j) * p ^ j : ℕ) / p ^ m : ℝ)

def PrimeCharPCondition_182 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N : ℕ) (K S : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (a b : Fin N × Fin N → WittVector p S) (v : WittVector p S)
      (σ : Fin N → ℕ)
  (J : ProjectiveVarietiesCondition fun _ : Fin N × Fin N => m + 1) (E : ℕ), v.coeff 0 ≠ 0 → (∀ q, a q * v ^ σ q.2 = b q) →
  Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) J ≤ E →
    v.coeff 0 ^ E * ev K _ a (monomial J 1) ∈ UniformlyEncardCondition.submoduleInProof_17 p K (m + 1)
      (fun o : Option (Fin N × Fin N) => o.elim v b)
      ((E + Finsupp.weight (fun q => p ^ q.1.2) J : ℕ) / p ^ m : ℝ)

def ArithmeticFixedDegreeCondition_7 : Prop := PrimeCharPCondition_55 → PrimeCharPCondition_182
def ArithmeticFixedDegreeCondition_12 : Prop := PrimeSupportCondition_3 → PrimeCharPCondition_182 → PrimeCharPCondition_34

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector maximalIdealIdentity)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

def SubmoduleLenCondition_3 : Prop := ∀ (K S φ : Type) [Field K] [CommRing S] [Algebra K S]
    (𝒪 𝓡 : Submodule K S)
  (𝓕 : ℕ → φ → Submodule K S) (len : ℕ) (G : ℕ → Set S), (1 : S) ∈ 𝒪 →
  (∀ a < len, G a ⊆ 𝒪 ∧ ∀ f, G a ⊆ 𝓕 a f ⊔ (Submodule.span K (⋃ b < a, G b) ⊔ 𝓡) * 𝒪) →
  (1 : S) ∈ (Submodule.span K (⋃ b < len, G b) ⊔ 𝓡) * 𝒪 → SubmoduleLenCondition 𝒪 𝓡 𝓕 len

def PrimeCharPCondition_54 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K σ ν : Type) [Field K] [CharP K p]
    [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ θ' k k' : ℕ)
      (Q : MatrixCoeffCarrier K (m + 1) (σ ⊕ ν)),
  θ' ≤ θ → k ≤ k' → AevalIdentityMatrixDependent_2 p m ρ θ k Q → AevalIdentityMatrixDependent_2 p m ρ θ' k' Q

def PrimeShiftCondition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι : Type) [Field K] [CommRing S]
    [Algebra K S]
  [Fintype ι] [DecidableEq ι] (x : Pt p ι S) (Q : MatrixCoeffCarrier K (m + 1) ι), filterInProof_3 p m x 1 Q = shift p m x Q

def PrimeCharPCondition_5 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_19 →
    ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c d : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [CommRing S] [Algebra K S] [Fintype κ] [DecidableEq κ] (Q : MatrixCoeffCarrier K (m + 1) ι) (x : Pt p ι S)
  (ν : Matrix ι κ (WittVector p S)) (a : Matrix κ κ (WittVector p S)) (A : Finset κ)
  (w : η → WittVector p S)
  (𝔅 : Submodule K S), 2 * m + 2 ≤ Γ → (∀ i k, OfEquivEquivCondition p K (m + 1) w c (a i k)) →
  (∀ i k, i ∉ A → k ∈ A → a i k = 0) →
  (∀ I : ProjectiveVarietiesCondition fun _ : κ => m + 1, index p m Γ I < θ * p ^ m → ∑ i ∈ Aᶜ, mapDomainEqDegree p I i < d →
    (filterInProof_3 p m x ν Q).coeff I ∈ 𝔅) →
  ∀ I : ProjectiveVarietiesCondition fun _ : κ => m + 1, index p m Γ I < θ * p ^ m → ∑ i ∈ Aᶜ, mapDomainEqDegree p I i < d →
    (filterInProof_3 p m x (ν * a) Q).coeff I ∈ 𝔅 * submoduleInProof_17 p K (m + 1) w (c * θ : ℕ)

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

def SubmoduleLenCondition_2 : Prop := ∀ (K S φ : Type) [Field K] [CommRing S] [Algebra K S]
    (𝒪 𝓡 : Submodule K S)
  (𝓕 : ℕ → φ → Submodule K S) (len : ℕ) (G : ℕ → Set S), (1 : S) ∈ 𝒪 →
  (∀ a < len, ∀ y ∈ G a, y ∈ 𝒪 ∧ ∀ f, y ∈ 𝓕 a f ⊔ (Submodule.span K (⋃ b < a, G b) ⊔ 𝓡) * 𝒪) →
  (1 : S) ∈ (Submodule.span K (⋃ b < len, G b) ⊔ 𝓡) * 𝒪 → SubmoduleLenCondition 𝒪 𝓡 𝓕 len

def PrimeSupportCondition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι : Type) [Field K] [Fintype ι]
    [DecidableEq ι]
  (P : MatrixCoeffCarrier K (m + 1) ι) (d : ℕ), (∀ b ∈ P.support, ∑ l, mapDomainEqDegree p b l ≤ d * p ^ m) → P ∈ submoduleDep p _ K 1 d

def PrimeCondition_14 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (ι : Type) [Fintype ι]
    [DecidableEq ι]
  (I : ProjectiveVarietiesCondition fun _ : ι => m + 1), asIdealEqP p 1 I = (∑ l, mapDomainEqDegree p I l : ℕ) / (p : ℝ) ^ m

def PrimeCondition_17 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι : Type) [Field K] [Fintype ι]
  (Q : MatrixCoeffCarrier K (m + 1) ι) (D k k' : ℕ) (e : ι → ℤ) (ε N : ℕ), k ≤ k' → SubmoduleDepWittVectorCondition p m K Q D k e ε N →
    SubmoduleDepWittVectorCondition p m K Q D k' e ε N

def PrimeCharPCondition_71 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c d : ℕ) (K S ι κ η : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] [Fintype κ] (x : Pt p ι S) (ν : Matrix ι κ (WittVector p S))
      (w : η → WittVector p S)
  (Q : MatrixCoeffCarrier K (m + 1) ι) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1), Q ∈ submoduleDep p _ K 1 d →
      (∀ l, OfEquivEquivCondition p K (m + 1) w c (x l)) →
  (∀ l k, OfEquivEquivCondition p K (m + 1) w c (ν l k)) →
      (filterInProof_3 p m x ν Q).coeff I ∈ submoduleInProof_17 p K (m + 1) w (c * d : ℕ)

def PrimeCondition_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K S κ κ' : Type) [Field K] [CommRing S]
    [Algebra K S]
  (n k k' : ℕ) (r : Pt p κ S) (e : κ' → κ), k ≤ k' → submoduleInProof_57 p K n k (r ∘ e) ≤ submoduleInProof_57 p K n k' r

structure ShapeKindData.PrimeCharPMvPolynomialWittVectorData {s r : ℕ} {φ : Type} (P : ShapeKindData s r φ) (p : ℕ) [Fact p.Prime]
    (m D W T θ B e t g : ℕ)
    (K S η : Type) [Field K] [CharP K p] [Field S] [Algebra K S]
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
    (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) : Prop where
  addLtCard : P.NumberFieldLogHeightCondition W T θ g
  degree_lt : D + 1 ≤ T
  normLePow : 2 * (s + r) ^ 2 * (D + 1) < B
  size : m + s + r + W + T + B + t ≤ g
  hGLtP : g < p
  equations : ∀ i, (ρ i).totalDegree ≤ g
  primeCharP_3 : SupportNatAbsCondition p m K ρ D W θ Q
  valuationIff_16 : AevalIdentityMatrixDependent_2 p m ρ θ g Q
  aevalPderiv : FilterAevalIdentityCondition_2 p m B (T - 1) Q
  completionIdentityGt : P.SignIdentityWittVectorCondition z D W T e t
  units : P.FieldIdentitySubmatrixCondition z (FilterAevalIdentityCondition p m K w g)
  matrixDependent_2 : FilterAevalIdentityCondition p m K w g (mvPolynomialWittVector p K z.x (matrixDependent ρ))
  elements : P.EvalIdentityShapeCondition z (OfEquivEquivCondition p K (m + 1) w g)

namespace ShapeKindData
variable {s r : ℕ} {φ R : Type} [CommRing R] (P : ShapeKindData s r φ) (z : IterateClass s r φ R)
def matrixInProof_75 (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l k => z.x l * P.fieldIdentity z j l k
def chartImpl (j : Fin (s + 1)) (f : φ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l i =>
  z.x l * (z.y j f (some l, i) + ((P.shape f).e l : R) * z.y j f (none, i) * Ring.inverse
      (z.u (P.shape f).real))
def UnivSupCondition_2 (p m T j : ℕ) (I : ProjectiveVarietiesCondition fun _ : Fin (s + r) => m + 1) : Prop :=
  (∃ k, T * p ^ m ≤ mapDomainEqDegree p I k) ∨
  ∑ k : Fin (s + r) with j ≤ k.val, mapDomainEqDegree p I k + P.y j * p ^ m < (s + r - j) * T * p ^ m ∨
  ∑ k, P.σ j k * mapDomainEqDegree p I k + Finset.univ.sup (P.σ j) * p ^ m ≤ P.G j * p ^ m
end ShapeKindData

def submoduleInProof_89 {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m Γ T θ' j : ℕ) {K S : Type} [Field K]
    [CommRing S]
    [Algebra K S] (P : ShapeKindData s r φ) (z : IterateClass s r φ (WittVector p S))
        (Q : MatrixCoeffCarrier K (m + 1) (Fin s ⊕ Fin r)) :
    Set S :=
  {c | ∃ I, index p m Γ I < (θ' + 1) * p ^ m ∧ P.UnivSupCondition_2 p m T j I ∧
      (filterInProof_3 p m z.x (P.matrixInProof_75 z j) Q).coeff I = c}

def submoduleInProof_161 {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m k : ℕ) {K S : Type} [Field K]
    [CommRing S]
    [Algebra K S] (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K))
        (z : IterateClass s r φ (WittVector p S)) :
    Submodule K S :=
  submoduleInProof_57 p K (m + 1) k (evalEqZero_4 (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)

def wittVector_39 (m D n : ℕ) : ℕ := 2 * m * ((n - 1) * (D + 1) + 3) + 2
def wittVector_36 (m D n : ℕ) : ℕ := wittVector_39 m D n * ((n - 1) * (D + 1) + 1)

def PrimeCharPCondition_171 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKindData s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : ProjectiveVarietiesCondition fun _ : Fin (s + r) => m + 1),
  P.PrimeCharPMvPolynomialWittVectorData p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  SubmoduleCondition p m Γ θ' z.x Q 𝔅 → index p m Γ I < (θ' + 1) * p ^ m →
  ∑ i : Fin (s + r) with s ≤ i.val, mapDomainEqDegree p I i + P.y s * p ^ m < r * T * p ^ m →
  (filterInProof_3 p m z.x (P.matrixInProof_75 z s) Q).coeff I ∈
    (𝔅 ⊔ submoduleInProof_161 p m k ρ z) * submoduleInProof_17 p K (m + 1) w ((2 * g + k + 2) ^ 10 : ℕ)

def PrimeCharPCondition_150 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKindData s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1))
  (f : φ) (I : ProjectiveVarietiesCondition fun _ : Fin (s + r) => m + 1),
  P.PrimeCharPMvPolynomialWittVectorData p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  SubmoduleCondition p m Γ θ' z.x Q 𝔅 → index p m Γ I < (θ' + 1) * p ^ m →
  (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).valuationEqOne_2 D W * p ^ m) *
      (filterInProof_3 p m z.x (P.chartImpl z j f) Q).coeff I ∈
    Submodule.span K {(∏ l, (z.x l).coeff 0) ^ (D * p ^ m)} *
      submoduleInProof_17 p K (m + 1) (P.evalIdentity_2 z (some j) f) ((k + 2) ^ 10 : ℕ) ⊔
    𝔅 * submoduleInProof_17 p K (m + 1) w ((g + k + 2) ^ 10 : ℕ)

def PrimeCharPCondition_151 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKindData s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1))
  (f : φ),
  P.PrimeCharPMvPolynomialWittVectorData p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  SubmoduleCondition p m Γ θ' z.x Q 𝔅 → (∀ I : ProjectiveVarietiesCondition fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, mapDomainEqDegree p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (filterInProof_3 p m z.x (P.matrixInProof_75 z j) Q).coeff I ∈ 𝔅) →
  ∀ I : ProjectiveVarietiesCondition fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, mapDomainEqDegree p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (filterInProof_3 p m z.x (P.chartImpl z j f) Q).coeff I ∈ 𝔅 * submoduleInProof_17 p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)

def PrimeCharPCondition_92 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKindData s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1))
  (f : φ) (I : ProjectiveVarietiesCondition fun _ : Fin (s + r) => m + 1),
  P.PrimeCharPMvPolynomialWittVectorData p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  SubmoduleCondition p m Γ θ' z.x Q 𝔅 → (∀ I' : ProjectiveVarietiesCondition fun _ : Fin (s + r) => m + 1,
          index p m Γ I' < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, mapDomainEqDegree p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (filterInProof_3 p m z.x (P.matrixInProof_75 z j) Q).coeff I' ∈ 𝔅) →
  index p m Γ I < (θ' + 1) * p ^ m → (∀ i, mapDomainEqDegree p I i ≤ T * p ^ m) →
  ∑ i, P.σ j i * mapDomainEqDegree p I i + Finset.univ.sup (P.σ j) * p ^ m ≤ P.G j * p ^ m →
  (filterInProof_3 p m z.x (P.matrixInProof_75 z j) Q).coeff I ∈
    Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
      submoduleInProof_17 p K (m + 1) (P.evalIdentity_2 z (some j) f) (2 * (g + k + 2) ^ 10 : ℕ) ⊔
    𝔅 * submoduleInProof_17 p K (m + 1) w (2 * (g + k + 2) ^ 10 : ℕ)

def PrimeCharPCondition_194 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g : ℕ) (K S η : Type) [Field K]
    [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKindData s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (j : Fin (s + 1)),
      P.PrimeCharPMvPolynomialWittVectorData p m D W T θ B e t g K S η ρ Q z w →
  ∃ M : Matrix (Fin (s + r)) (Fin s ⊕ Fin r) (WittVector p S), M * P.matrixInProof_75 z j = 1 ∧
      P.matrixInProof_75 z j * M = 1 ∧
    ∀ i l, OfEquivEquivCondition p K (m + 1) w ((g + 2) ^ 3 : ℕ) (M i l)

def PrimeCharPCondition_181 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKindData s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : ℕ),
      P.PrimeCharPMvPolynomialWittVectorData p m D W T θ B e t g K S η ρ Q z w →
  2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k → P.j₁ ≤ j → j < s →
  submoduleInProof_89 p m Γ T θ' (j + 1) P z Q ⊆ (𝔅 : Set S) →
  ∀ I : ProjectiveVarietiesCondition fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j ≤ i.val, mapDomainEqDegree p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (filterInProof_3 p m z.x (P.matrixInProof_75 z j) Q).coeff I ∈ 𝔅 * submoduleInProof_17 p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)

def PrimeCharPCondition_149 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKindData s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S),
      P.PrimeCharPMvPolynomialWittVectorData p m D W T θ B e t g K S η ρ Q z w →
  Γ = wittVector_39 m D (s + r) → θ' ≤ wittVector_36 m D (s + r) → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  submoduleInProof_89 p m Γ T θ' P.j₁ P z Q ⊆ (𝔅 : Set S) →
  SubmoduleCondition p m Γ (θ' + 1) z.x Q (𝔅 * submoduleInProof_17 p K (m + 1) w ((g + k + 2) ^ 5 : ℕ))

def PrimeCharPCondition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKindData s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (𝔄 : Submodule K S) (j : Fin (s + 1))
  (f : φ), P.PrimeCharPMvPolynomialWittVectorData p m D W T θ B e t g K S η ρ Q z w →
  2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
      SubmoduleCondition p m Γ θ' z.x Q (𝔄 * submoduleInProof_17 p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)) →
  P.j₁ ≤ j.val → (∀ j' : ℕ, j.val < j' → j' ≤ s → submoduleInProof_89 p m Γ T θ' j' P z Q ⊆ (𝔄 : Set S)) →
  submoduleInProof_89 p m Γ T θ' j P z Q ⊆ ((Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
      submoduleInProof_17 p K (m + 1) (P.evalIdentity_2 z (some j) f) ((2 * g + k + 2) ^ 11 : ℕ) ⊔
    (𝔄 ⊔ submoduleInProof_161 p m k ρ z) * submoduleInProof_17 p K (m + 1) w ((2 * g + k + 2) ^ 11 : ℕ) :
        Submodule K S) : Set S)

def PrimeCharPCondition_179 (G : ℕ → ℕ → ℕ) : Prop := ∀ m D : ℕ, ∃ e ≤ G m (D + 1),
    ∀ (p : ℕ) [Fact p.Prime] (W T θ B t g k : ℕ)
  (K S η : Type) [Field K] [CharP K p] [Infinite K] [Field S] [Algebra K S] (s r : ℕ) (φ : Type)
  (P : ShapeKindData s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S),
      P.PrimeCharPMvPolynomialWittVectorData p m D W T θ B e t g K S η ρ Q z w →
  G m (D + 1) ≤ g → (g + 2) ^ 4 ≤ k → SubmoduleCondition p m (wittVector_39 m D (s + r))
      (wittVector_36 m D (s + r) + 1) z.x Q 𝔅 →
  (∀ f, (z.x P.l₁).coeff 0 ^ (e * p ^ m) ∈ Submodule.span K {(z.β none f).coeff 0 ^ p ^ m} *
      submoduleInProof_17 p K (m + 1) (P.evalIdentity_2 z none f) k ⊔ 𝔅 * submoduleInProof_17 p K (m + 1) w k) ∧
    ∃ y ∈ submoduleInProof_17 p K (m + 1) w k, (z.x P.l₁).coeff 0 ^ (e * p ^ m) * y = 1

def PrimeConditionCondition_3 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_56 → PrimeCharPCondition_54 → PrimeSupportCondition_2 →
    PrimeCondition_8 → PrimeCharPCondition_171
def PrimeConditionCondition_8 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_53 → PrimeCondition_17 → PrimeSupportCondition_2 →
    PrimeCharPCondition_150
def WittVectorCondition_8 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_19 → PrimeCharPCondition_5 → PrimeCharPCondition_151
def WittVectorCondition_7 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_19 → PrimeCharPCondition_20 → PrimeCharPCondition_34 →
    PrimeSupportCondition_2 →
  PrimeCharPCondition_150 → PrimeCharPCondition_151 → PrimeCharPCondition_92
def WittVectorCondition_9 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_194
def PrimeConditionCondition_9 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_19 → PrimeCharPCondition_5 → PrimeCharPCondition_194 →
    PrimeCharPCondition_181
def PrimeConditionCondition_2 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_19 → PrimeShiftCondition_2 → PrimeSupportCondition_2 → PrimeCharPCondition_194 →
    PrimeCharPCondition_149
def PrimeConditionCondition_7 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_20 → PrimeSupportCondition_2 → PrimeCharPCondition_171 → PrimeCharPCondition_92 →
    PrimeCharPCondition_181 →
  PrimeCharPCondition_3
def PrimeConditionCondition_4 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCondition_14 → ∀ G, PrimeCharPCondition_11 G → PrimeCharPCondition_179 G
def PrimeConditionCondition_5 : Prop := SubmoduleLenCondition_2 → UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeSupportCondition_2 → PrimeCharPCondition_71 →
    PrimeCondition_8 →
  PrimeCondition_14 → PrimeCharPCondition_3 → PrimeCharPCondition_149 → ∀ G, PrimeCharPCondition_179 G → LenCondition G

end Arithmetic.FixedDegree

end
