import P.NumberFieldAbc.FixedDegreeInequality.Index2

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def submoduleMvPolynomial_8 {K S σ : Type} [Field K] [CommRing S] [Algebra K S] (𝔅 : Submodule K S) :
    Submodule K (MvPolynomial σ S) where
  carrier := {f | ∀ b, f.coeff b ∈ 𝔅}
  add_mem' ha hb b := by simpa using 𝔅.add_mem (ha b) (hb b)
  zero_mem' b := by simp
  smul_mem' a f hf b := by simpa using 𝔅.smul_mem a (hf b)

def matrixWittVector_5 (S ι κ : Type) [CommRing S] :
    Matrix ι κ (WittVector p (idealMvPowerSeries S fun _ : ι × κ => m + 1)) :=
  fun l k => aevalIdentity p (fun _ : ι × κ => m + 1) S (l, k)

def matrixWittVector_6 {R ι κ : Type} [CommRing R] [DecidableEq κ] (a : ι → ℕ) (k : κ)
    (ν : Matrix ι κ (WittVector p R)) : Matrix ι κ (WittVector p (idealMvPowerSeries R fun _ : ι => m + 1)) :=
  fun l k' => if k' = k then (a l : WittVector p _) + aevalIdentity p (fun _ : ι => m + 1) R l
    else WittVector.map C (ν l k')

end Defs

def PrimeCharPCondition_59 : Prop := PrimeCharPCondition_19 → ∀ (p : ℕ) [Fact p.Prime] (m Γ θ d : ℕ)
  (K S ι κ : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι] [Fintype κ]
  [DecidableEq κ] (Q : MatrixCoeffCarrier K (m + 1) ι) (x : Pt p ι S) (𝔅 : Submodule K S)
  (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) (k : κ), 2 * m ≤ Γ → Q ∈ submoduleDep p _ K 1 d → SubmoduleCondition p m Γ θ x Q 𝔅 →
  index p m Γ I < (θ + 1) * p ^ m →
    ∃ G : idealMvPowerSeries (idealMvPowerSeries S fun _ : ι × κ => m + 1) fun _ : ι => m + 1,
      (∀ ν : Matrix ι κ (WittVector p S), (filterInProof_3 p m x ν Q).coeff I =
        ev S _ (fun l => ν l k) (G.map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom)) ∧
      (∀ a : ι → ℕ, ev (idealMvPowerSeries S fun _ : ι × κ => m + 1) _
          (fun l => (a l : WittVector p (idealMvPowerSeries (idealMvPowerSeries S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)) +
            aevalIdentity p _ _ l) G =
        (filterInProof_3 p m (Pt.map C (Pt.map C x)) (matrixWittVector_6 p m a k (matrixWittVector_5 p m S ι κ)) Q).coeff
          I) ∧
      (∀ γ, G.coeff γ ∉ submoduleMvPolynomial_8 𝔅 →
        2 * Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) γ < p ^ m ∧
          Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2) γ ≤ d * p ^ m) ∧
      ∀ γ b, (G.coeff γ).coeff b ≠ 0 → asIdealEqP p 1 γ + asIdealEqP p 1 b ≤ d

def PrimeCharPCondition_43 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m B T : ℕ) (K R ι κ : Type) [Field K]
  [CharP K p] [CommRing R] [Algebra K R] [Fintype ι] [Fintype κ] [DecidableEq κ]
  (Q : MatrixCoeffCarrier K (m + 1) ι) (x : Pt p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ)
  (I : ProjectiveVarietiesCondition fun _ : κ => m + 1), (∀ l, 1 ≤ a l ∧ a l ≤ B) → FilterAevalIdentityCondition_2 p m B T Q →
  (T + 1) * p ^ m ≤ mapDomainEqDegree p I k →
    ∀ c ∈ ((filterInProof_3 p m (Pt.map C x) (matrixWittVector_6 p m a k ν) Q).coeff I).support,
      p ^ m ≤ Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2) c

def PrimeCharPCondition_62 : Prop := MvPolynomialTotalDegreeCondition_15 → ∀ (p : ℕ) [Fact p.Prime] (m B d : ℕ) (K ι : Type) [Field K]
  [CharP K p] [Fintype ι] (f : idealMvPowerSeries K fun _ : ι => m + 1), B < p → 2 * card ι * d < B →
  (∀ b ∈ f.support,
    2 * Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) b < p ^ m ∧
      Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m) →
  (∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) →
    ∀ c ∈ (ev K _ (fun l => (a l : WittVector p (idealMvPowerSeries K fun _ : ι => m + 1)) + aevalIdentity p _ K l) f).support,
      p ^ m ≤ Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2) c) →
  f = 0

def PrimeCharPCondition_65 : Prop := PrimeCharPCondition_62 → MvPolynomialTotalDegreeCondition_15 → ∀ (p : ℕ) [Fact p.Prime] (m B d : ℕ)
  (K A ι : Type) [Field K] [CharP K p] [CommRing A] [Algebra K A] [Fintype ι] (Z : Submodule K A)
  (G : idealMvPowerSeries A fun _ : ι => m + 1), B < p → 2 * card ι * d < B →
  (∀ γ, G.coeff γ ∉ Z →
    2 * Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) γ < p ^ m ∧
      Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2) γ ≤ d * p ^ m) →
  (∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) → ∀ c,
    (ev A _ (fun l => (a l : WittVector p (idealMvPowerSeries A fun _ : ι => m + 1)) + aevalIdentity p _ A l) G).coeff c ∉ Z →
      p ^ m ≤ Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2) c) →
  ∀ γ, G.coeff γ ∈ Z

def PrimeCharPCondition_60 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → ∀ (p : ℕ) [Fact p.Prime] (m c d : ℕ)
  (K S ι κ η : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S]
  (ν : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S) (k : κ)
  (G : idealMvPowerSeries (idealMvPowerSeries S fun _ : ι × κ => m + 1) fun _ : ι => m + 1), (∀ l a, OfEquivEquivCondition p K (m + 1) w c (ν l a)) →
  (∀ γ, G.coeff γ ∈ submoduleMvPolynomial_8 𝔅) → (∀ γ b, (G.coeff γ).coeff b ≠ 0 → asIdealEqP p 1 γ + asIdealEqP p 1 b ≤ d) →
    ev S _ (fun l => ν l k) (G.map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom) ∈
      𝔅 * submoduleInProof_17 p K (m + 1) w (c * d : ℕ)

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector maximalIdealIdentity)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]

def mvPolynomialWittVector_8 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
  Sum.elim (fun s => X (Sum.inl s)) fun i =>
    aeval (fun l => C (x l) + X l) (MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)) -
      C (mvPolynomialWittVector p K x (ρ i))

def CoeffDegreeCondition (K : Type) [Field K] [Algebra K S] {η : Type} (w : η → WittVector p S) (d T : ℕ)
    (h g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) : Prop :=
  ∀ l, (g l).coeff 0 = 0 ∧ (∀ a, OfEquivEquivCondition p K (m + 1) w (d * a.degree : ℕ) ((g l).coeff a)) ∧
    (∀ a ∈ (aeval g (h l) - X l).support, T < a.degree) ∧ ∀ a ∈ (aeval h (g l) - X l).support,
        T < a.degree

def wittVectorEval_3 (x : Pt p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
    (Q : MatrixCoeffCarrier K (m + 1) (σ ⊕ ν)) : idealMvPowerSeries S fun _ : σ ⊕ ν => m + 1 :=
  ev K _ (fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (aevalIdentity p (fun _ : σ ⊕ ν => m + 1) S) (g l)) Q
end Defs

def PrimeCharPCondition_99 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c k T : ℕ) (K S σ ν η : Type) [Field K]
    [CharP K p] [Field S]
  [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S) (w : η → WittVector p S),
  card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) → (∀ l, OfEquivEquivCondition p K (m + 1) w c (x l)) →
  FilterAevalIdentityCondition p m K w c (mvPolynomialWittVector p K x (matrixDependent ρ)) →
    ∃ g, CoeffDegreeCondition p m K w ((c + k + 2) ^ 4) T (mvPolynomialWittVector_8 p ρ x) g

def PrimeCharPCondition_108 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type) [Field K]
    [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (σ ⊕ ν)) (x : Pt p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k →
      Q ∈ submoduleDep p _ K 1 k →
  (∀ l, OfEquivEquivCondition p K (m + 1) w c (x l)) → CoeffDegreeCondition p m K w ((c + k + 2) ^ 4) T
      (mvPolynomialWittVector_8 p ρ x) g →
  SubmoduleCondition p m Γ θ x Q 𝔅 → index p m Γ I < θ * p ^ m →
    (wittVectorEval_3 p m x g Q).coeff I ∈ 𝔅 * submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def PrimeCharPCondition_105 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ t c k T : ℕ) (K S σ ν η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (σ ⊕ ν)) (x : Pt p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (I : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m →
  (∀ i, (ρ i).totalDegree ≤ k) → Q ∈ submoduleDep p _ K 1 k → AevalIdentityMatrixDependent_2 p m ρ t k Q →
  (∀ l, OfEquivEquivCondition p K (m + 1) w c (x l)) → FilterAevalIdentityCondition p m K w c (mvPolynomialWittVector p K x (matrixDependent ρ)) →
  CoeffDegreeCondition p m K w ((c + k + 2) ^ 4) T (mvPolynomialWittVector_8 p ρ x) g → index p m Γ I ≤ T →
  ∑ i, mapDomainEqDegree p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (wittVectorEval_3 p m x g Q).coeff I ∈
      submoduleInProof_57 p K (m + 1) k (fun i : ν => mvPolynomialWittVector p K x (ρ i)) * submoduleInProof_17 p K (m + 1) w
          ((c + k + 2) ^ 6 : ℕ)

def PrimeCharPCondition_80 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ t k c : ℕ) (K S σ ν κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
      [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (σ ⊕ ν)) (x : Pt p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S))
  (A : Finset κ)
  (w : η → WittVector p S) (𝔅 : Submodule K S) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → t ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
      Q ∈ submoduleDep p _ K 1 k →
  (∀ l, OfEquivEquivCondition p K (m + 1) w c (x l) ∧ ∀ a, OfEquivEquivCondition p K (m + 1) w c (v l a)) →
  CoeffDegreeCondition p m K w ((c + k + 2) ^ 4) ((θ + k + 1) * p ^ m) (mvPolynomialWittVector_8 p ρ x) g →
  (∀ I' : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1, index p m Γ I' < θ * p ^ m →
    (wittVectorEval_3 p m x g Q).coeff I' ∈ 𝔅 * submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)) →
  (∀ I' : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1, index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    ∑ i, mapDomainEqDegree p I' (Sum.inr i) + p ^ m ≤ t * p ^ m → (wittVectorEval_3 p m x g Q).coeff I' ∈
      submoduleInProof_57 p K (m + 1) k (fun i : ν => mvPolynomialWittVector p K x (ρ i)) * submoduleInProof_17 p K (m + 1) w
          ((c + k + 2) ^ 6 : ℕ)) →
  index p m Γ I < (θ + 1) * p ^ m → ∑ a ∈ Aᶜ, mapDomainEqDegree p I a + 3 * p ^ m ≤ t * p ^ m →
      (filterInProof_3 p m x v Q).coeff I ∈
    (𝔅 ⊔ submoduleInProof_57 p K (m + 1) k fun i : ν × Option A =>
      i.2.elim (mvPolynomialWittVector p K x (ρ i.1)) fun a => ∑ l, mvPolynomialWittVector p K x (pderiv l (ρ i.1)) * v l a) *
      submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def PrimeCharPCondition_73 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K]
    [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (σ ⊕ ν)) (x : Pt p (σ ⊕ ν) S),
  k < t → AevalIdentityMatrixDependent_2 p m ρ t k Q → IsUnit (mvPolynomialWittVector p K x (matrixDependent ρ)) → Q = 0

def ArithmeticFixedDegreeCondition_39 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → AddSubgroupMvPolynomialCondition → PrimeCharPCondition_99
def ArithmeticFixedDegreeCondition_42 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_108
def ArithmeticFixedDegreeCondition_34 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_105
def ArithmeticFixedDegreeCondition_51 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_19 → PrimeCharPCondition_80

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ]

def wittVectorAevalIdentity_5 (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : Pt p (σ ⊕ ν) (idealMvPowerSeries S fun _ : κ => m + 1) :=
  fun l => ∑ a, WittVector.map C (v l a) * aevalIdentity p (fun _ : κ => m + 1) S a

def evalWittVector_3 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : Pt p (σ ⊕ ν) (idealMvPowerSeries S fun _ : κ => m + 1) :=
  fun l => eval₂ (WittVector.map C) (wittVectorAevalIdentity_5 p m v) (mvPolynomialWittVector_8 p ρ x l)

def pderivInProof (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) : Pt p (ν × A) S :=
  fun i => ∑ l, mvPolynomialWittVector p K x (pderiv l (ρ i.1)) * v l i.2

def submoduleInProof_201 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (U : ℕ) : Submodule K S :=
  Submodule.map (ev K (fun _ : ν × A => m + 1) (pderivInProof p ρ x v A)).toLinearMap
    (submoduleDep_3 p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m) ⊓
      submoduleDep p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m))
end Defs

def PrimeCharPCondition_161 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (σ ⊕ ν))
  (x : Pt p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
  (w : η → WittVector p S) (I' : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → Q ∈ submoduleDep p _ K 1 k →
  (∀ l, OfEquivEquivCondition p K (m + 1) w c (x l)) →
  CoeffDegreeCondition p m K w ((c + k + 2) ^ 4) T (mvPolynomialWittVector_8 p ρ x) g →
  index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    (wittVectorEval_3 p m x g Q).coeff I' ∈ submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def PrimeCharPCondition_172 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ k d : ℕ) (K S σ ν κ η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Fintype κ] [DecidableEq κ] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (Q : MatrixCoeffCarrier K (m + 1) (σ ⊕ ν)) (x : Pt p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S))
  (w : η → WittVector p S) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  Q ∈ submoduleDep p _ K 1 k → CoeffDegreeCondition p m K w d ((θ + k + 1) * p ^ m) (mvPolynomialWittVector_8 p ρ x) g →
  index p m Γ I < (θ + 1) * p ^ m →
    (filterInProof_3 p m x v Q).coeff I =
      (ev S (fun _ : σ ⊕ ν => m + 1) (evalWittVector_3 p m ρ x v)
        (wittVectorEval_3 p m x g Q)).coeff I

def PrimeCharPCondition_156 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k : ℕ)
  (K S σ ν κ η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
  (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (I' : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, OfEquivEquivCondition p K (m + 1) w c (x l) ∧ ∀ a, OfEquivEquivCondition p K (m + 1) w c (v l a)) →
  index p m Γ I < (θ + 1) * p ^ m →
    (ev S (fun _ : σ ⊕ ν => m + 1) (evalWittVector_3 p m ρ x v) (monomial I' 1)).coeff I ∈
      ⨆ (U : ℕ) (_ : index p m Γ I' + ∑ i, mapDomainEqDegree p I' (Sum.inr i) ≤
          index p m Γ I + ∑ a ∈ Aᶜ, mapDomainEqDegree p I a + U ∧ U ≤ ∑ a ∈ A, mapDomainEqDegree p I a),
        submoduleInProof_201 p m ρ x v A U * submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 4 : ℕ)

def ArithmeticFixedDegreeCondition_29 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_161
def ArithmeticFixedDegreeCondition_41 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_172
def ArithmeticFixedDegreeCondition_32 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_156
def ArithmeticFixedDegreeCondition_30 : Prop :=
  UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_161 → PrimeCharPCondition_172 → PrimeCharPCondition_156 →
    PrimeCharPCondition_80

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def wittVector_24 {A : Type} [CommRing A] (h : WittVector p A) (e : ℤ) (n : ℕ) : WittVector p A :=
  (1 + h) ^ e.toNat * (∑ i ∈ Finset.range n, (-h) ^ i) ^ (-e).toNat

def wittVectorWittVector (x : Pt p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) :
    Pt p ι (idealMvPowerSeries S fun _ : Option ι => m + 1) := fun l =>
  WittVector.map C (x l) *
    wittVector_24 p ((δ : WittVector p _) * WittVector.map C u₁ *
      aevalIdentity p (fun _ : Option ι => m + 1) S none) (e l) n *
    (1 + aevalIdentity p (fun _ : Option ι => m + 1) S (some l))

def arithmeticFixedDegree_2 {K : Type} [Field K] [Algebra K S] (Q : MatrixCoeffCarrier K (m + 1) ι) (x : Pt p ι S)
    (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) : idealMvPowerSeries S fun _ : Option ι => m + 1 :=
  ev K _ (wittVectorWittVector p m x u₁ e δ n) Q

def CardNatAbsCondition_3 {K κ η : Type} [Field K] [Algebra K S] [Fintype ι]
    (Γ θ D k c ε N δ : ℕ) (Q : MatrixCoeffCarrier K (m + 1) ι) (e : ι → ℤ) (x u' t : Pt p ι S) (u : WittVector p S)
    (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S)) (w : η → WittVector p S) :
    Prop :=
  2 * m + 2 ≤ Γ ∧ m + θ + D + N + ε + card ι + ∑ l, (e l).natAbs ≤ k ∧ Q ∈ submoduleDep p _ K 1 k ∧
    SubmoduleDepWittVectorCondition p m K Q D k e ε N ∧ (δ = 1 ∧ ε = 0 ∨ δ = 0 ∧ ∀ a, y (none, a) = 0) ∧
    (∀ l, t l * u' l = u ^ ε) ∧ (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) ∧
    (∀ l a, u * v l a = x l * (u * y (some l, a) + e l * y (none, a))) ∧ FilterAevalIdentityCondition p m K w c u ∧
    (∀ l, FilterAevalIdentityCondition p m K w c (x l)) ∧ ∀ i, OfEquivEquivCondition p K (m + 1) w c (y i)
end Defs

def PrimeCharPCondition_86 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ)
    (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : MatrixCoeffCarrier K (m + 1) ι) (e : ι → ℤ)
      (x u' t : Pt p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S),
  CardNatAbsCondition_3 p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  ∃ M : (ProjectiveVarietiesCondition fun _ : Option ι => m + 1) → (ProjectiveVarietiesCondition fun _ : κ => m + 1) → S,
    (∀ I, index p m Γ I < (θ + 1) * p ^ m → (filterInProof_3 p m x v Q).coeff I =
      ∑ J ∈ (arithmeticFixedDegree_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).support,
          (arithmeticFixedDegree_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) ∧
    (∀ J I, M J I ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧
    (∀ J I, ∀ a ≤ k + 1, u.coeff 0 ^ (a * p ^ m) * M J I ∈ submoduleInProof_17 p K (m + 1) w
        ((c + k + 2) ^ 5 : ℕ)) ∧
    ∀ J I, index p m Γ I < index p m Γ J + p ^ m → u.coeff 0 ^ (δ * p ^ m) * M J I ∈
      submoduleInProof_17 p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
          ((k + 2) ^ 5 : ℕ)

def PrimeCharPCondition_96 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : MatrixCoeffCarrier K (m + 1) ι) (e : ι → ℤ)
      (x u' t : Pt p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  CardNatAbsCondition_3 p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 → SubmoduleCondition p m Γ θ x Q 𝔅 →
    ∀ J, index p m Γ J < θ * p ^ m → (arithmeticFixedDegree_2 p m Q x u₁ e δ
        ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def PrimeCharPCondition_102 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : MatrixCoeffCarrier K (m + 1) ι) (e : ι → ℤ)
      (x u' t : Pt p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  CardNatAbsCondition_3 p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  (∀ J, index p m Γ J < θ * p ^ m → (arithmeticFixedDegree_2 p m Q x u₁ e δ
      ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)) →
    ∀ J, index p m Γ J < (θ + 1) * p ^ m → u.coeff 0 ^ (N * p ^ m) *
        (arithmeticFixedDegree_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈
      Submodule.span K {(∏ l, (x l).coeff 0) ^ (D * p ^ m)} * submoduleInProof_17 p K (m + 1)
          (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
              ((k + 2) ^ 5 : ℕ) ⊔ 𝔅 * submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def ArithmeticFixedDegreeCondition_52 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_19 →
    PrimeCharPCondition_86
def ArithmeticFixedDegreeCondition_46 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_96
def ArithmeticFixedDegreeCondition_40 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_102

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def matrixWittVector_4 [DecidableEq ι] (x : Pt p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ : ℕ) :
    Matrix ι (Option ι) (WittVector p S) :=
  fun l o => o.elim ((δ : WittVector p S) * u₁ * (e l : WittVector p S) * x l) fun l' => if l =
      l' then x l else 0

def aevalIdentityWittVector (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) :
    Pt p (Option ι) (idealMvPowerSeries S fun _ : Option ι => m + 1) :=
  let Y := aevalIdentity p (fun _ : Option ι => m + 1) S
  let h := (δ : WittVector p _) * WittVector.map C u₁ * Y none
  fun o => o.elim (Y none) fun l => (1 + Y (some l) + (e l : WittVector p _) * h) * wittVector_24 p
      h (-e l) n - 1
end Defs

def PrimeCharPCondition_190 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι] [DecidableEq ι] (Q : MatrixCoeffCarrier K (m + 1) ι) (e : ι → ℤ) (x : Pt p ι S)
      (u₁ : WittVector p S)
  (I : ProjectiveVarietiesCondition fun _ : Option ι => m + 1), 2 * m + 2 ≤ Γ → index p m Γ I < n →
    (filterInProof_3 p m x (matrixWittVector_4 p x u₁ e δ) Q).coeff I =
        ∑ J ∈ (arithmeticFixedDegree_2 p m Q x u₁ e δ n).support,
      (arithmeticFixedDegree_2 p m Q x u₁ e δ n).coeff J *
          (ev K _ (aevalIdentityWittVector p m u₁ e δ n) (monomial J 1)).coeff I

def PrimeCharPCondition_164 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S : Type) [Field K] [CharP K p]
    [CommRing S] [Algebra K S]
  (u u₁ : WittVector p S), u * u₁ = 1 → ∀ j ≤ m, u.coeff 0 ^ ((2 * j + 1) * p ^ j) * u₁.coeff j ∈
    submoduleInProof_17 p K (m + 1) (fun _ : Unit => u) (((2 * j + 1) * p ^ j : ℕ) / p ^ m)

def PrimeCharPCondition_160 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] (e : ι → ℤ) (u u₁ : WittVector p S) (J I : ProjectiveVarietiesCondition fun _ : Option ι => m + 1),
      2 * m + 2 ≤ Γ → δ ≤ 1 → 2 ≤ n →
  u * u₁ = 1 → let M := (ev K _ (aevalIdentityWittVector p m u₁ e δ n) (monomial J 1)).coeff I
    (M ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧ ∀ a : ℕ, index p m Γ I ≤ index p m Γ J + a →
      u.coeff 0 ^ (δ * a) * M ∈ submoduleInProof_17 p K (m + 1) (fun _ : Unit => u) (a / p ^ m)

def ArithmeticFixedDegreeCondition_47 : Prop := PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_190
def ArithmeticFixedDegreeCondition_37 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_164
def ArithmeticFixedDegreeCondition_27 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_164 → PrimeCharPCondition_160
def ArithmeticFixedDegreeCondition_43 : Prop :=
  UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_19 → PrimeCharPCondition_190 → PrimeCharPCondition_160 → PrimeCharPCondition_86

end Arithmetic.FixedDegree

end
