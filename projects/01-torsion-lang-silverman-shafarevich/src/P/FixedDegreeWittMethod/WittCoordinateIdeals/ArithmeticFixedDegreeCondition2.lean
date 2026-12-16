import P.FixedDegreeWittMethod.WittCoordinateIdeals.Index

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

def PrimeCharPCondition_86 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : MatrixCoeffCarrier K (m + 1) ι) (e : ι → ℤ) (x u' t : Pt p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S),
  CardNatAbsCondition_3 p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  ∃ M : (ProjectiveVarietiesCondition fun _ : Option ι => m + 1) → (ProjectiveVarietiesCondition fun _ : κ => m + 1) → S,
    (∀ I, index p m Γ I < (θ + 1) * p ^ m → (filterInProof_3 p m x v Q).coeff I =
      ∑ J ∈ (arithmeticFixedDegree_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).support, (arithmeticFixedDegree_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) ∧
    (∀ J I, M J I ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧
    (∀ J I, ∀ a ≤ k + 1, u.coeff 0 ^ (a * p ^ m) * M J I ∈ submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)) ∧
    ∀ J I, index p m Γ I < index p m Γ J + p ^ m → u.coeff 0 ^ (δ * p ^ m) * M J I ∈
      submoduleInProof_17 p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) ((k + 2) ^ 5 : ℕ)

def PrimeCharPCondition_96 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : MatrixCoeffCarrier K (m + 1) ι) (e : ι → ℤ) (x u' t : Pt p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  CardNatAbsCondition_3 p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 → SubmoduleCondition p m Γ θ x Q 𝔅 →
    ∀ J, index p m Γ J < θ * p ^ m → (arithmeticFixedDegree_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def PrimeCharPCondition_102 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : MatrixCoeffCarrier K (m + 1) ι) (e : ι → ℤ) (x u' t : Pt p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  CardNatAbsCondition_3 p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  (∀ J, index p m Γ J < θ * p ^ m → (arithmeticFixedDegree_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)) →
    ∀ J, index p m Γ J < (θ + 1) * p ^ m → u.coeff 0 ^ (N * p ^ m) * (arithmeticFixedDegree_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈
      Submodule.span K {(∏ l, (x l).coeff 0) ^ (D * p ^ m)} * submoduleInProof_17 p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) ((k + 2) ^ 5 : ℕ) ⊔ 𝔅 * submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def ArithmeticFixedDegreeCondition_52 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_19 → PrimeCharPCondition_86
def ArithmeticFixedDegreeCondition_46 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_96
def ArithmeticFixedDegreeCondition_40 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_102

end Arithmetic.FixedDegree
