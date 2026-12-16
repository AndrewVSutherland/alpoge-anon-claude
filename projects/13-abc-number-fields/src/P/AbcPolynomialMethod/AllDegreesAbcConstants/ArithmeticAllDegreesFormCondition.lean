import P.AbcPolynomialMethod.AllDegreesAbcConstants.RelativeLogHeight
import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticCondition

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier aevalIff_5 zilberPinkHeightsIdentity inlInr_3 inlInr_14 supportMonomial_2 aevalIdentityInl_3 submoduleInProof_111 PrimeSubmoduleCondition PrimeRestrictSupportCondition)

def PrimeSubfieldCondition_25 : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (N : ℕ)
  (F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier ι Unit s => n)), F ∈ submoduleInProof_111 p (ResidueGeometry.PrimeFieldClosure p) n k τ N →
  ∀ (x : ArithmeticCarrier ι Unit s → WittVectorSubfieldCarrier p) (c : ResidueGeometry.PrimeFieldClosure p),
    ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => WittVector.teichmuller p (c ^ inlInr_14 n k τ l) * x l) F =
        c ^ N * ev (ResidueGeometry.PrimeFieldClosure p) _ x F

def PrimeSubfieldCondition_21 : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ)
    [Fact p.Prime] (E : ℕ)
  (F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier ι Unit s => n)) (x : ArithmeticCarrier ι Unit s → WittVectorSubfieldCarrier p),
      (x aevalIff_5).coeff 0 = 1 →
    ev (ResidueGeometry.PrimeFieldClosure p) _ x (supportMonomial_2 p (ResidueGeometry.PrimeFieldClosure p) n k hn τ E F) = ev (ResidueGeometry.PrimeFieldClosure p) _ x F

def PrimeSubfieldCondition_26 : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n)) (x : ArithmeticCarrier ι Unit s → WittVectorSubfieldCarrier p) (v : WittVectorSubfieldCarrier p), 0 < n →
    (x aevalIff_5).coeff 0 = 1 → v * x aevalIff_5 = 1 →
    ev (ResidueGeometry.PrimeFieldClosure p) _ x (aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ P) =
      ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => v ^ zilberPinkHeightsIdentity n k τ l * x (Sum.inl l)) P

def PrimeSubfieldCondition_27 : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n)),
  aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ P ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (inlInr_3 n k τ) E →
  ∀ (m : WittVectorSubfieldCarrier p) (z' : ArithmeticCarrier ι Unit s → WittVectorSubfieldCarrier p), m * z' aevalIff_5 = 1 →
    ev (ResidueGeometry.PrimeFieldClosure p) _ z' (supportMonomial_2 p (ResidueGeometry.PrimeFieldClosure p) n k hn τ E
        (aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ P)) = 0 →
    ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => m ^ zilberPinkHeightsIdentity n k τ l * z' (Sum.inl l)) P = 0

def ArithmeticAllDegreesFormCondition_14 : Prop := PrimeSubmoduleCondition → PrimeRestrictSupportCondition → PrimeSubfieldCondition_25 → PrimeSubfieldCondition_21 → PrimeSubfieldCondition_26 → PrimeSubfieldCondition_27

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier ArithmeticCarrier_3 aevalIff_5 inrInProof mvPolynomialSupport zilberPinkHeightsIdentity traceEqMul mvPolynomialSupport_2 subgroupInProof_14 inlSubgroup inrAevalIff_2 inlInr_3 supportMonomial_2 aevalIdentityInl_3 submoduleInProof_111 PrimeSubmoduleCondition PrimeRestrictSupportCondition PrimeWittVectorCondition_5
  PrimeWittVectorCondition_7 arithmeticInProof_15
  arithmeticInProof_29 wittVector_5 inrInl_8 pNeTotalDegree inrInl_9)

section
variable (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ)
def evalWittVector_2 (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) : Pt p κ (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n) :=
  fun i => eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ i)
def subfieldInProof_41 (u : ℕ → ι) (g : ℕ → ℕ) : ℕ → Unit → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n :=
  fun j _ => grpOver p _ _ (X (u j)) ^ g j
end

def TotalDegreeSupportCondition_2 {ι κ : Type} (n k : ℕ) (τ : ι → ℝ) {R : Type} [CommSemiring R] (ρ : κ → MvPolynomial ι R)
    (E : κ → ℕ) : Prop :=
  ∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (zilberPinkHeightsIdentity n k τ) a ≤ E i) ∧ E i ≤
      (n + 1) * k ^ 3

def PrimeMvPolynomialCondition_54 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤
    k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
      (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
        (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    TotalDegreeSupportCondition_2 n k τ ρ E →
  ∀ i < s, ∀ P ∈ ConstantTuple.submoduleSubfield_8 p n k (evalWittVector_2 p n ρ) τ γ (subfieldInProof_41 p n u g) i,
    aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ P ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (inlInr_3 n k τ)
        (arithmeticInProof_15 n k γ i) ∧
    supportMonomial_2 p (ResidueGeometry.PrimeFieldClosure p) n k hn τ (arithmeticInProof_15 n k γ i)
        (aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ P) ∈
      null p (ResidueGeometry.PrimeFieldClosure p) n (traceEqMul k) (evalWittVector_2 p n (relativeLogHeightImpl n k τ E ρ u)) (mvPolynomialInProof_70 n k τ u) (inrAevalIff_2 k γ)
        (subfieldInProof_41 p n (arithmeticAllDegreesForm_6 s) g) (i + 1)

def PrimeMvPolynomialCondition_24 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
    (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (zilberPinkHeightsIdentity n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (WittVector.map (aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ).toRingHom
      (evalWittVector_2 p n ρ i)).coeff j =
    (wittVector_5 (ι := ι) (φ := Unit) (s := s) p (ResidueGeometry.PrimeFieldClosure p) n (E i) *
      eval₂ (WittVector.map C) (inrInl_8 p (ResidueGeometry.PrimeFieldClosure p) n)
          (mvPolynomialInProof_76 (s := s) (zilberPinkHeightsIdentity n k τ) (E i) (ρ i))).coeff j ∧
  pNeTotalDegree (ResidueGeometry.PrimeFieldClosure p) n hn ((evalWittVector_2 p n (relativeLogHeightImpl (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
    (eval₂ (WittVector.map C) (inrInl_8 p (ResidueGeometry.PrimeFieldClosure p) n)
        (mvPolynomialInProof_76 (s := s) (zilberPinkHeightsIdentity n k τ) (E i) (ρ i))).coeff j

def PrimeMvPolynomialCondition_25 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (zilberPinkHeightsIdentity n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (evalWittVector_2 p n (relativeLogHeightImpl (s := s) n k τ E ρ u) (Sum.inl i)).coeff j ∈ submoduleInProof_111 p (ResidueGeometry.PrimeFieldClosure p) n k τ
      (E i * p ^ j)

def PrimeMvPolynomialCondition_53 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → TotalDegreeSupportCondition_2 n k τ ρ E →
  ∀ c ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (evalWittVector_2 p n ρ), ∀ A ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 k,
    aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ (c * A) ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p)
        (inlInr_3 n k τ) (arithmeticInProof_29 n k) ∧
    supportMonomial_2 p (ResidueGeometry.PrimeFieldClosure p) n k hn τ (arithmeticInProof_29 n k)
        (aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ (c * A)) ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n (traceEqMul k) (evalWittVector_2 p n (relativeLogHeightImpl n k τ E ρ u)) * submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1
          (2 * (arithmeticInProof_29 n k : ℝ))

def ArithmeticAllDegreesFormCondition_57 : Prop := PrimeSubmoduleCondition → PrimeRestrictSupportCondition → PrimeWittVectorCondition_5 → PrimeWittVectorCondition_7 → PrimeMvPolynomialCondition_24 → PrimeMvPolynomialCondition_25 →
    PrimeMvPolynomialCondition_53

def PrimeMvPolynomialCondition_21 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ)
    (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
      (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, g j ≤ k → ∀ A ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 k,
    aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ (subfieldInProof_41 p n u g j () * A) ∈
      submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (inlInr_3 n k τ) (arithmeticInProof_29 n k) ∧
    supportMonomial_2 p (ResidueGeometry.PrimeFieldClosure p) n k hn τ (arithmeticInProof_29 n k)
        (aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ (subfieldInProof_41 p n u g j () * A)) ∈
      (Submodule.span _ {subfieldInProof_41 p n (arithmeticAllDegreesForm_6 (ι := ι) s) g j ()} ⊔
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n (traceEqMul k) (evalWittVector_2 p n (relativeLogHeightImpl n k τ E ρ u))) * submoduleDep p _
            (ResidueGeometry.PrimeFieldClosure p) 1 (2 * (arithmeticInProof_29 n k : ℝ))

def PrimeMvPolynomialCondition_23 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), 1 ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (E : κ → ℕ)
      (j : Fin s),
  ((evalWittVector_2 p n (relativeLogHeightImpl n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n (traceEqMul k) (evalWittVector_2 p n (relativeLogHeightImpl n k τ E ρ u)) ∧
  ∀ a G : ℕ, ∃ α β γ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier ι Unit s => n),
    α ∈ submoduleDep p _ _ 1 (2 * (a + G)) ∧ β ∈ submoduleDep p _ _ 1 (2 * (a + G)) ∧ γ ∈ submoduleDep p _ _ 1 (2 * (a + G)) ∧
    1 = inrInl_9 p _ n hn ^ a * α + grpOver p _ _ (X (inrInProof j () 0)) ^ G * β +
      ((evalWittVector_2 p n (relativeLogHeightImpl n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) * γ

def ArithmeticAllDegreesFormCondition_59 : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ),
    0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
  (∀ l, (zilberPinkHeightsIdentity n k τ l : ℝ) ≤ mvPolynomialSupport n k * τ l + 1 ∧ zilberPinkHeightsIdentity n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, (mvPolynomialSupport n k : ℝ) * γ i + n * k ≤ arithmeticInProof_15 n k γ i ∧ n * k + arithmeticInProof_15 n k γ i ≤ arithmeticInProof_29 n k ∧
      subgroupInProof_14 n k * arithmeticInProof_15 n k γ i ≤ inrAevalIff_2 k γ i) ∧
  4 * arithmeticInProof_29 n k + 2 * k ≤ traceEqMul k

def ArithmeticAllDegreesFormCondition_52 : Prop := PrimeSubmoduleCondition → PrimeRestrictSupportCondition → PrimeMvPolynomialCondition_53 → PrimeMvPolynomialCondition_21 → PrimeMvPolynomialCondition_23 → ArithmeticAllDegreesFormCondition_59 → PrimeMvPolynomialCondition_54

def ArithmeticAllDegreesFormCondition_13 : Prop := PrimeMvPolynomialCondition_54 → PrimeSubfieldCondition_27 → CardMvPolynomialCondition_4

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open Arithmetic.E.ConstantHAbcStatementCondition (PrimeSubmoduleCondition PrimeRestrictSupportCondition PrimeWittVectorCondition_5 PrimeWittVectorCondition_7)

theorem hPdimT_2 (hH : PrimeSubmoduleCondition) (hΦ : PrimeRestrictSupportCondition) (hB : PrimeWittVectorCondition_5) (hW : PrimeWittVectorCondition_7) (hRP : PrimeMvPolynomialCondition_24)
    (nhdsInProof : PrimeMvPolynomialCondition_25)
    (hRT : ArithmeticAllDegreesFormCondition_57) (hPdimT : PrimeMvPolynomialCondition_21) (argumentInProof_77 : PrimeMvPolynomialCondition_23) (hN : ArithmeticAllDegreesFormCondition_59) (hC : ArithmeticAllDegreesFormCondition_52)
    (hSc : PrimeSubfieldCondition_25)
    (hOne : PrimeSubfieldCondition_21) (argumentInProof_22 : PrimeSubfieldCondition_26) (hE : ArithmeticAllDegreesFormCondition_14) (eReal_11 : ArithmeticAllDegreesFormCondition_13) : CardMvPolynomialCondition_4 :=
  eReal_11 (hC hH hΦ (hRT hH hΦ hB hW hRP nhdsInProof) hPdimT argumentInProof_77 hN) (hE hH hΦ hSc hOne argumentInProof_22)

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework

theorem wittVectorIsUnitOfCoeffZeroNeZero_2 : PrimeCoprimeCondition_3 := by
  intro p _ q hq
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  rw [CharP.cast_eq_zero_iff (ResidueGeometry.PrimeFieldClosure p) p] at h
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 hq.symm h

end Arithmetic.AllDegreesForm.WeightedHomogenization

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier inlInr_14 depInProof_3 submoduleInProof_111)

variable {ι : Type} {s n : ℕ} {p : ℕ} [Fact p.Prime]

private theorem wittVectorEqInlInr (k : ℕ) (τ : ι → ℝ) (x : ArithmeticCarrier ι Unit s → WittVectorSubfieldCarrier p)
    (c : ResidueGeometry.PrimeFieldClosure p) (l : ArithmeticCarrier ι Unit s) (j : ℕ) :
    (WittVector.teichmuller p (c ^ inlInr_14 n k τ l) * x l).coeff j =
        c ^ (inlInr_14 n k τ l * p ^ j) * (x l).coeff j := by
  rw [WittVectorDegrees.wittVectorEqCoeff, ← pow_mul]

private theorem subfieldEqDep (k : ℕ) (τ : ι → ℝ) (x : ArithmeticCarrier ι Unit s → WittVectorSubfieldCarrier p)
    (c : ResidueGeometry.PrimeFieldClosure p)
    (a : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι Unit s => n)) (r : ResidueGeometry.PrimeFieldClosure p) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier ι Unit s => n)
        (fun l => WittVector.teichmuller p (c ^ inlInr_14 n k τ l) * x l) (monomial a r) =
      c ^ depInProof_3 p n k τ a * ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier ι Unit s => n) x (monomial a r) := by
  simp only [ev, aeval_monomial, wittVectorEqInlInr, mul_pow, Finsupp.prod_mul]
  have hw : (a.prod fun v e => (c ^ (inlInr_14 n k τ v.1.1 * p ^ v.1.2)) ^ e) = c ^ depInProof_3 p n k τ a := by
    simp only [Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3, Finsupp.prod, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by simp [mul_comm]
  rw [hw]
  ring

theorem hsuppSupport_2 : PrimeSubfieldCondition_25 := by
  intro ι s n k τ p _ N F hF x c
  have hsupp : ∀ a ∈ F.support, depInProof_3 p n k τ a = N := fun a ha =>
    ((mem_restrictSupport_iff _).mp hF) ha
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [subfieldEqDep, hsupp a ha]

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier aevalIff_5 tendstoAtTop)

private theorem finsuppEqProd_4 {ι : Type} {s n : ℕ} (hn : 0 < n) {p : ℕ} [Fact p.Prime]
    (x : ArithmeticCarrier ι Unit s → WittVectorSubfieldCarrier p) (hx : (x aevalIff_5).coeff 0 = 1) (b : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι Unit s => n))
    (e : ℕ) :
    ((b + Finsupp.single (tendstoAtTop n hn) e).prod fun (i : elimInr (fun _ : ArithmeticCarrier ι Unit s => n)) (k : ℕ) =>
        (x i.1.1).coeff i.1.2 ^ k) =
      b.prod fun (i : elimInr (fun _ : ArithmeticCarrier ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k := by
  have hs := Finsupp.prod_single_index (a := tendstoAtTop n hn) (b := e) (pow_zero ((x aevalIff_5).coeff 0))
    (h := fun (i : elimInr (fun _ : ArithmeticCarrier ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k)
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  have h1 : (x (tendstoAtTop (ι := ι) (φ := Unit) (s := s) n hn).1.1).coeff
      (tendstoAtTop (ι := ι) (φ := Unit) (s := s) n hn).1.2 = 1 := hx
  erw [hs, h1, one_pow, mul_one]

theorem supportMonomial_20 : PrimeSubfieldCondition_21 := by
  intro ι s n k hn τ p _ E F x hx
  show ev _ _ x (∑ a ∈ F.support, monomial (a + Finsupp.single (tendstoAtTop n hn) _) (F.coeff a)) = _
  conv_rhs => rw [F.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ev, aeval_monomial]
  congr 1
  exact finsuppEqProd_4 hn x hx a _

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier aevalIff_5 zilberPinkHeightsIdentity wittVector_5 aevalIdentityInl_3 depIdentity_18 coeffTruncatedWittVectorGt wittVectorGtToRingHom)

theorem subfieldAevalIdentity : PrimeSubfieldCondition_26 := by
  intro ι s n k τ p _ P x v _ hx hvImpl
  rw [show aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ P =
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n)
          (fun l => aevalIdentity p (fun _ : ArithmeticCarrier ι Unit s => n) (ResidueGeometry.PrimeFieldClosure p) (Sum.inl l) *
        wittVector_5 (ι := ι) (φ := Unit) (s := s) p (ResidueGeometry.PrimeFieldClosure p) n (zilberPinkHeightsIdentity n k τ l)) P from rfl, depIdentity_18]
  refine coeffTruncatedWittVectorGt (fun l => ?_) P
  obtain ⟨b, hb1, hb2⟩ := wittVectorGtToRingHom (n := n) k τ x hx l
  have hinv : WittVector.truncate n v ^ zilberPinkHeightsIdentity n k τ l * WittVector.truncate n
      (x aevalIff_5) ^ zilberPinkHeightsIdentity n k τ l = 1 := by
    rw [← mul_pow, ← map_mul, hvImpl, map_one, one_pow]
  have hb : b = WittVector.truncate n v ^ zilberPinkHeightsIdentity n k τ l := by
    calc b = (WittVector.truncate n v ^ zilberPinkHeightsIdentity n k τ l * WittVector.truncate n
          (x aevalIff_5) ^ zilberPinkHeightsIdentity n k τ l) * b := by
          rw [hinv, one_mul]
      _ = WittVector.truncate n v ^ zilberPinkHeightsIdentity n k τ l := by rw [mul_assoc, hb2, mul_one]
  change WittVector.truncate n (WittVector.map _ _) = _
  rw [hb1, hb, map_mul, map_pow, mul_comm]

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier aevalIff_5 zilberPinkHeightsIdentity inlInr_3 inlInr_14 supportMonomial_2 supportMonomial aevalIdentityInl_3 submoduleInProof_111 tendstoAtTop)

namespace ArithmeticAllDegreesFormCondition_14

variable {ι : Type} {s n k : ℕ} {p : ℕ} [Fact p.Prime]

theorem powBoundInProof_502 (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (a : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι Unit s => n))
    (h : asIdealEqP p (inlInr_3 n k τ) a ≤ E) : Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3 p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : ArithmeticCarrier ι Unit s, inlInr_3 n k τ t = (inlInr_14 n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [inlInr_3, inlInr_14]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3 p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * asIdealEqP p (inlInr_3 (m + 1) k τ) a := by
    simp only [Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3, asIdealEqP, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, natDegreeBound]
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    ring
  have h' : (Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3 p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3 p (m + 1) k τ a ≤ p ^ m * E)

theorem subfieldMembership_2 (hn : 0 < n) (τ : ι → ℝ) (N : ℕ)
    (F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier ι Unit s => n))
    (hF : ∀ a ∈ F.support, Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3 p n k τ a ≤ N) :
    supportMonomial p (ResidueGeometry.PrimeFieldClosure p) n k hn τ N F ∈ submoduleInProof_111 p (ResidueGeometry.PrimeFieldClosure p) n k τ N := by
  refine Submodule.sum_mem _ fun a ha => ?_
  refine (MvPolynomial.mem_restrictSupport_iff _).2 fun b hb => ?_
  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
  show Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3 p n k τ _ = N
  have h1 : Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3 p n k τ (Finsupp.single (tendstoAtTop (ι := ι) (φ := Unit) (s := s) n hn)
      (N - Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3 p n k τ a)) =
      N - Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3 p n k τ a := by
    show Finsupp.weight (fun v : elimInr (fun _ : ArithmeticCarrier ι Unit s => n) => inlInr_14 n k τ v.1.1 * p ^ v.1.2)
      (Finsupp.single _ _) = _
    rw [Finsupp.weight_single, smul_eq_mul]
    show _ * (1 * p ^ 0) = _
    rw [pow_zero, mul_one, mul_one]
  have h2 := hF a ha
  rw [show Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3 p n k τ (a + _) =
      Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3 p n k τ a + Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3 p n k τ _ from map_add _ _ _, h1]
  omega

end ArithmeticAllDegreesFormCondition_14

open ArithmeticAllDegreesFormCondition_14 in
theorem subInProof_92 : ArithmeticAllDegreesFormCondition_14 := by
  intro _ _ rpowNonneg_2 hEval argumentInProof_22 ι s n k hn τ p _ E P hP m z' mulRightInProof hzeroImpl
  set c : ResidueGeometry.PrimeFieldClosure p := (z' aevalIff_5).coeff 0 with hCEqAdd
  have hmcImpl : m.coeff 0 * c = 1 := by
    rw [hCEqAdd, ← WittVector.mul_coeff_zero, mulRightInProof, WittVector.one_coeff_zero]
  have hc : c ≠ 0 := by
    rintro h
    rw [h, mul_zero] at hmcImpl
    exact zero_ne_one hmcImpl
  have hcc : WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  set x : ArithmeticCarrier ι Unit s → WittVectorSubfieldCarrier p := fun l =>
      WittVector.teichmuller p (c⁻¹ ^ inlInr_14 n k τ l) * z' l with hx
  have hxt : (x aevalIff_5).coeff 0 = 1 := by
    simp only [hx, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    rw [show inlInr_14 n k τ (aevalIff_5 : ArithmeticCarrier ι Unit s) = 1 from rfl, pow_one, ← hCEqAdd, inv_mul_cancel₀ hc]
  have hW := subfieldMembership_2 (k := k) hn τ (p ^ (n - 1) * E)
    (aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ P)
    fun a ha => powBoundInProof_502 hn τ E a (((Finsupp.mem_supported (ResidueGeometry.PrimeFieldClosure p) _).mp hP) ha)
  have h1 := rpowNonneg_2 ι s n k τ p _ _ hW z' c⁻¹
  have h0 : ev (ResidueGeometry.PrimeFieldClosure p) _ z' (supportMonomial p (ResidueGeometry.PrimeFieldClosure p) n k hn τ (p ^ (n - 1) * E)
      (aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ P)) = 0 := hzeroImpl
  rw [h0, mul_zero] at h1
  have h2 : ev (ResidueGeometry.PrimeFieldClosure p) _ x (aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ P) = 0 := by
    rw [← hEval ι s n k hn τ p E _ x hxt]
    exact h1
  have hvImpl : (WittVector.teichmuller p c * m) * x aevalIff_5 = 1 := by
    simp only [hx]
    rw [show inlInr_14 n k τ (aevalIff_5 : ArithmeticCarrier ι Unit s) = 1 from rfl, pow_one,
      show WittVector.teichmuller p c * m * (WittVector.teichmuller p c⁻¹ * z' aevalIff_5) =
        (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) * (m * z' aevalIff_5) by
          ring, hcc, mulRightInProof, one_mul]
  rw [argumentInProof_22 ι s n k τ p P x _ hn hxt hvImpl] at h2
  refine Eq.trans ?_ h2
  refine congrArg (fun y => ev (ResidueGeometry.PrimeFieldClosure p) _ y P) (funext fun l => ?_)
  simp only [hx]
  rw [show inlInr_14 n k τ (Sum.inl l : ArithmeticCarrier ι Unit s) = zilberPinkHeightsIdentity n k τ l from rfl, map_pow,
    show (WittVector.teichmuller p c * m) ^ zilberPinkHeightsIdentity n k τ l *
        (WittVector.teichmuller p c⁻¹ ^ zilberPinkHeightsIdentity n k τ l * z' (Sum.inl l)) =
      (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) ^ zilberPinkHeightsIdentity n k τ l *
        (m ^ zilberPinkHeightsIdentity n k τ l * z' (Sum.inl l)) by ring, hcc, one_pow, one_mul]

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

end
