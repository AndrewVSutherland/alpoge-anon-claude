import P.FixedDegreeWittMethod.WittCoordinateIdeals.ArithmeticFixedDegreeCondition2

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def matrixWittVector_4 [DecidableEq ι] (x : Pt p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ : ℕ) :
    Matrix ι (Option ι) (WittVector p S) :=
  fun l o => o.elim ((δ : WittVector p S) * u₁ * (e l : WittVector p S) * x l) fun l' => if l = l' then x l else 0

def aevalIdentityWittVector (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) : Pt p (Option ι) (idealMvPowerSeries S fun _ : Option ι => m + 1) :=
  let Y := aevalIdentity p (fun _ : Option ι => m + 1) S
  let h := (δ : WittVector p _) * WittVector.map C u₁ * Y none
  fun o => o.elim (Y none) fun l => (1 + Y (some l) + (e l : WittVector p _) * h) * wittVector_24 p h (-e l) n - 1
end Defs

def PrimeCharPCondition_190 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι] [DecidableEq ι] (Q : MatrixCoeffCarrier K (m + 1) ι) (e : ι → ℤ) (x : Pt p ι S) (u₁ : WittVector p S)
  (I : ProjectiveVarietiesCondition fun _ : Option ι => m + 1), 2 * m + 2 ≤ Γ → index p m Γ I < n →
    (filterInProof_3 p m x (matrixWittVector_4 p x u₁ e δ) Q).coeff I = ∑ J ∈ (arithmeticFixedDegree_2 p m Q x u₁ e δ n).support,
      (arithmeticFixedDegree_2 p m Q x u₁ e δ n).coeff J * (ev K _ (aevalIdentityWittVector p m u₁ e δ n) (monomial J 1)).coeff I

def PrimeCharPCondition_164 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S]
  (u u₁ : WittVector p S), u * u₁ = 1 → ∀ j ≤ m, u.coeff 0 ^ ((2 * j + 1) * p ^ j) * u₁.coeff j ∈
    submoduleInProof_17 p K (m + 1) (fun _ : Unit => u) (((2 * j + 1) * p ^ j : ℕ) / p ^ m)

def PrimeCharPCondition_160 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K] [CharP K p] [CommRing S]
  [Algebra K S] (e : ι → ℤ) (u u₁ : WittVector p S) (J I : ProjectiveVarietiesCondition fun _ : Option ι => m + 1), 2 * m + 2 ≤ Γ → δ ≤ 1 → 2 ≤ n →
  u * u₁ = 1 → let M := (ev K _ (aevalIdentityWittVector p m u₁ e δ n) (monomial J 1)).coeff I
    (M ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧ ∀ a : ℕ, index p m Γ I ≤ index p m Γ J + a →
      u.coeff 0 ^ (δ * a) * M ∈ submoduleInProof_17 p K (m + 1) (fun _ : Unit => u) (a / p ^ m)

def ArithmeticFixedDegreeCondition_47 : Prop := PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_190
def ArithmeticFixedDegreeCondition_37 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_164
def ArithmeticFixedDegreeCondition_27 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_164 → PrimeCharPCondition_160
def ArithmeticFixedDegreeCondition_43 : Prop :=
  UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_19 → PrimeCharPCondition_190 → PrimeCharPCondition_160 → PrimeCharPCondition_86

end Arithmetic.FixedDegree
