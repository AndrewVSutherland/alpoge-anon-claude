module
public import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RelNorm

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.modularFormCard IsDedekindDomain
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

section Target
variable {F : Type} [Field F] [NumberField F]

def rangeCoeff {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (a b : R) : R := eval ![a, b] G

def heightOneSpectrumIntValuation (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
      (_ : v.intValuation (rangeCoeff G a b) < max (v.intValuation a) (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ F

end Target

def NumberFieldFinrankCondition_23 (d q : ℕ) (δ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 2) (𝓞 F), G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) →
    ∀ B : ℝ, (∀ i, varLocalHeight (G.coeff i) ≤ B) → ∀ a b : 𝓞 F, b ≠ 0 → rangeCoeff G a b ≠ 0 →
      A * (logDiscr F + B) ≤ AbcStatement.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * AbcStatement.ht ((a : F) / b) ≤ heightOneSpectrumIntValuation q G a b

abbrev IhCases (r : ℕ) : Type := Fin 9 ⊕ Fin (r ^ 2 + 1)

namespace IhCases
variable {r : ℕ}
abbrev polynomialMvPolynomial_4 : IhCases r := .inl 0
abbrev valuationEqSubring : IhCases r := .inl 1
abbrev beta : IhCases r := .inl 2
abbrev sMemEval : IhCases r := .inl 3
abbrev zeta : IhCases r := .inl 4
abbrev sumMemSubmodule_2 : IhCases r := .inl 5
abbrev lead : IhCases r := .inl 6
abbrev inlInr_9 : IhCases r := .inl 7
abbrev inlInr_12 : IhCases r := .inl 8
abbrev zMemRange (j : Fin (r ^ 2 + 1)) : IhCases r := .inr j
end IhCases

section Relations
variable (R : Type) [CommRing R] (r : ℕ)

def mvPolynomialIteratedPreimage (G : MvPolynomial (Fin 2) R) : MvPolynomial (IhCases r) R := aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] G

def mvPolynomialInProof_227 : MvPolynomial (IhCases r) R := ∏ j, X (IhCases.zMemRange j) ^ ex r j

def mvPolynomialInProof_93 : MvPolynomial (IhCases r) R := ∏ j, X (IhCases.zMemRange j) ^ (ex r j - 1)

def hNeBoundedDegree (K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) : Fin 5 → MvPolynomial (IhCases r) R :=
  ![C s₀ ^ r * mvPolynomialIteratedPreimage R r G - X IhCases.beta ^ r * X IhCases.sMemEval,
    C n₀ * mvPolynomialIteratedPreimage R r G - mvPolynomialInProof_227 R r * X IhCases.sumMemSubmodule_2,
    X IhCases.zeta * X IhCases.beta - C s₀,
    X IhCases.lead - X IhCases.polynomialMvPolynomial_4 ^ K' * mvPolynomialInProof_93 R r,
    X IhCases.inlInr_9 * X IhCases.polynomialMvPolynomial_4 + X IhCases.inlInr_12 * X IhCases.valuationEqSubring - C M]

end Relations

def surjectiveIffValuation (r : ℕ) : ℕ → IhCases r
  | 0 => IhCases.lead
  | _ + 1 => IhCases.polynomialMvPolynomial_4

def totalDegreeNatDegree (s l m : ℕ) : ℕ := 2 * submoduleInProof_26 m * (l + s)
def submoduleInProof_77 (s l m : ℕ) : ℕ := submoduleInProof_26 m * (l - (2 * s + 1))
def submoduleInProof_99 (r s l m : ℕ) : ℕ := submoduleInProof_26 m * ((r - 1) * l - (s + 1) * r)
def submoduleMaxBeta_4 (s l m : ℕ) : ℕ := (m + 1) * totalDegreeNatDegree s l m
def submoduleMaxBeta_2 (q m : ℕ) : ℕ := 4 * q * (m + 1)
def submoduleMaxBeta (q s l m : ℕ) : ℕ := submoduleMaxBeta_2 q m * submoduleInProof_77 s l m
def submoduleMaxBeta_5 (q s l m κ : ℕ) : ℕ := submoduleMaxBeta q s l m + κ + 1
def submoduleMaxBeta_3 (d q s l m κ : ℕ) : ℕ → ℕ
  | 0 => submoduleInProof_77 s l m
  | j + 1 => (8 * d) ^ (j + 1) * submoduleMaxBeta_5 q s l m κ
def maxBeta (q r : ℕ) (τ : IhCases r → ℝ) : ℝ :=
  max (τ IhCases.polynomialMvPolynomial_4) (max (τ IhCases.valuationEqSubring) ((r * τ IhCases.beta + τ IhCases.sMemEval) / q))
def inlInProof_4 (d q r s l m κ : ℕ) (τ : IhCases r → ℝ) : ℕ → ℝ
  | 0 => d * ((submoduleMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submoduleInProof_99 r s l m * τ IhCases.beta)
  | j + 1 => (d * (submoduleMaxBeta q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), (submoduleMaxBeta_3 d q s l m κ (i + 1) : ℝ)) *
      maxBeta q r τ
def cardInProof (d q r s l m κ : ℕ) : ℕ :=
  100 * d * q * r ^ 4 * (submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 d q s l m κ (d + 1))

section SpacePtsConditionCondition
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def finrankIdentityDep (θ : WittVector p K) (e : ℕ) : Pt p (Fin 2) (idealMvPowerSeries K (depInProof 3 (m + 1))) :=
  ![aevalIdentity p (depInProof 3 (m + 1)) K 0,
    WittVector.map (C : K →+* idealMvPowerSeries K (depInProof 3 (m + 1))) θ * aevalIdentity p (depInProof 3 (m + 1)) K 0 +
      aevalIdentity p (depInProof 3 (m + 1)) K 1 ^ e * aevalIdentity p (depInProof 3 (m + 1)) K 2]

def submoduleInProof_85 (θ : WittVector p K) (e : ℕ) (g : ℝ) : Submodule K (idealMvPowerSeries K (depInProof 2 (m + 1))) :=
  ⨅ I : ProjectiveVarietiesCondition (depInProof 2 (m + 1)), (submoduleInProof_101 p K m (g - (e + m + 1) * asIdealEqP p 1 I)).comap
    ((ev K _ (finrankIdentityDep p K m θ e)).toLinearMap ∘ₗ D p K I)

def submoduleInProof_78 {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ) : Submodule K (idealMvPowerSeries K (depInProof 2 (m + 1))) :=
  submoduleDep p _ K 1 (2 * (T * (l + s))) ⊓
    ⨅ (v : Fin q) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), submoduleInProof_85 p K m (θ v) e (T * ((e - 1) * l - s * e))

def submoduleInProof_143 {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s δ : ℝ) : Submodule K (idealMvPowerSeries K (depInProof 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ submoduleInProof_78 p K m θ r l T s, ∃ A ∈ submoduleDep p _ K 1 δ, x = P * A}

end SpacePtsConditionCondition

def PrimeInfiniteCondition_2 (q s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (θ : Fin q → WittVector p K) (r : ℕ),
    Function.Injective (fun v => (θ v).coeff 0) → r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      grpOver p _ K h ∈ submoduleInProof_143 p K m θ r l (8 * (m + 1) ^ 2 : ℕ) s δ

def IhCasesCondition (q s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) : Prop := ∀ l, PrimeInfiniteCondition_2 q s l (memSupportIffCoeffSum l) (kf l)

section BirationalData
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

abbrev arithmeticInProof_34 : IhCases r × Fin d → ℕ := fun _ => m + 1

def evalWittVector_4 (ρ : Fin d → Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) :
    Pt p (Fin 5 × Fin d) (idealMvPowerSeries K (arithmeticInProof_34 d r m)) :=
  fun x => eval₂ (WittVector.map (C : K →+* idealMvPowerSeries K (arithmeticInProof_34 d r m))) (fun y => aevalIdentity p (arithmeticInProof_34 d r m) K (y, x.2)) (ρ x.2 x.1)

def submoduleInProof_225 (k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) (τ : IhCases r → ℝ)
    (γ : ℕ → ℝ) (g : ℕ → ℕ) : ℕ → Submodule K (idealMvPowerSeries K (arithmeticInProof_34 d r m)) :=
  null (κ := Fin 5 × Fin d) (φ := Unit) p K (m + 1) k (evalWittVector_4 p K d r m ρ) (fun x => τ x.1) γ
    fun j _ => (∏ i, grpOver p (arithmeticInProof_34 d r m) K (X (surjectiveIffValuation r j, i))) ^ g j

end BirationalData

structure LocalResolutionData (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d q : ℕ) where
  lead : Fin d → WittVector p K
  root : Fin d → Fin q → WittVector p K
  wittVector_61 : Fin d → Fin 3 → WittVector p K
  isUnitLead_2 : ∀ i, IsUnit (lead i)
  hInjectiveGtRoot : ∀ i, Function.Injective fun v => (root i v).coeff 0
  valuationEqOne_40 : ∀ i c, IsUnit (wittVector_61 i c)

def LocalResolutionData.natDegreeIdentity {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d q : ℕ} (L : LocalResolutionData p K d q) (i : Fin d) :
    MvPolynomial (Fin 2) (WittVector p K) :=
  C (L.lead i) * ∏ v, (X 1 - C (L.root i v) * X 0)

def LocalResolutionData.evalEqZero_4 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d q : ℕ} (L : LocalResolutionData p K d q) (r K' : ℕ)
    (i : Fin d) : Fin 5 → MvPolynomial (IhCases r) (WittVector p K) :=
  hNeBoundedDegree (WittVector p K) r K' (L.natDegreeIdentity i) (L.wittVector_61 i 0) (L.wittVector_61 i 1) (L.wittVector_61 i 2)

end Arithmetic.BinaryForms
