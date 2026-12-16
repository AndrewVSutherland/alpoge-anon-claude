import P.AbcPolynomialMethod.AllDegreesAbc.DerivativeConstant
import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldHeightOneSpectrum
import P.AbcPolynomialMethod.AllDegreesAbc.AllDegrees

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField modularFormCard
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

abbrev WittVectorSubfieldCarrier (p : ℕ) [Fact p.Prime] : Type := WittVector p (ResidueGeometry.PrimeFieldClosure p)

def normFinrank {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ := intLogHeight (Algebra.norm ℤ x) / Module.finrank ℚ F

def TotalDegreeCoeffCondition {F : Type} [Field F] [NumberField F] {ι : Type} (k Q : ℕ) (J : ℝ) (ρ : MvPolynomial ι (𝓞 F)) : Prop :=
  ρ.totalDegree ≤ k ∧ ∀ a, Q * varLocalHeight (ρ.coeff a) ≤ J

def submoduleSubfield_6 (p : ℕ) [Fact p.Prime] {ι κ : Type} (n k : ℕ) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) : ℕ → Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n) :=
  null (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k
    (fun i => eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ i)) τ γ
    fun j _ => grpOver p _ _ (X (u j)) ^ g j

def SubmoduleSubfieldSubfieldCondition (p : ℕ) [Fact p.Prime] {ι κ : Type} (n s k : ℕ) (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ submoduleSubfield_6 p n k ρ u g τ γ s, ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) z G = 0

section Calculus
variable (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k Q : ℕ) (J : ℝ)

def MvPolynomialEvalCondition_30 (ok : 𝓞 F → Prop) : Prop :=
  ∀ (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F),
    (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) → (∀ i, TotalDegreeCoeffCondition k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ ok (z (u j)) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (normFinrank (z (u j)) / J)) →
    M ≠ 0 → normFinrank M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittVectorSubfieldCarrier p), IsUnit (σ M) ∧ k < p ∧
      SubmoduleSubfieldSubfieldCondition p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ

def ArithmeticAllDegreesFormCondition_6 : Prop := MvPolynomialEvalCondition_30 F ι κ n s k Q J fun u => u ≠ 0

def HouseCondition : Prop := MvPolynomialEvalCondition_30 F ι κ n s k Q J fun u => ∀ φ : F →+* ℂ, house (u : F) ≤ 3 * ‖φ u‖

def NormFinrankPrimeCondition_2 : Prop :=
  ∀ (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ normFinrank (w j) ≤ J / 4 ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (normFinrank (w j) / J)) →
    M ≠ 0 → normFinrank M ≤ k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)),
      (∀ l, e l * Real.log q ≤ τ l * J ∧ Q * (varLocalHeight (y l) - e l * Real.log q) ≤ J) →
      (∀ i, TotalDegreeCoeffCondition k Q J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
      (∀ j < s, y (pl j) = w j) →
      ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittVectorSubfieldCarrier p), p ≠ q ∧ IsUnit (σ M) ∧ k < p ∧
        ∀ z : ι → WittVectorSubfieldCarrier p, (∀ l, (q : WittVectorSubfieldCarrier p) ^ e l * z l = σ (y l)) →
          SubmoduleSubfieldSubfieldCondition p n s k z (fun i => MvPolynomial.map σ (ρ i)) pl g τ γ
end Calculus

def NumberFieldCardCondition_28 (P : ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ], ℕ → ℕ → ℕ → ℕ → ℝ → Prop)
    (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (J : ℝ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k → sizeMvPolynomial (B k) F ≤ J → P F ι κ n s k (B k) J

def HouseConditionCondition (B : ℕ → ℕ) : Prop := NumberFieldCardCondition_28 (fun F _ _ ι κ _ _ => ArithmeticAllDegreesFormCondition_6 F ι κ) B
def HouseConditionCondition_2 (B : ℕ → ℕ) : Prop := NumberFieldCardCondition_28 (fun F _ _ ι κ _ _ => HouseCondition F ι κ) B
def ArithmeticAllDegreesFormCondition_89 (B : ℕ → ℕ) : Prop := NumberFieldCardCondition_28 (fun F _ _ ι κ _ _ => NormFinrankPrimeCondition_2 F ι κ) B

section Mirror
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → WittVectorSubfieldCarrier p)
def submoduleSubfield_13 : IhCases ι V → Submodule (ResidueGeometry.PrimeFieldClosure p) (DualSubmoduleDepCarrier p dep (ResidueGeometry.PrimeFieldClosure p) N)
  | .t z T θ => natDegreeEqPolynomial p dep _ N (submoduleDep_4 dep _ (y z) (valuationLtOne_2 T) (θ * N))
  | .c ω γ => natDegreeEqPolynomial p dep _ N (submoduleDep_6 p dep _ (fun l => (ω l : ℝ)) (γ * N))
def evalSubmoduleSubfield (x x' : submoduleInProof_6 (IhCases ι V)) : ℝ :=
  finrankInProof (x.eval (submoduleSubfield_13 p dep N y)) (x'.eval (submoduleSubfield_13 p dep N y)) /
    Module.finrank (ResidueGeometry.PrimeFieldClosure p) (DualSubmoduleDepCarrier p dep (ResidueGeometry.PrimeFieldClosure p) N)
end Mirror

section Machine
variable {F : Type} [Field F] [NumberField F] (T : FinDecDepRulesData)

structure AdmLogSmallMachineData (Q : ℕ) (J : ℝ) (q : ℕ) (M : 𝓞 F) (y : T.V → T.ι → 𝓞 F) (e : T.V → T.ι → ℕ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, e v l * Real.log q ≤ (T.τ l - 1 / T.k) * J ∧ Q * (varLocalHeight (y v l) - e v l * Real.log q) ≤ J
  small : ∀ v ∈ T.small, e v = 0
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  mvPolynomialIffValuation : ∀ r ∈ T.rules, ∀ f ∈ r.pl, y r.z f.ϖ ∣ M ∧ 2 * normFinrank (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J
  flat : logFinrank_4 T.n F ≤ J ∧ (∀ l, logFinrank_4 T.n F ≤ T.τ l * J) ∧ (∀ v l, RedBaseCondition T.n (y v l)) ∧
    ∀ v ∈ T.small, ∀ l, ∃ c : ℤ, y v l = c

variable (F) in
def NormFinrankPrimeCondition_3 (Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : 𝓞 F, M ≠ 0 → normFinrank M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmLogSmallMachineData T Q J q M y e → ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittVectorSubfieldCarrier p) (N : ℝ),
      p ≠ q ∧ IsUnit (σ M) ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      ∀ y' : T.V → T.ι → WittVectorSubfieldCarrier p,
        (∀ v l, (q : WittVectorSubfieldCarrier p) ^ e v l * y' v l = (WittVector.frobenius)^[T.n - T.dep l] (σ (y v l))) →
        E.RulesSumCondition T (evalSubmoduleSubfield p T.dep N y') (fun v l => normFinrank (y v l) / J) (1 / T.k)
end Machine

def RulesCondition (T : FinDecDepRulesData) : Prop := ∀ r ∈ T.rules, r.pl.length ≤ 1

def NumberFieldRulesConditionCondition (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : FinDecDepRulesData) (J : ℝ), T.ArithmeticBoundConditionCondition → RulesCondition T → (∀ l, T.τ l ≤ 1) →
    sizeMvPolynomial (B T.k) F ≤ J → NormFinrankPrimeCondition_3 F T (B T.k) J

def ConstantCConstantHCondition_2 : Prop := ∀ B : ℕ → ℕ, NumberFieldRulesConditionCondition B → ArithmeticAllDegreesFormCondition_89 (E.constantC B)
def ConstantHArithmeticCondition : Prop := ∀ B : ℕ → ℕ, ArithmeticAllDegreesFormCondition_89 B → HouseConditionCondition_2 (E.constantH B)
end Arithmetic.AllDegreesForm

namespace Arithmetic.AllDegreesForm
def arithmeticAllDegreesForm_9 (B : ℕ → ℕ) (k : ℕ) : ℕ := 100 * k ^ 2 * (B (8 * k ^ 2) + 1)
def ArithmeticAllDegreesFormCondition_63 : Prop := ∀ B : ℕ → ℕ, HouseConditionCondition_2 B → HouseConditionCondition (arithmeticAllDegreesForm_9 B)

theorem constantHConstantC_2 {B : ℕ → ℕ} (hM : NumberFieldRulesConditionCondition B) (h₁ : ConstantCConstantHCondition_2) (h₂ : ConstantHArithmeticCondition) (h₃ : ArithmeticAllDegreesFormCondition_63) :
    HouseConditionCondition (arithmeticAllDegreesForm_9 (E.constantH (E.constantC B))) := h₃ _ (h₂ _ (h₁ _ hM))
end Arithmetic.AllDegreesForm
