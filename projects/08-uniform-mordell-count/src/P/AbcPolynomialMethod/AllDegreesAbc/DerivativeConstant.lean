import P.AbcPolynomialMethod.GeneralPosition.TightDep
import P.NumberFieldHouses.IdealNormBounds.ConstantSizeC
import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT

namespace Arithmetic.E
open modularFormCard
def auxiliaryConstant (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)
def constantM (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))
def constantC (F : ℕ → ℕ) (k : ℕ) : ℕ := (F (ConstantTuple.constantSizeC k) + 1) * ConstantTuple.constantSizeC k
def constantH (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2
def derivativeConstant (D P : ℕ → ℕ) : ℕ → ℕ := constantH (constantC (constantM D P))
end Arithmetic.E

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits MvPolynomial modularFormCard
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)

structure AdmLogSmallRulesData (T : FinDecDepRulesData) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, e v l * Real.log q ≤ (T.τ l - 1 / T.k) * J ∧ Q * (intLogHeight (y v l) - e v l * Real.log q) ≤ J
  small : ∀ v ∈ T.small, e v = 0
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  mvPolynomialIffValuation : ∀ r ∈ T.rules, (∀ f ∈ r.pl, 0 < y r.z f.ϖ ∧ ¬ (q : ℤ) ∣ y r.z f.ϖ ∧
          2 * intLogHeight (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J) ∧
    r.pl.Pairwise fun f f' => IsCoprime (y r.z f.ϖ) (y r.z f'.ϖ)
def ZMODCondition {α : Type} (q : ℕ) (m : ℤ) (y : α → ℤ) (e : α → ℕ) (y' : α → ℤ) : Prop :=
  ∀ l, (q : ℤ) ^ e l * y' l ≡ y l [ZMOD m]

def PrimeZMODConditionCondition (T : FinDecDepRulesData) (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ M : ℤ, M ≠ 0 → intLogHeight M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmLogSmallRulesData T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ q * M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      ∀ y', (∀ v, ZMODCondition q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) → T.RulesSumCondition_2 p N y' fun v l => intLogHeight (y v l) / J
def ArithmeticCondition_649 (F : ℕ → ℕ) : Prop := ∀ T : FinDecDepRulesData, T.ArithmeticBoundConditionCondition → (∀ l, T.τ l ≤ 1) → PrimeZMODConditionCondition T (F T.k) (F T.k)

def DepCardCondition_2 (F : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : UltrafilterTendstoAtTopRepData, s.A ≤ F k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (ζ : BotStepLinesCases W n) (σ : ℝ)
      (E : G.matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      PrimePowerModules.ValuationSubringMvPolynomial ζ (σ ^ 2) → ResidueGeometry.IsUniformLocal (fun ω α => E α ω) → F k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ F k * G.relDep s ζ E σ ∧ ∀ x x' : submoduleInProof_6 (IhCases ι V), x.ForAllDataInProof (IhCases.SubringLamCondition k) → x'.ForAllDataInProof (IhCases.SubringLamCondition k) →
        PrimePowerModules.WittCellGeometry.subalgebraMvPolynomial_2 x + PrimePowerModules.WittCellGeometry.subalgebraMvPolynomial_2 x' ≤ k →
        |RealValuedLattice.rel (G.subInProof_4 s ζ E σ y x) (G.subInProof_4 s ζ E σ y x') - G.relDep s ζ E σ * comapInProof p dep (s.N * σ) y x x'| ≤
          1 / k * G.relDep s ζ E σ

def ComputableMonotoneCondition_3 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ DepCardCondition_2 F

def RulesSumCondition (T : FinDecDepRulesData) (len : submoduleInProof_6 (IhCases T.ι T.V) → submoduleInProof_6 (IhCases T.ι T.V) → ℝ) (dp : T.V → T.ι → ℝ) (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e

def PrimeNeZeroCondition_75 (T : FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → intLogHeight M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmLogSmallRulesData T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : ResidueGeometry.ResidueGaussianGeometry p) (ζ : BotStepLinesCases W T.n) (σ : ℝ)
      (E : G.matrixInProof_2 T.dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ PrimePowerModules.ValuationSubringMvPolynomial ζ (σ ^ 2) ∧
      ResidueGeometry.IsUniformLocal (fun ω α => E α ω) ∧ m ≤ σ ∧ σ ^ 3 ≤ p ∧
      ∀ y', (∀ v, ZMODCondition q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
        RulesSumCondition T (fun x x' => RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' x) (G.subInProof_4 s ζ E σ y' x')) (fun v l => intLogHeight (y v l) / J) (1 / m)
def ConstantMCondition (F : ℕ → ℕ) : Prop := ∀ (T : FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (m : ℕ), T.ArithmeticBoundConditionCondition →
  (∀ l, T.τ l ≤ 1) → T.k ≤ m →
  s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N → ∀ J : ℝ, F m ≤ J → PrimeNeZeroCondition_75 T s m (F m) J
def ConstantMConditionConstantMCondition : Prop := ∀ D P : ℕ → ℕ, DepCardCondition_2 D → ConstantMCondition P → ArithmeticCondition_649 (constantM D P)

def PairwiseIsCoprimeCondition (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ intLogHeight (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f')) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (intLogHeight (w j f) / J)) →
    M ≠ 0 → intLogHeight M ≤ k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ),
      (∀ l, e l * Real.log q ≤ τ l * J ∧ Q * (intLogHeight (y l) - e l * Real.log q) ≤ J) →
      (∀ i, CharZeroCondition k Q J (ρ i) ∧ aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ i) = 0) →
      (∀ j < s, ∀ f, y (pl j f) = w j f) →
      ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ q * M ∧ k < p ∧
        ∀ z, ZMODCondition q ((p : ℤ) ^ n) y e z → ConstantTuple.NullSubfieldCondition n s k p z ρ (fun j f => X (pl j f)) g τ γ
def CardComputableCondition (F : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → PairwiseIsCoprimeCondition ι κ φ n s k (F k) (F k)
def ComputableConstantCCondition : Prop := ∃ F : ℕ → ℕ, Computable F ∧ CardCondition_5 F
def ConstantCConstantHCondition : Prop := ∀ F : ℕ → ℕ, ArithmeticCondition_649 F → CardComputableCondition (constantC F)
def ConstantHAbcStatementCondition : Prop := ∀ F : ℕ → ℕ, CardComputableCondition F → CardCondition_5 (constantH F)
def AbcStatementTowerCondition_2 : Prop := ∀ n A : ℕ, AbcStatement.RelativeInequalityAt 1 (1 / (n + 1)) A → AbcStatement.NaturalInequalityAt (1 / (n + 1)) (3 ^ A : ℕ)

theorem derivativeConstantInProof {D P : ℕ → ℕ} (hD : DepCardCondition_2 D) (hP : ConstantMCondition P) (h₁ : ConstantMConditionConstantMCondition) (h₂ : ConstantCConstantHCondition) (h₃ : ConstantHAbcStatementCondition) :
    CardCondition_5 (derivativeConstant D P) := h₃ _ (h₂ _ (h₁ D P hD hP))

def BlockSizeComputableCondition : Prop := ∀ (blockSizeImpl : ℕ → ℕ) (cF : ℕ → ℕ → ℕ), Computable blockSizeImpl → Computable₂ cF → BlockSizeCardCondition blockSizeImpl → NumberFieldLmulCharpolyCondition cF →
  CardPrimeCondition → MaxCandidateOrderCondition → ComputableCondition_25 → ComputableConstantCCondition → AbcStatement.ComputableRelativeAbc
def AbcStatementComputableRelativeAbc : Prop := AbcStatement.ComputableRelativeAbc → AbcStatement.ComputableNaturalAbc
def ComputableAuxiliaryConstantCondition : Prop := Computable auxiliaryConstant ∧ ∀ D P : ℕ → ℕ, Computable D → Computable P → Computable (derivativeConstant D P)
theorem abcStatementComputableRelativeAbc (h : AbcStatement.ComputableRelativeAbc) : AbcStatement.ComputableRelativeAbcFixedExponent :=
  let ⟨A, hA, h⟩ := h
  ⟨_, fun d => A d 0, hA.comp Computable.id (Computable.const 0), fun d => h d 0⟩

end Arithmetic.E
