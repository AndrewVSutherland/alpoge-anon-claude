import P.AbcPolynomialMethod.GeneralPosition.TightDep
import P.NumberFieldHouses.IdealNormBounds.ConstantSizeC
import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT

namespace Arithmetic.E
open modularFormCard
def constantM (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))

def constantH (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2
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

end Arithmetic.E
