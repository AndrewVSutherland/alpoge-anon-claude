import P.AbcPolynomialMethod.GeneralPosition.TightDep
import P.AbcPolynomialMethod.PrimitiveElementConstants.MatrixIndepConditionFilterPrimesData

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 matrixInProof_7 UltrafilterTendstoAtTopRepData)

def DepSubmoduleCondition (X : matrixInProof_7) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) {V : Type}
    (𝒲 : List (submoduleInProof_6 (IhCases ι V) × submoduleInProof_6 (IhCases ι V))) (η : ℝ),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) → (∀ q ∈ 𝒲, q.1.ForAllDataInProof (IhCases.SubringLamCondition k) ∧ q.2.ForAllDataInProof (IhCases.SubringLamCondition k)) → 0 < η →
    ∃ (s : UltrafilterTendstoAtTopRepData) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p)
      (ζ : Ultralimits.BotStepLinesCases W n) (σ : ℝ) (E : matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)) (y : V → ι → ℤ),
      X p W n ζ (σ ^ 2) → ResidueGeometry.IsUniformLocal (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
      v₀ ≤ relDep s ζ E σ ∧ ∀ q ∈ 𝒲,
        |RealValuedLattice.rel (subInProof_4 s ζ E σ y q.1) (subInProof_4 s ζ E σ y q.2) - relDep s ζ E σ * comapInProof p dep (s.N * σ) y q.1 q.2|
          ≤ η * relDep s ζ E σ

def DepMatrixCondition_7 (X : matrixInProof_7) : Prop :=
  ∀ (R : UltrafilterFilterAtTopUniformOnData) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0), Nonempty ι →
    (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) → Nonempty (MatrixDepTightData dep X R τ)
def ArithmeticCondition_154 (X : matrixInProof_7) : Prop := (∀ R : UltrafilterFilterAtTopUniformOnData, 0 < R.n → Nonempty (PrimePowerModules.MatrixIndepConditionFilterPrimesData X R)) → DepMatrixCondition_7 X

def DepSubmoduleCondition_2 (X : matrixInProof_7) : Prop :=
  ∀ (R : UltrafilterFilterAtTopUniformOnData) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0) (W : MatrixDepTightData dep X R τ) (k : ℕ)
    {V : Type} (Y : V → ι → uniformOnInProof) (𝒲 : List (submoduleInProof_6 (IhCases ι V) × submoduleInProof_6 (IhCases ι V))) (η : ℝ),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l) → (∀ v, NatAbsMinCondition R τ (Y v)) →
    (∀ q ∈ 𝒲, q.1.ForAllDataInProof (IhCases.SubringLamCondition k) ∧ q.2.ForAllDataInProof (IhCases.SubringLamCondition k)) → 0 < η →
    ∃ s : UltrafilterTendstoAtTopRepData, ∀ᶠ p in R.filterPrimes, ∃ ℓ > 0, ∀ q ∈ 𝒲,
      |RealValuedLattice.rel (W.eval s Y q.1) (W.eval s Y q.2) - ℓ * comapInProof (p.2 : ℕ) dep (s.N * W.σ p) (fun v l => Y v l p.1) q.1 q.2|
        ≤ η * ℓ
def ArithmeticCondition_145 (X : matrixInProof_7) : Prop := DepSubmoduleCondition X → DepSubmoduleCondition_2 X

def toNatInProof_3 {ι V : Type} (Y : V → ι → uniformOnInProof) (z : V) (ϖ : ι) : ℕ → ℕ := fun i => (Y z ϖ i).toNat

def DepSmallCondition (X : matrixInProof_7) : Prop :=
  ∀ (R : UltrafilterFilterAtTopUniformOnData) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0) (W : MatrixDepTightData dep X R τ) (s : UltrafilterTendstoAtTopRepData)
    (k : ℕ) {V : Type} (Y : V → ι → uniformOnInProof) (o : V) (small : Set V) (r : SubmoduleAtomRulesData ι V),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) →
    (∀ v, NatAbsMinCondition R τ (Y v)) → Y o = 0 → (∀ v ∈ small, LogMaxCondition R (Y v)) →
    r.S.ForAllDataInProof (IhCases.SubringLamCondition k) → (r.K o).ForAllDataInProof (fun a => a.SubringLamCondition k ∧ a.subalgebraInProof small) →
    (∀ l, r.ω l = τ l ∨ r.ω l = 0 ∧ Y r.z l = 0) →
    (∀ f ∈ r.pl, dep f.ϖ = 1 ∧ 0 ≤ f.g ∧ (∀ i, 0 < Y r.z f.ϖ i) ∧ (valuationSubringInProof.fin (toNatInProof_3 Y r.z f.ϖ)).SubringLamCondition R ∧
      0 < (valuationSubringInProof.fin (toNatInProof_3 Y r.z f.ϖ)).depth R ∧ 2 * (valuationSubringInProof.fin (toNatInProof_3 Y r.z f.ϖ)).depth R < τ f.ϖ) →
    r.pl.Pairwise (fun f f' => (valuationSubringInProof.fin (toNatInProof_3 Y r.z f.ϖ)).LinearIndependentCondition_2 R (.fin (toNatInProof_3 Y r.z f'.ϖ))) →
    ((r.pl.map fun f => (valuationSubringInProof.fin (toNatInProof_3 Y r.z f.ϖ)).depth R * f.g).sum - r.γ) *
        RealValuedLattice.rel (W.eval s Y r.S) (W.eval s Y (r.K o)) ≤
      (r.pl.map fun f => (valuationSubringInProof.fin (toNatInProof_3 Y r.z f.ϖ)).depth R * f.g *
        (RealValuedLattice.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          RealValuedLattice.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))).sum

def PrimeValCondition (T : FinDecDepRulesData) (J : ℝ) (y : T.V → T.ι → ℤ) (M : ℤ) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
    T.RulesSumCondition_2 p N y fun v l => intLogHeight (y v l) / J
def ValCondition_31 (T : FinDecDepRulesData) : Prop :=
  ∀ (J : ℕ → ℝ) (y : ℕ → T.V → T.ι → ℤ) (M : ℕ → ℤ),
    (∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i) ∧ M i ≠ 0 ∧ intLogHeight (M i) ≤ T.k * J i) → ∃ i, PrimeValCondition T (J i) (y i) (M i)

def ValConditionCondition_2 (X : matrixInProof_7) : Prop := DepMatrixCondition_7 X → DepSubmoduleCondition_2 X → DepSmallCondition X → ∀ T : FinDecDepRulesData, T.ArithmeticBoundConditionCondition → ValCondition_31 T

end Arithmetic.G
