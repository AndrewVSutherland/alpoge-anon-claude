module
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.NoneSome
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings
public import P.ResidueConePoints.ProjectiveLinePoints.Matrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def rangeIoiInr {σ₀ σ₁ : Type} (n : ℕ) (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (j : σ₁)
    (lab : L ≃ₐ[ℚ] L) (A₀ : Finset (σ₀ ⊕ σ₁)) (t : ℝ) : ℝ :=
  t * ∑ τ' : L ≃ₐ[ℚ] L, rangeIoi_2 n (b (some (.inr j), τ')) +
    ∑ m ∈ Finset.range n, (∫ μ in Set.Ioi (0 : ℝ),
      ((b (none, lab) m μ : ℝ) - b (some (.inr j), lab) m μ) * min t μ / μ) +
    t * ∑ γ ∈ A₀, ∑ τ' : L ≃ₐ[ℚ] L, rangeIoi_2 n (b (some γ, τ'))

open Classical in
structure MatrixLabSubmoduleSomeData (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (n : ℕ) (T matrixInProof_20 isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B : ℝ) {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (lab : L ≃ₐ[ℚ] L)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (k : ℕ) (V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → 𝓞 L)
    (cN : Fin k → ℤ) (D : BinaryForms.Data w.W.M k) : Prop where
  hT : 100 ≤ T
  hn : ∀ P ∈ ω.S, n * Real.log P ≤ T
  hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ T
  hb : ∀ i, MeasurableCondition n (b i)
  hMatrixBound_4 : 100 ≤ matrixInProof_20
  hMatrixBound_2 : ∀ i m μ, (b i m μ : ℝ) ≤ matrixInProof_20
  he₁ : e₁ ≤ matrixInProof_20
  hMatrixLeR : matrixInProof_20 ^ 2 * T ^ 2 + 1 ≤ R
  hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < isLocalHomInProof_8
  realInProof_4 : ∀ P ∈ ω.S, isLocalHomInProof_8 ≤ (P : ℝ)
  hint : ∀ m μ, b (some (.inr j), lab) m μ ≤ b (none, lab) m μ ∧
    b (none, lab) (m + 1) μ ≤ b (some (.inr j), lab) m μ
  hk : 3 ≤ k
  hMatrixBound : ∀ m μ, (b (none, lab) m μ : ℝ) - b (some (.inr j), lab) m μ ≠ 0 → μ ≤ matrixInProof_20 ∧
    2 * μ / k ≤ (b (none, lab) m μ : ℝ) - b (some (.inr j), lab) m μ ∧
    (b (none, lab) m μ : ℝ) - b (some (.inr j), lab) m μ ≤ μ
  heq : ∀ τ', τ' ≠ lab → b (none, τ') = b (some (.inr j), τ')
  hV : ∀ α, Loc (V α)
  hω : w.subalgebraInProof ω
  hAlgebraMapLeT : w.algebraMapInProof ≤ T
  submoduleZMod_7 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n), w.ScCondition P n τ E V
  hτ : 0 ≤ τ
  hLe_10 : τ ≤ matrixInProof_981
  hCardBound_5 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * matrixInProof_981 ≤ 1 / 2
  hc : Function.Injective cN
  hneg : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1
  differentiableOnEqExp : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2
  hInjectiveGt : ω.EvalGtNcardCondition ε fun P => Function.Injective fun v => (cN v : ZMod P)
  hg : ∀ v, D.g v = toF (matrixInProof_31 ((cN v : ℤ) : 𝓞 L))
  hR : ∀ v, (D.R v : ℝ) ≤ R
  hfin : ∀ v, w.RangeStepCondition (D.z v)
  hD : ∀ v, w.heightImpl (D.z v) ≤ B
  hlab : ∀ v, ω.EvalGtNcardCondition ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
    w.ScCondition P n τ E V →
    dist (w.polynomialIdentity P (D.z v)) (w.derivationInProof.lNeCard P n b
      (submoduleZMod_3 E (none, lab) (some (.inr j), lab) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁
  hε : (k + 2) * ε ≤ 1 / 2
  hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ

end ZeroFreeHalfPlane.Field.QuantitativeImpl
