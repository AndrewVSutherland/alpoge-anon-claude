module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.RpowNonnegHouse
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.ResidueConePoints.ProjectiveLinePoints.RangeIoi
public import P.IntegralSubmoduleSystems.IntegralModelReduction.RelGrpOver

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PairMemDomUpperData
variable (w : PairMemDomUpperData L)

def subringInProof_7 {ν : Type} [Fintype ν] (ω : TotalDegreeRegularCondition) (n : ℕ) (ε e τ : ℝ) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (V : ν → MixedSampleSpace → 𝓞 L) (x : w.W.M.F) : Prop :=
  ω.EvalGtNcardCondition ε fun P => ∀ E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n), w.ScCondition P n τ E V →
    dist (w.polynomialIdentity P x) (w.derivationInProof.lNeCard P n a E) ≤ e

end PairMemDomUpperData

structure NeZeroAlgebraicNumbersNoneData (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (c : ℕ) (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] (carrierInProof_13 carrierInProof_14 : Type) [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
    (N : ℕ) [NeZero N] (AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)] where
  j : σ₁
  τ : L ≃ₐ[ℚ] L
  card : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ sc.T
  a : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0
  of_applyInProof : ∀ i, MeasurableCondition sc.n (a i)
  lamCondition : ∀ i, g.LamCondition (a i)
  le_one : ∀ i m μ, a i m μ ≤ 1
  matrixInProof_19 : ℝ
  hMatrixBound_3 : g.β ≤ matrixInProof_19
  hMatrixLePow : matrixInProof_19 ≤ g.β * sc.T ^ 2
  int : ∀ m μ, a (some (.inr j), τ) m μ ≤ a (none, τ) m μ ∧ a (none, τ) (m + 1) μ ≤ a (some (.inr j), τ) m μ
  completionIdentity : ∀ m μ, (a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ ≠ 0 →
    g.β / sc.T ^ 2 ≤ matrixInProof_19 * ((a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ) ∧
    matrixInProof_19 * ((a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ) ≤ μ
  eq : ∀ τ', τ' ≠ τ → a (none, τ') = a (some (.inr j), τ')
  X : MixedSampleSpace → expIdentity w.D N
  T₀ : MixedSampleSpace → carrierInProof_13
  T₁ : MixedSampleSpace → carrierInProof_14
  hCardLeExp : (Fintype.card carrierInProof_13 : ℝ) ≤ Real.exp sc.T
  hCardLeExp_2 : (Fintype.card carrierInProof_14 : ℝ) ≤ Real.exp sc.T
  valuationIdentity_2 : IsUniformLocal fun o => (X o, T₀ o, T₁ o)
  U : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)
  noneInProof : ∀ γ, IsUniformLocal (U γ)
  inlInProof_10 : ∀ a, IsDeterminedBy (U (.inl a)) T₀
  inrInProof_3 : ∀ b, IsDeterminedBy (U (.inr b)) T₁
  hPowLeAlgebraicNumbers : ∀ γ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ AlgebraicNumbersImpl γ ∧ (Fintype.card w.D : ℝ) * Real.log (AlgebraicNumbersImpl γ) ≤ sc.T
  submoduleZMod_29 : ∀ P ∈ sc.ω.S, ∃ E : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
    w.ScCondition P sc.n (sc.τ / 4) E (fun γ => w.submoduleInProof_5 1 (U γ))
  hAlgebraicNumbersLeCard : (AlgebraicNumbersImpl (.inr j) : ℝ) * sc.T ^ c ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T

namespace NeZeroAlgebraicNumbersNoneData
variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
  {N : ℕ} [NeZero N] {AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
  (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl)

def V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → 𝓞 L := fun α => α.elim (w.submoduleInProof_5 1 divisorsImage.X) fun γ => w.submoduleInProof_5 1 (divisorsImage.U γ)

def b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i m μ => divisorsImage.matrixInProof_19.toNNReal * divisorsImage.a i m μ

def AddMonoidAlgebraCondition (lo hi : ℝ) : Prop :=
  ∀ m μ, (divisorsImage.a (none, divisorsImage.τ) m μ : ℝ) - divisorsImage.a (some (.inr divisorsImage.j), divisorsImage.τ) m μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi

end NeZeroAlgebraicNumbersNoneData

def PrimesCardCondition_3 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), w.RpowNonnegCondition c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (carrierInProof_13 carrierInProof_14 : Type) [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
      (N : ℕ) [NeZero N] (AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl)
      (p : valuationSubringInProof L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (lo hi : ℝ), g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 → hi / lo ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      divisorsImage.AddMonoidAlgebraCondition lo hi →
    ∀ (u u' : 𝓞 L), p.1.ι (divisorsImage.τ • u) = 0 → p.1.ι (divisorsImage.τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : MixedSampleSpace → 𝓞 L), Loc V₀ → Loc V₀' →
      eventProbability (fun o => V₀ o ≠ w.submoduleInProof_5 1 divisorsImage.X o + u * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o) ≤ sc.τ / 4 →
      eventProbability (fun o => V₀' o ≠ w.submoduleInProof_5 1 divisorsImage.X o + u' * w.submoduleInProof_5 1 (divisorsImage.U (.inr divisorsImage.j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.SubmoduleZModCondition sc divisorsImage.a (fun α => α.elim V₀ fun γ => w.submoduleInProof_5 1 (divisorsImage.U γ)) x →
      w.SubmoduleZModCondition sc divisorsImage.a (fun α => α.elim V₀' fun γ => w.submoduleInProof_5 1 (divisorsImage.U γ)) x' →
      dist ((w.surjectiveIffValuation p).isUnitIffEval (divisorsImage.matrixInProof_19.toNNReal • x)) ((w.surjectiveIffValuation p).isUnitIffEval (divisorsImage.matrixInProof_19.toNNReal • x')) ≤ g.β / sc.T

end ZeroFreeHalfPlane.Field.QuantitativeImpl
