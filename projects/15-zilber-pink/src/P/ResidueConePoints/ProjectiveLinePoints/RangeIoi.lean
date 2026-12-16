module

public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.ResidueConePoints.ProfileSpans.LabSpanRange
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

def PrimesCardCondition_3 : Prop :=
  ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T →
    ∀ (a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0), (∀ α, MeasurableCondition sc.n (a α)) → (∀ α, g.LamCondition (a α)) →
      (∀ α m μ, a α m μ ≤ 1) →
    ∀ (matrixInProof_19 lo hi : ℝ), g.β ≤ matrixInProof_19 → matrixInProof_19 ≤ g.β * sc.T ^ 2 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 →
      hi / lo ≤ q₀ * (1 - 1 / sc.T) →
      (∀ m μ, a (some (.inr j)) m μ ≤ a none m μ ∧ a none (m + 1) μ ≤ a (some (.inr j)) m μ) →
      (∀ m μ, (a none m μ : ℝ) - a (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
        g.β / sc.T ^ 2 ≤ matrixInProof_19 * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ∧
        matrixInProof_19 * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ≤ μ) →
    ∀ (N : ℕ) [NeZero N] (carrierInProof_13 carrierInProof_14 : Type) [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
      (X : MixedSampleSpace → ZMod N) (T₀ : MixedSampleSpace → carrierInProof_13) (T₁ : MixedSampleSpace → carrierInProof_14),
      (Fintype.card carrierInProof_13 : ℝ) ≤ Real.exp sc.T → (Fintype.card carrierInProof_14 : ℝ) ≤ Real.exp sc.T →
      IsUniformLocal (fun ω => (X ω, T₀ ω, T₁ ω)) →
    ∀ (AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ) [∀ β, NeZero (AlgebraicNumbersImpl β)] (U : ∀ β, MixedSampleSpace → ZMod (AlgebraicNumbersImpl β)),
      (∀ β, IsUniformLocal (U β)) → (∀ a, IsDeterminedBy (U (.inl a)) T₀) → (∀ b, IsDeterminedBy (U (.inr b)) T₁) →
      (∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ AlgebraicNumbersImpl β ∧ (AlgebraicNumbersImpl β : ℝ) ≤ Real.exp sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal (fun ω β => E β ω) ∧
        ∀ β, eventProbability (fun ω => E β ω ≠ submoduleInProof_2 _ (lieLeNorm (U β)) ω) ≤ sc.τ / 4) →
      (AlgebraicNumbersImpl (.inr j) : ℝ) * sc.T ^ c ≤ N → (N : ℝ) ≤ Real.exp sc.T →
    ∀ (u u' : ℤ), u ≡ u' [ZMOD (q₀ : ℕ)] → Real.log (1 + |u|) ≤ sc.T → Real.log (1 + |u'|) ≤ sc.T →
    ∀ (V₀ V₀' : MixedSampleSpace → ℤ), Loc V₀ → Loc V₀' →
      eventProbability (fun ω => V₀ ω ≠ lieLeNorm X ω + u * lieLeNorm (U (.inr j)) ω) ≤ sc.τ / 4 →
      eventProbability (fun ω => V₀' ω ≠ lieLeNorm X ω + u' * lieLeNorm (U (.inr j)) ω) ≤ sc.τ / 4 →
    ∀ x x' : w.A.M.F,
      w.SubmoduleZModCondition sc a (fun α => α.elim V₀ fun β => lieLeNorm (U β)) x →
      w.SubmoduleZModCondition sc a (fun α => α.elim V₀' fun β => lieLeNorm (U β)) x' →
      dist ((w.A.pl q₀).isUnitIffEval (matrixInProof_19.toNNReal • x)) ((w.A.pl q₀).isUnitIffEval (matrixInProof_19.toNNReal • x')) ≤ g.β / sc.T

namespace PairMemDomUpperData
variable (w : PairMemDomUpperData) {σ : Type} [Fintype σ] [DecidableEq σ]

def subringInProof_7 (ω : TotalDegreeRegularCondition) (n : ℕ) (ε e τ : ℝ) (a : σ → ℕ → ℝ → ℝ≥0) (V : σ → MixedSampleSpace → ℤ) (x : w.A.M.F) : Prop :=
  ω.EvalGtNcardCondition ε fun P => ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), IsUniformLocal (fun ω α => E α ω) →
    (∀ α, eventProbability (fun ω => E α ω ≠ submoduleInProof_2 _ (V α) ω) ≤ τ) → dist (w.A.reduceFiltration P x) (w.lNeCard P n a E) ≤ e

end PairMemDomUpperData

def submoduleZMod_3 {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → MixedSampleSpace → ZMod m) (i j : σ) (s : ZMod m) :
    σ → MixedSampleSpace → ZMod m :=
  Function.update E i fun ω => E i ω + s * E j ω

def normFinrank_2 (p n : ℕ) [Fact p.Prime] {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ α, Cone.cardEqT p n (b α) (b α)

def coneInProof_15 (p n : ℕ) [Fact p.Prime] {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ α, Cone.eNNRealLeMetric p n (b α)

def rangeInProof_6 (p n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in ArithmeticProofFramework.PrimePowerModules.windowRange p, ((a m μ : ℝ) - c m μ)

def rangeIoi_9 (n : ℕ) {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, rangeIoi n (b α) (b α)

def rangeIoi_3 (n : ℕ) {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, rangeIoi_2 n (b α)

def rangeIoi_7 (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), ((a m μ : ℝ) - c m μ)

end ZeroFreeHalfPlane
