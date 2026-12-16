module

public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.GaloisReductionEstimates.CoordinateRenamings.ValuationSubringDistCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

structure SubmoduleSubmoduleConditionCondition (c : ℕ) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (S z : ℝ) : Prop where
  logBound : ParWidthFactorialBoundTestData c sc g
  hOneLeZ : 100 ≤ z
  mulLeDim : z ≤ S
  hPowBound_19 : S ^ c ≤ sc.T
  addBound_6 : (sc.n : ℝ) ≤ z
  hLogLeT : sc.n * Real.log sc.Y ≤ z
  monotoneLe_2 : (g.K : ℝ) ≤ S
  expBound_4 : Real.exp (g.K * g.η) ≤ 2
  hLe_3 : g.η ≤ (z ^ 3)⁻¹
  hPowBound_5 : (g.β * sc.T) ^ c ≤ sc.G

def rangeIoi_8 (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ)

def expInProof_25 (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) : ℝ := sc.n * g.β * Real.exp (g.K * g.η)

def _root_.ZeroFreeHalfPlane.DepTauCardDepData.rangeExp_2 {g : TendstoFinsetSumCondition} (s : DepTauCardDepData g) : ℝ :=
  ∑ i ∈ Finset.range g.K, g.η * s.φ i * (s.f i * (g.β * Real.exp (i * g.η)))

structure Frame {σ : Type} [Fintype σ] (c : ℕ) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (S z : ℝ) (N : ℕ)
    (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ) : Prop where
  card_le : (Fintype.card σ : ℝ) ≤ S
  posCardLe : S ^ 20 ≤ N
  expBound_3 : (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ)
  tiles : ∀ α, g.LamCondition (a α)
  oneBound_36 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α
  hCardBound : ∀ α, Real.log (q α) ≤ z
  hDvd : ∀ α, Ω α ∣ q α
  hPowBound_42 : ∀ α, sc.T ^ c * Ω α ≤ q α
  hMulLeExp_2 : ∀ α, (q α : ℝ) ≤ 2 * sc.T ^ c * Ω α

def univFilter_6 {σ : Type} [DecidableEq σ] {m : ℕ} (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ) (α : σ) : ℕ :=
  ∏ j ∈ Finset.univ.filter (fun j => α ∈ A j), (Q j : ℕ)

variable (w : PairMemDomUpperData)

def _root_.ZeroFreeHalfPlane.PairMemDomUpperData.rootInProof_3 (P : Nat.Primes) (y z : w.A.M.F) : ℝ := (w.A.pl P).b y ((w.A.pl P).isUnitIffEval z)

variable {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

def _root_.ZeroFreeHalfPlane.PairMemDomUpperData.spanUniv_7 (N : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α))
    (X : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1)) : w.A.M.F :=
  w.spanUniv_2 (fun k : σ × Fin N => J k.1) X

def _root_.ZeroFreeHalfPlane.PairMemDomUpperData.fderivBound (N : ℕ) (t : ℝ) (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ)
    (X : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1)) : w.A.M.F :=
  boxSum (Finset.univ.filter fun k : σ × Fin N => k.1 ∈ A) fun k =>
    t.toNNReal • entropyFiltration w.A.toGaussianGeometry (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))

def submoduleZMod_41 {σ : Type} [DecidableEq σ] {N : ℕ} {q q' submoduleInProof_35 : σ → ℕ} (ch : Finset σ)
    (X₁ : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1)) (E : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (submoduleInProof_35 k.1))
    (X' : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q' k.1)) : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1) :=
  fun k ω => if k.1 ∈ ch then X₁ k ω + ((E k ω).val : ZMod (q k.1)) + ((submoduleInProof_35 k.1 * (X' k ω).val : ℕ) : ZMod (q k.1))
    else X₁ k ω

def _root_.ZeroFreeHalfPlane.PairMemDomUpperData.spanUniv_15 {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q submoduleInProof_35 : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (submoduleInProof_35 α)] (ch : Finset σ) (X₁ : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1))
    (E : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (submoduleInProof_35 k.1)) : w.A.M.F :=
  boxSum (Finset.univ.filter fun k : σ × Fin N => k.1 ∈ ch) fun k =>
    entropyFiltration w.A.toGaussianGeometry (pairVariables (X₁ k) (E k))

end ArtinLSeries
