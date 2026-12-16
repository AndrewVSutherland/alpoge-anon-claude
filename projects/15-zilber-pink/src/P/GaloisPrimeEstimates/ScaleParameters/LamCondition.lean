module
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ChebyshevIntegrals.RegularizedInv

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

def TendstoFinsetSumCondition.LamCondition (g : TendstoFinsetSumCondition) (a : ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ m, ∀ i < g.K, ∀ μ ∈ g.tendstoGtElimDistinct i, ∀ μ' ∈ g.tendstoGtElimDistinct i, a m μ = a m μ') ∧
    ∀ m μ, (∀ i < g.K, μ ∉ g.tendstoGtElimDistinct i) → a m μ = 0

def DepTauCardDepData.mvPolynomialInProof_4 {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) (hi s : ℝ) (P : ℕ) : ℝ :=
  ∑ i ∈ (Finset.range g.K).filter (fun i : ℕ => 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η)),
    g.η * S.φ i * min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s

def AlgebraMapLamCondition : Prop :=
  ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (T : ℝ), 2 ≤ T → ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ) (ω : TotalDegreeRegularCondition) (q : ℕ) [NeZero q],
    (n : ℝ) ≤ T → j ≤ n → T ^ c ≤ lam → 0.96 * lam < lo → lo < hi → hi < 1.09 * lam →
    ω.LowStepFtopData (lam ^ c) Y → ω.ValFrameCondition Y₀ (T ^ c)⁻¹ → Real.log Y ≤ T → lam ^ c ≤ ω.Λ → Y ^ n * lam ^ c ≤ q →
    (q : ℝ) ≤ Real.exp T →
    Nonempty (w.NeZeroSubmoduleZModDigitsData ω q n (elimEqMatrix j (Set.Ioc lo hi)) (T ^ c) (lam * T ^ c) T⁻¹ (T ^ 4)⁻¹ T⁻¹)

def NeZeroMeasurableConditionCondition : Prop :=
  ∀ c₁ : ℕ, ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), SubringOrderExponentTestData c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], MeasurableCondition sc.n a → g.LamCondition a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.NeZeroSubmoduleZModDigitsData sc.ω q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

def CardBelowCondition : Prop :=
  ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → DepTauCardDepData g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).BelowInProof (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (q α) (S α).of_applyInProof) (R D ε : ℝ), w.GenusTailGtCondition J R D ε → 1 ≤ R → R ≤ sc.G → D ≤ sc.G → 0 ≤ ε → ε ≤ 1 →
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, sc.T ^ c ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (Ps : Finset Nat.Primes), (∀ P ∈ Ps, (P : ℝ) ≤ sc.T) →
    ∀ (s : σ → Nat.Primes → ℝ) (valuationSubringInProof_6 : Nat.Primes → ℝ),
      (∀ α P, s α P = 0 ∨ g.β / sc.T ≤ s α P ∧ s α P ≤ g.β * sc.T) → (∀ α P, s α P ≤ valuationSubringInProof_6 P) → (∀ P, 0 ≤ valuationSubringInProof_6 P) →
    ∀ (N : ℕ), sc.T ^ c ≤ N → (N : ℝ) ≤ g.β →
    ∀ (v : σ → ℕ) [∀ α, NeZero (v α)], (∀ α, Real.log (v α) ≤ z) →
    ∀ (X : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1)) (Rx : ∀ k : σ × Fin N, MixedSampleSpace → Fin (v k.1)),
      IsUniformLocal (fun ω k => (X k ω, Rx k ω)) →
    ∀ ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition w.A, ν.supp = Ps →
      (∀ P ∈ Ps, ν.n P = (w.A.pl P).isUnitIffEval (boxSum Finset.univ fun k : σ × Fin N =>
        (s k.1 P).toNNReal • entropyFiltration w.A.toGaussianGeometry
          (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1, Rx k ω)))) →
    ∃ y : w.A.M.F, IsRat w.d y ((N * R * sc.T) ^ c) (N * D + (N * R * sc.T) ^ c) ∧
      dist y (w.spanUniv_2 (fun k : σ × Fin N => J k.1) X) ≤ 2 * (ε + 1 / sc.T) * Real.sqrt (Fintype.card σ * N) ∧
      w.d.suppLog ν y ≤ N * (D - ∑ P ∈ Ps, Real.log P * ∑ α, ((S α).mvPolynomialInProof_4 (hi α) (s α P) P - g.β / sc.T -
          100 * ε * valuationSubringInProof_6 P * Real.sqrt z)) + (N * R * sc.T * Real.log (g.β * sc.G)) ^ c

def PrimesCardCondition : Prop :=
  ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T →
    ∀ (S : Option (σ₀ ⊕ σ₁) → DepTauCardDepData g), (∀ α i, (S α).φ i = 1) → (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (l L : ℕ), (∀ i, l ≤ i → i < l + L → (S none).f i = (S (some (.inr j))).f i + 1) →
      (∀ i, (i < l ∨ l + L ≤ i) → (S none).f i = (S (some (.inr j))).f i) →
      Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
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
      w.SubmoduleZModCondition sc (fun α => (S α).of_applyInProof) (fun α => α.elim V₀ fun β => lieLeNorm (U β)) x →
      w.SubmoduleZModCondition sc (fun α => (S α).of_applyInProof) (fun α => α.elim V₀' fun β => lieLeNorm (U β)) x' →
      dist ((w.A.pl q₀).isUnitIffEval (g.β.toNNReal • x)) ((w.A.pl q₀).isUnitIffEval (g.β.toNNReal • x')) ≤ g.β / sc.T

def AlgebraMapLogCondition : Prop :=
  ∃ c c' : ℕ, 1 ≤ c ∧ ∀ (w : PairMemDomUpperData) (m : ℕ) (ℓ : ℝ) (sc sc₁ : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (L : ℕ),
    c' ≤ m → 2 ≤ ℓ → sc.n = 2 * m → sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ →
    sc₁.G = sc.G → sc₁.lo = sc.lo → sc₁.Y = sc.Y → sc.Y ≤ 4 * sc.lo → ParWidthFactorialBoundTestData c' sc g →
    Real.log sc.Y ≤ ℓ → ℓ ≤ m → ℓ ^ c ≤ m → g.η ≤ ((m : ℝ) ^ c')⁻¹ →
    let vr := Real.exp (L * g.η)
    let j₀ := g.β * vr
    let wd := j₀ * (m : ℝ) ^ c
    let M := m * wd
    let a := (m : ℝ) ^ 2 * wd
    (m : ℝ) ^ c' ≤ vr → 4 * a ≤ g.β * Real.exp (g.K * g.η) → (m : ℝ) ^ c' ≤ sc.T →
    ∃ (k : ℕ) (r : Fin k → ℝ) (finiteTypeEqSpec : Fin k → TowerConstantsImpl g L) (iA tA : Fin k → ℕ) (F : Fin k → ℝ → ℝ) (infinitePlaceInProof : ℝ),
      0 < k ∧ (k : ℝ) ≤ (m : ℝ) ^ c' ∧ (m : ℝ) / ℓ ^ c ≤ infinitePlaceInProof ∧ infinitePlaceInProof ≤ m ∧
      (∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2 ∧ (finiteTypeEqSpec α).n ≤ 2 * m ∧ L ≤ iA α ∧ iA α ≤ tA α ∧ tA α ≤ g.K) ∧
      (∀ α, r α * a = g.β * Real.exp (tA α * g.η)) ∧
      (∀ α i, iA α ≤ i → i < tA α → (finiteTypeEqSpec α).finiteTypeEqSpec i = 1) ∧ (∀ α i, tA α ≤ i → (finiteTypeEqSpec α).finiteTypeEqSpec i = 0) ∧
      (∀ α, M / c ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) ≤ c * M) ∧
      (∀ α, Measurable (F α)) ∧
      (∀ α μ, j₀ ≤ μ → 0 ≤ F α μ ∧ F α μ ≤ min (m : ℝ) (c * M / μ)) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → F α μ' ≤ F α μ + 10) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → μ * F α μ ≤ μ' * F α μ') ∧
      (∀ α μ, j₀ ≤ μ → μ ≤ r α * a → F α μ ≤ (finiteTypeEqSpec α).rangeIndicator μ) ∧
      (∀ μ, 2 * j₀ ≤ μ →
        (∑ α, r α) * infinitePlaceInProof * regularizedInv (μ / wd) - k * ℓ ^ c ≤ ∑ α, r α * F α (r α * μ) ∧
        ∑ α, r α * (finiteTypeEqSpec α).rangeIndicator (r α * μ) ≤ (∑ α, r α) * infinitePlaceInProof * regularizedInv (μ / wd) + k * ℓ ^ c) ∧
      ∑ α, r α * (finiteTypeEqSpec α).n ≤ 4 * (∑ α, r α) * infinitePlaceInProof + k * ℓ ^ c ∧
      ∀ (powIdentityMembership : ℕ) [NeZero powIdentityMembership] (algebraMapIffMul : ℕ → ℕ),
        sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ powIdentityMembership → Real.log powIdentityMembership ≤ m * ℓ ^ 2 →
        (∀ α, sc.Y * (g.β * sc.T) ^ c' ≤ algebraMapIffMul (finiteTypeEqSpec α).n + 1 ∧ algebraMapIffMul (finiteTypeEqSpec α).n + 1 ≤ powIdentityMembership ∧
          Real.exp (ℓ ^ c) ≤ algebraMapIffMul (finiteTypeEqSpec α).n + 1) →
        ∀ (adjoinMembership_3 : ∀ α, w.AtTopMeasureCondition sc₁ (algebraMapIffMul (finiteTypeEqSpec α).n + 1) (g.icoIndicator (iA α) (tA α)))
          (JB : ∀ α, w.AtTopMeasureCondition sc powIdentityMembership ((finiteTypeEqSpec α).rangeCardBound (iA α))),
          w.GenusTailGtCondition adjoinMembership_3 ((m : ℝ) ^ c') (∑ α, r α * a * Real.log (algebraMapIffMul (finiteTypeEqSpec α).n + 1) + k * a * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹ ∧
          w.GenusTailGtCondition JB ((m : ℝ) ^ c') (k * m * M * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹

def LamCondition_6 : Prop :=
  Nonempty PairMemDomUpperData → NeZeroMeasurableConditionCondition → AlgebraMapLogCondition → CardBelowCondition → PrimesCardCondition →
    ∀ δ : ℝ, δ < 1 / 2 → AtTopIicCondition_2 δ

end ZeroFreeHalfPlane
