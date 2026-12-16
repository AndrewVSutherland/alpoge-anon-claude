module
public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen
public import P.GaloisPrimeEstimates.TelescopingSums.IsGaloisExp
public import P.GaloisPrimeEstimates.PrimeDigitElements.Small

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ArtinLSeries.ResidueInvariance
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure LabLogPosExpSizeLeData (g : TendstoFinsetSumCondition) (n R : ℕ) (lab : ℕ → (L ≃ₐ[ℚ] L)) (ϑ : ℝ) where
  S : ℕ → (L ≃ₐ[ℚ] L) → DepTauCardDepData g
  l : ℕ → ℕ
  Lw : ℕ → ℕ
  commRingCatIdentity : ∀ r τ' i, (S r τ').φ i = 1
  valuationLeOne_2 : ∀ r τ' i, (S r τ').f i ≤ n
  yEqZero : ∀ τ' i, (S 0 τ').f i = 0
  logPos : ∀ r < R, Real.exp ((Lw r : ℝ) * g.η) ≤ ϑ
  lab_3 : ∀ r < R, ∀ i, (S (r + 1) (lab r)).f i =
    (S r (lab r)).f i + if l r ≤ i ∧ i < l r + Lw r then 1 else 0
  hAddIdentity_2 : ∀ r < R, ∀ τ', τ' ≠ lab r → (S (r + 1) τ').f = (S r τ').f

def LabLogPosExpSizeLeData.coneAckMembershipNe {g : TendstoFinsetSumCondition} {n R : ℕ} {lab : ℕ → (L ≃ₐ[ℚ] L)} {ϑ : ℝ} (C : LabLogPosExpSizeLeData g n R lab ϑ) (r : ℕ) : MeasurableBddAboveCarrier L :=
  fun τ' => (C.S r τ').of_applyInProof

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {matrixInProof_11 : ℕ} {B : ℝ}

def spanRange_14 (ℛ : QuantitativeNeZeroSubmoduleDepthData w sc matrixInProof_11 B) (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) (a : ℕ → MeasurableBddAboveCarrier L) : w.W.M.F :=
  boxSum (Finset.range G.n) fun k => ℛ.fractionRingAlgebraMap (a (G.n - k)) (G.submoduleInProof_18 k) (G.X k)

def spanRange_19 (ℛ : QuantitativeNeZeroSubmoduleDepthData w sc matrixInProof_11 B) (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) (a : ℕ → MeasurableBddAboveCarrier L) : w.W.M.F :=
  boxSum (Finset.range G.n) fun k => ℛ.fractionRingAlgebraMap (a (G.n - k)) (G.M k) fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M k) (G.factorialBound k o)

structure AlgebraMapValuationSubringLabSize (w : PairMemDomUpperData L) (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) (c : ℕ) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (p₀ : valuationSubringInProof L)
    (lab : ℕ → (L ≃ₐ[ℚ] L)) : Prop where
  logBound : w.RpowNonnegCondition c sc g
  naturalInProof_6 : p₀.1.P = G.q₀
  hLabEqZero : ∀ k < G.n, p₀.1.ι (lab (G.n - 1 - k) • G.π k) = 0
  hSubalgebraBound : ((G.q₀ : ℕ) : ℝ) ≤ sc.T
  card_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) ≤ sc.T
  hCardBound_2 : sc.T ^ c ≤ (G.u : ℝ)
  hCardBound_4 : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) / G.u ≤ sc.τ
  expIdentityBound : ∀ P ∈ sc.ω.S,
    4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.MatrixTraceCondition : ℝ) ≤ sc.τ / 8
  hPowBound_12 : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (G.MatrixTraceCondition : ℝ)
  size_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.MatrixTraceCondition : ℕ) : ℝ) ≤ sc.T

end ArtinLSeries.ResidueInvariance
