module

public import P.GaloisPrimeEstimates.ResidueMeasureConditions.RpowNonnegHouse
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def UltrafilterTendstoAtTopRepData.depth (sc : UltrafilterTendstoAtTopRepData) (m : ℕ) : UltrafilterTendstoAtTopRepData where
  ω := sc.ω
  n := max 1 (min m sc.n)
  T := sc.T
  e := sc.e
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  existsComputableEffectiveCase := sc.existsComputableEffectiveCase
  nBound := le_max_left _ _
  hLogLeT := by
    rcases le_or_gt 0 (Real.log sc.Y) with h | h
    · calc ((max 1 (min m sc.n) : ℕ) : ℝ) * Real.log sc.Y ≤ (sc.n : ℝ) * Real.log sc.Y := by
            apply mul_le_mul_of_nonneg_right _ h
            exact_mod_cast max_le sc.nBound (min_le_right _ _)
        _ ≤ sc.T := sc.hLogLeT
    · have h0 : ((max 1 (min m sc.n) : ℕ) : ℝ) * Real.log sc.Y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h.le
      linarith [sc.tEqLeSelfPowLe]
  tEqLeSelfPowLe := sc.tEqLeSelfPowLe
  maxBound := sc.maxBound
  valuePos := sc.valuePos
  addLeLog := sc.addLeLog
  valuePos_2 := sc.valuePos_2
  hPowBound_2 := sc.hPowBound_2
  hPowBound := sc.hPowBound

theorem UltrafilterTendstoAtTopRepData.depthEqM {sc : UltrafilterTendstoAtTopRepData} {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ sc.n) : (UltrafilterTendstoAtTopRepData.depth sc m).n = m := by
  show max 1 (min m sc.n) = m
  rw [min_eq_left h2, max_eq_right h1]

theorem UltrafilterTendstoAtTopRepData.depthIdentity_2 (sc : UltrafilterTendstoAtTopRepData) (m : ℕ) :
    (UltrafilterTendstoAtTopRepData.depth sc m).ω = sc.ω ∧ (UltrafilterTendstoAtTopRepData.depth sc m).T = sc.T ∧ (UltrafilterTendstoAtTopRepData.depth sc m).e = sc.e ∧
      (UltrafilterTendstoAtTopRepData.depth sc m).τ = sc.τ ∧ (UltrafilterTendstoAtTopRepData.depth sc m).G = sc.G ∧ (UltrafilterTendstoAtTopRepData.depth sc m).lo = sc.lo ∧
      (UltrafilterTendstoAtTopRepData.depth sc m).Y = sc.Y :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev MeasurableBddAboveCarrier (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Type := (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0

def MeasurableBddAboveCarrier.subringInProof_3 (g : TendstoFinsetSumCondition) (m : ℕ) (a : MeasurableBddAboveCarrier L) : Prop :=
  ∀ τ, MeasurableCondition m (a τ) ∧ g.LamCondition (a τ) ∧ ∀ k μ, a τ k μ ≤ 1

def rangeIoi_5 (m : ℕ) (a a' : MeasurableBddAboveCarrier L) : ℝ := ∑ τ, rangeIoi m (a τ) (a' τ)

def rangeIoi_6 (m : ℕ) (a : MeasurableBddAboveCarrier L) : ℝ := ∑ τ, rangeIoi_2 m (a τ)

def rangeIoi_12 (m : ℕ) (a a' : MeasurableBddAboveCarrier L) : ℝ := rangeIoi_5 m a a + rangeIoi_5 m a' a' - 2 * rangeIoi_5 m a a'

def lamInProof (w : QuantitativeImpl.PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (c : ℕ) (B : ℝ) (m : ℕ) (a : MeasurableBddAboveCarrier L) : Prop :=
  1 ≤ m ∧ m ≤ sc.n ∧ ∃ g : TendstoFinsetSumCondition, w.RpowNonnegCondition c sc g ∧ g.β * sc.T ≤ B ∧ MeasurableBddAboveCarrier.subringInProof_3 g m a

def IntegralIdentityLogCondition (w : QuantitativeImpl.PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (m q : ℕ) : Prop :=
  sc.Y ^ m * sc.lo ≤ q ∧ (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T

structure QuantitativeNeZeroSubmoduleDepthData (w : QuantitativeImpl.PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (c : ℕ) (B : ℝ) where
  fractionRingAlgebraMap : MeasurableBddAboveCarrier L → (q : ℕ) → [NeZero q] → (MixedSampleSpace → expIdentity w.D q) → w.W.M.F
  eqv : ∀ {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L}, lamInProof w sc c B m a → IntegralIdentityLogCondition w sc m q → Eqv (fractionRingAlgebraMap a q)
  topInProof_2 : ∀ {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (X : MixedSampleSpace → expIdentity w.D q), lamInProof w sc c B m a → IntegralIdentityLogCondition w sc m q →
    IsUniformLocal X → IsPolarToInvariants (fractionRingAlgebraMap a q X)
  fix : ∀ {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (X : MixedSampleSpace → expIdentity w.D q), lamInProof w sc c B m a → IntegralIdentityLogCondition w sc m q →
    IsUniformLocal X → IsFixedByStabilizer X (fractionRingAlgebraMap a q X)
  approx : ∀ {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (X : MixedSampleSpace → expIdentity w.D q), lamInProof w sc c B m a → IntegralIdentityLogCondition w sc m q →
    IsUniformLocal X → w.IsHomogeneousSubalgebraCondition (fractionRingAlgebraMap a q X) sc.G sc.G (sc.e / sc.T ^ 2)
  zero : ∀ (q : ℕ) [NeZero q] (X : MixedSampleSpace → expIdentity w.D q), fractionRingAlgebraMap 0 q X = 0
  submoduleZMod_16 : ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → MeasurableBddAboveCarrier L) (q : ν → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, MixedSampleSpace → expIdentity w.D (q i)) (κ : ν → ℝ≥0), (Fintype.card ν : ℝ) ≤ sc.T →
    (∀ i, lamInProof w sc c B m (a i)) → (∀ i, IntegralIdentityLogCondition w sc m (q i)) → (∀ i, IsUniformLocal (X i)) → (∀ i, κ i ≤ 1) →
    w.SubmoduleZModCondition (UltrafilterTendstoAtTopRepData.depth sc m) (fun p => κ p.1 • a p.1 p.2) (fun i => w.submoduleInProof_5 1 (X i))
      (boxSum Finset.univ fun i => κ i • fractionRingAlgebraMap (a i) (q i) (X i))

end ArtinLSeries
