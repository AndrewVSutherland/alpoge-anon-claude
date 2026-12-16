module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

structure TendstoFinsetSumCondition where
  β : ℝ
  η : ℝ
  K : ℕ
  hValuePos : 0 < β
  hValuePos_2 : 0 < η
  hLe_3 : η ≤ 1 / 50

namespace TendstoFinsetSumCondition

def tendstoGtElimDistinct (g : TendstoFinsetSumCondition) (i : ℕ) : Set ℝ := Set.Ioc (g.β * Real.exp (i * g.η)) (g.β * Real.exp ((i + 1) * g.η))

end TendstoFinsetSumCondition

structure DepTauCardDepData (g : TendstoFinsetSumCondition) where
  φ : ℕ → ℝ≥0
  f : ℕ → ℕ
  hOneBound_4 : ∀ i, φ i ≤ 1
  φ_one : ∀ i, 2 ≤ f i → φ i = 1

namespace DepTauCardDepData
variable {g : TendstoFinsetSumCondition} (s : DepTauCardDepData g)

def of_applyInProof : ℕ → ℝ → ℝ≥0 := fun m μ =>
  ∑ i ∈ Finset.range g.K, if m < s.f i then s.φ i * (g.tendstoGtElimDistinct i).indicator 1 μ else 0

def rangeIndicator_5 (μ : ℝ) : ℝ := ∑ i ∈ Finset.range g.K, (s.φ i : ℝ) * (g.tendstoGtElimDistinct i).indicator 1 μ

def stepSub_3 (μ : ℝ) : ℝ := ∑ i ∈ Finset.range g.K, (s.f i : ℝ) * (g.tendstoGtElimDistinct i).indicator 1 μ

def BelowInProof (hi : ℝ) : Prop := ∀ i < g.K, s.φ i ≠ 0 → s.f i ≠ 0 → g.β * Real.exp ((i + 1) * g.η) ≤ hi

end DepTauCardDepData

structure UltrafilterTendstoAtTopRepData where
  ω : TotalDegreeRegularCondition
  n : ℕ
  T : ℝ
  e : ℝ
  τ : ℝ
  G : ℝ
  lo : ℝ
  Y : ℝ
  existsComputableEffectiveCase : ω.LowStepFtopData lo Y
  nBound : 1 ≤ n
  hLogLeT : n * Real.log Y ≤ T
  tEqLeSelfPowLe : 100 ≤ T
  maxBound : T ≤ G
  valuePos : 0 < e
  addLeLog : e ≤ 1 / T
  valuePos_2 : 0 < τ
  hPowBound_2 : τ ≤ (e / T) ^ 4
  hPowBound : (G / e) ^ 20 ≤ ω.Λ

def SubringOrderExponentTestData (c : ℕ) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (T' : ℝ) : Prop :=
  (g.K : ℝ) ≤ T' ∧ Real.exp (g.K * g.η) ≤ T' ∧ T' ^ c ≤ g.β ∧ (g.β * T') ^ c ≤ sc.lo ∧
    (g.β * T') ^ c ≤ sc.ω.Λ ∧ sc.lo = (⌊sc.lo⌋₊ : ℝ) ∧ sc.ω.ValFrameCondition ⌊sc.lo⌋₊ (T' ^ c)⁻¹ ∧ sc.Y ≤ 2 * sc.lo

def ParWidthFactorialBoundTestData (c : ℕ) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) : Prop := (sc.e ≤ (sc.T ^ c)⁻¹ ∧ g.β⁻¹ ≤ sc.τ) ∧ SubringOrderExponentTestData c sc g sc.T

structure TowerConstantsImpl (g : TendstoFinsetSumCondition) (L : ℕ) where
  finiteTypeEqSpec : ℕ → ℕ
  anti : Antitone finiteTypeEqSpec
  flat : ∀ i < L, finiteTypeEqSpec i = finiteTypeEqSpec 0
  zero : ∀ i, g.K ≤ i → finiteTypeEqSpec i = 0

namespace TowerConstantsImpl
variable {g : TendstoFinsetSumCondition} {L : ℕ} (t : TowerConstantsImpl g L)

def n : ℕ := t.finiteTypeEqSpec 0

def cardBound_2 (i : ℕ) : ℕ := t.finiteTypeEqSpec i - t.finiteTypeEqSpec (i + L)

def rangeIndicator (μ : ℝ) : ℝ :=
  if μ ≤ g.β then (t.finiteTypeEqSpec 0 : ℝ) else ∑ i ∈ Finset.range g.K, (t.finiteTypeEqSpec i : ℝ) * (g.tendstoGtElimDistinct i).indicator 1 μ

def rangeCardBound (iA : ℕ) : ℕ → ℝ → ℝ≥0 := fun m μ =>
  ∑ i ∈ Finset.range iA, if m < t.cardBound_2 i then (g.tendstoGtElimDistinct i).indicator 1 μ else 0

end TowerConstantsImpl

def TendstoFinsetSumCondition.icoIndicator (g : TendstoFinsetSumCondition) (i₀ i₁ : ℕ) : ℕ → ℝ → ℝ≥0 := fun m μ =>
  if m = 0 then ∑ i ∈ Finset.Ico i₀ i₁, (g.tendstoGtElimDistinct i).indicator 1 μ else 0

namespace PairMemDomUpperData
variable (w : PairMemDomUpperData)

structure AtTopMeasureCondition (sc : UltrafilterTendstoAtTopRepData) (q : ℕ) [NeZero q] (a : ℕ → ℝ → ℝ≥0) extends
    w.NeZeroSubmoduleZModDigitsData sc.ω q sc.n a sc.G sc.G sc.e sc.τ sc.e where
  of_applyInProof : MeasurableCondition sc.n a
  le_one : ∀ m μ, a m μ ≤ 1
  supp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo
  hat : 10 * sc.Y ^ sc.n ≤ sc.τ * q
  hCardBound : Real.log q ≤ sc.T

theorem AtTopMeasureCondition.tendstoDistinct {sc sc' : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q a)
    (hω : sc'.ω = sc.ω) (hn : sc'.n = sc.n) (hlo : sc'.lo = sc.lo) (hY : sc'.Y = sc.Y) (hT : sc.T ≤ sc'.T)
    (he : sc.e ≤ sc'.e) (hG : sc.G ≤ sc'.G) (hτ : sc'.τ ≤ sc.τ) (prodMulDistribHprod : 10 * sc'.Y ^ sc'.n ≤ sc'.τ * q) :
    ∃ J' : w.AtTopMeasureCondition sc' q a, J'.Y = J.Y := by
  obtain ⟨ω', n', T', e', τ', G', lo', Y', h1, h2, h3, h4, h5, h6Impl, h7, h8Impl, h9Impl, h10Impl⟩ := sc'
  dsimp only at hω hn hlo hY hT he hG hτ prodMulDistribHprod ⊢
  subst hω hn hlo hY
  refine ⟨⟨⟨J.Y, J.eqv, J.mean, J.fix, fun X hX => ?_, fun X hX => ?_⟩, J.of_applyInProof, J.le_one, J.supp, prodMulDistribHprod,
    J.hCardBound.trans hT⟩, rfl⟩
  · obtain ⟨y, hy, hd⟩ := J.approx X hX
    exact ⟨y, hy.mono hG hG, hd.trans he⟩
  · have h := J.names X hX
    unfold NameSpanChartKindData TotalDegreeRegularCondition.EvalGtNcardCondition at h ⊢
    classical
    refine le_trans ?_ (h.trans he)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro P hP
      simp only [Finset.mem_filter] at hP ⊢
      exact ⟨hP.1, fun hQ => hP.2 fun E hE => (hQ E ⟨hE.1, hE.2.trans hτ⟩).trans he⟩
    · intro P _ _
      exact sc.ω.nonneg P

variable {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

def spanUniv_2 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (X : ∀ α, MixedSampleSpace → ZMod (q α)) : w.A.M.F :=
  boxSum Finset.univ fun α => (J α).Y (X α)

def GenusTailGtCondition {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (R D ε : ℝ) : Prop :=
  ∀ X : ∀ α, MixedSampleSpace → ZMod (q α), IsUniformLocal (fun ω α => X α ω) →
    w.IsHomogeneousSubalgebraCondition (w.spanUniv_2 J X) R D (ε * Real.sqrt (Fintype.card σ))

def SubmoduleZModCondition (sc : UltrafilterTendstoAtTopRepData) (a : σ → ℕ → ℝ → ℝ≥0) (V : σ → MixedSampleSpace → ℤ) (x : w.A.M.F) : Prop :=
  x.firstMoment = 0 ∧ w.IsHomogeneousSubalgebraCondition x sc.G sc.G sc.e ∧ sc.ω.EvalGtNcardCondition (1 / 10) fun P =>
    ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal (fun ω α => E α ω) →
      (∀ α, eventProbability (fun ω => E α ω ≠ submoduleInProof_2 _ (V α) ω) ≤ sc.τ) →
      dist (w.A.reduceFiltration P x) (boxSum Finset.univ fun α => w.coneImpl P sc.n (a α) (E α)) ≤ sc.e

end PairMemDomUpperData

end ZeroFreeHalfPlane
