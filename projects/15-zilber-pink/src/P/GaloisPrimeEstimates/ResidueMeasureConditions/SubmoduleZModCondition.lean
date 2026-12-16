module
public import P.RationalPointApproximation.RationalPointSteps.NeZeroSubmoduleZModDigitsData
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

structure AtTopMeasureCondition (sc : UltrafilterTendstoAtTopRepData) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] (a : ℕ → ℝ → ℝ≥0) extends
    w.NeZeroSubmoduleZModDigitsData sc.ω β q sc.n a sc.G sc.G sc.e sc.τ sc.e where
  subalgebraInProof_10 : w.subalgebraInProof sc.ω
  of_applyInProof : MeasurableCondition sc.n a
  le_one : ∀ m μ, a m μ ≤ 1
  supp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo
  hat : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q
  hCardBound : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T

theorem AtTopMeasureCondition.tendstoDistinct {sc sc' : UltrafilterTendstoAtTopRepData} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc β q a) (hω : sc'.ω = sc.ω) (hn : sc'.n = sc.n) (hlo : sc'.lo = sc.lo) (hY : sc'.Y = sc.Y)
    (hT : sc.T ≤ sc'.T) (he : sc.e ≤ sc'.e) (hG : sc.G ≤ sc'.G) (hτ : sc'.τ ≤ sc.τ)
    (prodMulDistribHprod : 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * q) :
    ∃ J' : w.AtTopMeasureCondition sc' β q a, J'.Y = J.Y := by
  obtain ⟨ω', n', T', e', τ', G', lo', Y', h1, h2, h3, h4, h5, h6Impl, h7, h8Impl, h9Impl, h10Impl⟩ := sc'
  dsimp only at hω hn hlo hY hT he hG hτ prodMulDistribHprod ⊢
  subst hω hn hlo hY
  refine ⟨⟨⟨J.Y, J.eqv, J.topInProof_2, J.fix, fun X hX => ?_, fun X hX => ?_⟩, J.subalgebraInProof_10, J.of_applyInProof, J.le_one, J.supp,
    prodMulDistribHprod, J.hCardBound.trans hT⟩, rfl⟩
  · obtain ⟨y, hy, hd⟩ := J.approx X hX
    exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hG, hy.ht.trans hG⟩, hd.trans he⟩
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

variable {sc : UltrafilterTendstoAtTopRepData} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)]

def spanUniv_2 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc β (q α) (a α)) (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) :
    w.W.M.F :=
  boxSum Finset.univ fun α => (J α).Y (X α)

def GenusTailGtCondition {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc β (q α) (a α)) (R D ε : ℝ) : Prop :=
  ∀ X : ∀ α, MixedSampleSpace → expIdentity w.D (q α), IsUniformLocal (fun o α => X α o) →
    w.IsHomogeneousSubalgebraCondition (w.spanUniv_2 J X) R D (ε * Real.sqrt (Fintype.card σ))

open Classical in
def ScCondition {ν : Type} [Fintype ν] (P : Nat.Primes) (n : ℕ) (ε : ℝ)
    (E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (V : ν → MixedSampleSpace → 𝓞 L) : Prop :=
  IsUniformLocal (fun o i => E i o) ∧ ∀ α τ', eventProbability (fun o => E (α, τ') o ≠ w.fractionRingAlgebraMap P n (τ' • V α o)) ≤ ε

open Classical in
def SubmoduleZModCondition {ν : Type} [Fintype ν] (sc : UltrafilterTendstoAtTopRepData) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (V : ν → MixedSampleSpace → 𝓞 L) (x : w.W.M.F) : Prop :=
  x.firstMoment = 0 ∧ w.IsHomogeneousSubalgebraCondition x sc.G sc.G sc.e ∧ sc.ω.EvalGtNcardCondition (1 / 10) fun P =>
    ∀ E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.ScCondition P sc.n sc.τ E V →
      dist (w.polynomialIdentity P x) (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sc.n (a i) (E i)) ≤ sc.e

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
