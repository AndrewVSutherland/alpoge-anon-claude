module
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.ResidueConePoints.PrimewiseSpans.MeasurableConditionCardCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

def cardBound_2 (t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : ℝ≥0 := min t (x - j * t)

theorem minEqCardBound (θ : ℝ≥0) (j : ℕ) (x : ℝ≥0) : min (cardBound_2 (2 * θ) j x) θ = cardBound_2 θ (2 * j) x := by
  unfold cardBound_2
  apply NNReal.eq
  have := θ.2
  have := x.2
  simp only [NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat, Nat.cast_mul,
    Nat.cast_ofNat]
  simp only [min_def, max_def]
  split_ifs <;> nlinarith

theorem cardBoundIdentity_2 (θ : ℝ≥0) (j : ℕ) (x : ℝ≥0) : cardBound_2 (2 * θ) j x - θ = cardBound_2 θ (2 * j + 1) x := by
  unfold cardBound_2
  apply NNReal.eq
  have := θ.2
  have := x.2
  simp only [NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_one]
  simp only [min_def, max_def]
  split_ifs <;> nlinarith

theorem toNNRealEqMin {Θ : ℝ} (hΘ : 0 < Θ) (h β : ℕ) (x : ℝ≥0) :
    ((2 : ℝ) ^ h / Θ).toNNReal * cardBound_2 (Θ.toNNReal / 2 ^ h) β x =
      min 1 (Real.toNNReal ((2 : ℝ) ^ h * x / Θ - β)) := by
  unfold cardBound_2
  apply NNReal.eq
  simp only [NNReal.coe_mul, NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_natCast, NNReal.coe_one, Real.coe_toNNReal']
  have h2 : (0 : ℝ) < 2 ^ h := by positivity
  rw [max_eq_left hΘ.le, max_eq_left (by positivity : (0 : ℝ) ≤ 2 ^ h / Θ),
    mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ h / Θ),
    mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ h / Θ)]
  congr 1
  · field_simp
  · congr 1
    · field_simp
    · simp

theorem stepBoundInProof_4 (t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : cardBound_2 t j x ≤ t := min_le_left _ _

theorem stepBoundInProof_14 (t : ℝ≥0) (j : ℕ) : Monotone (cardBound_2 t j) := fun _ _ hxy =>
  min_le_min le_rfl (tsub_le_tsub_right hxy _)

theorem cardBoundEqZero_3 (t : ℝ≥0) (j : ℕ) : cardBound_2 t j 0 = 0 := by simp [cardBound_2]

theorem measurableCardBound (t : ℝ≥0) (j : ℕ) : Measurable (cardBound_2 t j) := by
  unfold cardBound_2
  exact (measurable_const.min ((continuous_id.sub continuous_const).measurable))

theorem MeasurableCondition.comp {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) {g : ℝ≥0 → ℝ≥0} (hg : Monotone g)
    (hgm : Measurable g) (hg0 : g 0 = 0) : MeasurableCondition n fun m μ => g (a m μ) := by
  obtain ⟨hm, ⟨B, hB⟩, hdec, hz⟩ := ha
  refine ⟨fun m => hgm.comp (hm m), ⟨g B, fun m μ => hg (hB m μ)⟩, fun m μ => hg (hdec m μ), fun m hm' => ?_⟩
  funext μ
  simp [hz m hm', hg0]

theorem MeasurableCondition.measurableConditionGtMin {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (θ : ℝ≥0) :
    MeasurableCondition n fun m μ => min (a m μ) θ :=
  ha.comp (g := fun x => min x θ) (fun _ _ h => min_le_min h le_rfl) (measurable_id.min measurable_const)
    (by simp)

theorem MeasurableCondition.subIdentity_16 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (θ : ℝ≥0) :
    MeasurableCondition n fun m μ => a m μ - θ :=
  ha.comp (g := fun x => x - θ) (fun _ _ h => tsub_le_tsub_right h _)
    ((continuous_id.sub continuous_const).measurable) (by simp)

theorem MeasurableCondition.cardBound_2 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (t : ℝ≥0) (j : ℕ) :
    MeasurableCondition n fun m μ => cardBound_2 t j (a m μ) :=
  ha.comp (stepBoundInProof_14 t j) (measurableCardBound t j) (cardBoundEqZero_3 t j)

theorem MeasurableCondition.algebraMapInProof_6 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (c : ℝ≥0) :
    MeasurableCondition n fun m μ => c * a m μ :=
  ha.comp (g := fun x => c * x) (fun _ _ h => by dsimp only; gcongr) (measurable_const.mul measurable_id)
    (by simp)

section NameSpanChartKindData
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.primesInProof_3 {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ} (h : w.SrcCompatAevalIffTgtData ω S n a q B e) (hab : ∀ P ∈ ω.S, a P = b P) :
    w.SrcCompatAevalIffTgtData ω S n b q B e := by
  intro X hX
  obtain ⟨y, f, hy, rEqZero, hfe, hf⟩ := h X hX
  refine ⟨y, f, hy, rEqZero, hfe, fun P hP E hE => ?_⟩
  rw [← hab P hP]
  exact hf P hP E hE

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.mono {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.SrcCompatAevalIffTgtData ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') :
    w.SrcCompatAevalIffTgtData ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, rEqZero, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, rEqZero, hfe.trans he, hf⟩

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.primesInProof_4 {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ} (h : w.SrcCompatAevalIffTgtData ω S n a q B e) (hq : q = q') :
    w.SrcCompatAevalIffTgtData ω S n a q' B e := by
  subst hq
  exact h

end NameSpanChartKindData

end ZeroFreeHalfPlane
