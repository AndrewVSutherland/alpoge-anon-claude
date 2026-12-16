module
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.GaloisPrimeEstimates.DigitExpansions.CoeMinCoeSubDef

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

section NameSpanChartKindData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.primesInProof_3 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ}
    (h : w.SrcCompatAevalIffTgtData ω S n a β q B e) (hab : ∀ P ∈ ω.S, a P = b P) : w.SrcCompatAevalIffTgtData ω S n b β q B e := by
  intro X hX
  obtain ⟨y, f, hy, rEqZero, hfe, hf⟩ := h X hX
  refine ⟨y, f, hy, rEqZero, hfe, fun P hP E hE => ?_⟩
  rw [← hab P hP]
  exact hf P hP E hE

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.mono {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.SrcCompatAevalIffTgtData ω S n a β q B e)
    (hB : B ≤ B') (he : e ≤ e') : w.SrcCompatAevalIffTgtData ω S n a β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, rEqZero, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, rEqZero, hfe.trans he, hf⟩

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.primesInProof_4 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ} (h : w.SrcCompatAevalIffTgtData ω S n a β q B e) (hq : q = q') : w.SrcCompatAevalIffTgtData ω S n a β q' B e := by
  subst hq
  exact h

end NameSpanChartKindData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
